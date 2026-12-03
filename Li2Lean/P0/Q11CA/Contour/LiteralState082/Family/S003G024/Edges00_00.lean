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
def q11EdgeS003G024082P00U : Rat := ((10736088981335107312551 : Rat) / 5114720186568947245000)
def q11EdgeS003G024082P00LogArgument : Rat := ((118271627267076183450097425111987153602127601 : Rat) / 26160362586895886513864876107593090025000000)
def q11EdgeS003G024082P00AtanArgument : Rat := ((10736088981335107312551 : Rat) / 1734364624850000000000)
theorem q11EdgeS003G024082P00U_exact : q11EdgeS003G024082X - pinnedEdge 0 = q11EdgeS003G024082P00U := by
  have hBridge1 : q11EdgeS003G024082X = N3.frac (12014769027977344123801) (5114720186568947245000) := rfl
  have hBridge2 : pinnedEdge 0 = N3.frac (8) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (5114720186568947245000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (5114720186568947245000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((12014769027977344123801 : Int) * 32 - (8 : Int) * 5114720186568947245000) * (5114720186568947245000 : Int) = (10736088981335107312551 : Int) * 5114720186568947245000 * 32 := rfl
  have hBridge7 : (q11EdgeS003G024082X - pinnedEdge 0) = N3.frac (10736088981335107312551) (5114720186568947245000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS003G024082P00U = N3.frac (10736088981335107312551) (5114720186568947245000) := rfl
  have hInt9 : (5114720186568947245000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (5114720186568947245000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (10736088981335107312551 : Int) * 5114720186568947245000 = (10736088981335107312551 : Int) * 5114720186568947245000 := rfl
  have hBridge12 : (q11EdgeS003G024082X - pinnedEdge 0) = q11EdgeS003G024082P00U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS003G024082P00LogArgument_exact : q11EdgeS003G024082P00U ^ 2 + q11EdgeS003G024082Y ^ 2 = q11EdgeS003G024082P00LogArgument := by
  have hBridge1 : q11EdgeS003G024082P00U = N3.frac (10736088981335107312551) (5114720186568947245000) := rfl
  have hInt2 : (5114720186568947245000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (5114720186568947245000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (26160362586895886513864876107593090025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (10736088981335107312551 : Int) * (10736088981335107312551 : Int) * (26160362586895886513864876107593090025000000 : Int) = (115263606615145102212574925111987153602127601 : Int) * 5114720186568947245000 * 5114720186568947245000 := rfl
  have hBridge6 : (q11EdgeS003G024082P00U * q11EdgeS003G024082P00U) = N3.frac (115263606615145102212574925111987153602127601) (26160362586895886513864876107593090025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G024082P00U ^ 2) = (q11EdgeS003G024082P00U * q11EdgeS003G024082P00U) := pow_two q11EdgeS003G024082P00U
  have hBridge8 : (q11EdgeS003G024082P00U ^ 2) = N3.frac (115263606615145102212574925111987153602127601) (26160362586895886513864876107593090025000000) := hBridge7.trans hBridge6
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
  have hInt20 : ((115263606615145102212574925111987153602127601 : Int) * 1046414503475835460554595044303723601 + (120320826077243249500900000000000000 : Int) * 26160362586895886513864876107593090025000000) * (26160362586895886513864876107593090025000000 : Int) = (118271627267076183450097425111987153602127601 : Int) * 26160362586895886513864876107593090025000000 * 1046414503475835460554595044303723601 := rfl
  have hBridge21 : ((q11EdgeS003G024082P00U ^ 2) + (q11EdgeS003G024082Y ^ 2)) = N3.frac (118271627267076183450097425111987153602127601) (26160362586895886513864876107593090025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS003G024082P00LogArgument = N3.frac (118271627267076183450097425111987153602127601) (26160362586895886513864876107593090025000000) := rfl
  have hInt23 : (26160362586895886513864876107593090025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (26160362586895886513864876107593090025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (118271627267076183450097425111987153602127601 : Int) * 26160362586895886513864876107593090025000000 = (118271627267076183450097425111987153602127601 : Int) * 26160362586895886513864876107593090025000000 := rfl
  have hBridge26 : ((q11EdgeS003G024082P00U ^ 2) + (q11EdgeS003G024082Y ^ 2)) = q11EdgeS003G024082P00LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS003G024082P00AtanArgument_exact : q11EdgeS003G024082P00U / q11EdgeS003G024082Y = q11EdgeS003G024082P00AtanArgument := by
  have hBridge1 : q11EdgeS003G024082P00U = N3.frac (10736088981335107312551) (5114720186568947245000) := rfl
  have hBridge2 : q11EdgeS003G024082Y = N3.frac (346872924970000000) (1022944037313789449) := rfl
  have hInt3 : (5114720186568947245000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1022944037313789449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1734364624850000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (346872924970000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (10736088981335107312551 : Int) * 1022944037313789449 * (1734364624850000000000 : Int) = (10736088981335107312551 : Int) * 5114720186568947245000 * (346872924970000000 : Int) := rfl
  have hBridge8 : (q11EdgeS003G024082P00U / q11EdgeS003G024082Y) = N3.frac (10736088981335107312551) (1734364624850000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS003G024082P00AtanArgument = N3.frac (10736088981335107312551) (1734364624850000000000) := rfl
  have hInt10 : (1734364624850000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1734364624850000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (10736088981335107312551 : Int) * 1734364624850000000000 = (10736088981335107312551 : Int) * 1734364624850000000000 := rfl
  have hBridge13 : (q11EdgeS003G024082P00U / q11EdgeS003G024082Y) = q11EdgeS003G024082P00AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS003G024082P00LogK : Int := 2
def q11EdgeS003G024082P00LogDown : Rat := ((310682404019 : Rat) / 274877906944)
def q11EdgeS003G024082P00LogUp : Rat := ((1242729616077 : Rat) / 1099511627776)
def q11EdgeS003G024082P00LogY : Rat := ((35804497075 : Rat) / 585560310963)
theorem q11EdgeS003G024082P00LogK_exact : logRed q11EdgeS003G024082P00LogArgument = q11EdgeS003G024082P00LogK := by
  have hBridge1 : q11EdgeS003G024082P00LogArgument = N3.frac (118271627267076183450097425111987153602127601) (26160362586895886513864876107593090025000000) := rfl
  have hInt2 : (26160362586895886513864876107593090025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (3254979812350192169388809873765175728632401 : Int) * 118271627267076183450097425111987153602127601 + (-14715841871434059138506312216076860327070305 : Int) * 26160362586895886513864876107593090025000000 = 1 := rfl
  have hBridge4 : q11EdgeS003G024082P00LogArgument.num = (118271627267076183450097425111987153602127601 : Int) ∧ q11EdgeS003G024082P00LogArgument.den = (26160362586895886513864876107593090025000000 : Nat) := N3.canonical hInt2 (3254979812350192169388809873765175728632401) (-14715841871434059138506312216076860327070305) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 146 ≤ 118271627267076183450097425111987153602127601 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (118271627267076183450097425111987153602127601 : Nat) < 2 ^ (146 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 118271627267076183450097425111987153602127601 = 146 := N3.log2 hInt5 hInt6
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
  have hInt21 : (118271627267076183450097425111987153602127601 : Int) * 1 * (104641450347583546055459504430372360100000000 : Int) = (118271627267076183450097425111987153602127601 : Int) * 26160362586895886513864876107593090025000000 * (4 : Int) := rfl
  have hBridge22 : (q11EdgeS003G024082P00LogArgument / pow2z (2 : Int)) = N3.frac (118271627267076183450097425111987153602127601) (104641450347583546055459504430372360100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt41 : (118271627267076183450097425111987153602127601 : Int) * 3 ≤ (4 : Int) * 104641450347583546055459504430372360100000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 63750919589105633871545742385527979593617197 rfl
  have hBridge42 : (q11EdgeS003G024082P00LogArgument / pow2z (2 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (104641450347583546055459504430372360100000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 104641450347583546055459504430372360099999999 rfl
  have hInt45 : (2 : Int) * 104641450347583546055459504430372360100000000 ≤ (118271627267076183450097425111987153602127601 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 145531981106061458239373266475216740606382803 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS003G024082P00LogArgument / pow2z (2 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (146 : Int) - 144 = 2 := rfl
  have he : (Nat.log2 q11EdgeS003G024082P00LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS003G024082P00LogArgument.den : Int) = 2 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 118271627267076183450097425111987153602127601 : Int) - (Nat.log2 26160362586895886513864876107593090025000000 : Int)) = 2
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS003G024082P00LogArgument (2) he hBridge42 hBridge46
theorem q11EdgeS003G024082P00LogDown_exact : rdn (q11EdgeS003G024082P00LogArgument / pow2z q11EdgeS003G024082P00LogK) = q11EdgeS003G024082P00LogDown := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS003G024082P00LogK = pow2z (2 : Int) := by simp only [q11EdgeS003G024082P00LogK]
  have hBridge8 : pow2z q11EdgeS003G024082P00LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G024082P00LogArgument = N3.frac (118271627267076183450097425111987153602127601) (26160362586895886513864876107593090025000000) := rfl
  have hInt10 : (26160362586895886513864876107593090025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (104641450347583546055459504430372360100000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (118271627267076183450097425111987153602127601 : Int) * 1 * (104641450347583546055459504430372360100000000 : Int) = (118271627267076183450097425111987153602127601 : Int) * 26160362586895886513864876107593090025000000 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS003G024082P00LogArgument / pow2z q11EdgeS003G024082P00LogK) = N3.frac (118271627267076183450097425111987153602127601) (104641450347583546055459504430372360100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (104641450347583546055459504430372360100000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (1242729616076 : Int) * 104641450347583546055459504430372360100000000 ≤ (118271627267076183450097425111987153602127601 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 50963813582357406145390206281239464767845376 rfl
  have hInt18 : (118271627267076183450097425111987153602127601 : Int) * 1099511627776 < ((1242729616076 : Int)+1) * 104641450347583546055459504430372360100000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 53677636765226139910069298149132895332154623 rfl
  have hBridge19 : (rdn (q11EdgeS003G024082P00LogArgument / pow2z q11EdgeS003G024082P00LogK)) = N3.frac (1242729616076) 1099511627776 := root129_rdn_cert (1242729616076 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS003G024082P00LogDown = N3.frac (310682404019) (274877906944) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1242729616076 : Int) * 274877906944 = (310682404019 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS003G024082P00LogArgument / pow2z q11EdgeS003G024082P00LogK)) = q11EdgeS003G024082P00LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS003G024082P00LogUp_exact : rup (q11EdgeS003G024082P00LogArgument / pow2z q11EdgeS003G024082P00LogK) = q11EdgeS003G024082P00LogUp := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS003G024082P00LogK = pow2z (2 : Int) := by simp only [q11EdgeS003G024082P00LogK]
  have hBridge8 : pow2z q11EdgeS003G024082P00LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G024082P00LogArgument = N3.frac (118271627267076183450097425111987153602127601) (26160362586895886513864876107593090025000000) := rfl
  have hInt10 : (26160362586895886513864876107593090025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (104641450347583546055459504430372360100000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (118271627267076183450097425111987153602127601 : Int) * 1 * (104641450347583546055459504430372360100000000 : Int) = (118271627267076183450097425111987153602127601 : Int) * 26160362586895886513864876107593090025000000 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS003G024082P00LogArgument / pow2z q11EdgeS003G024082P00LogK) = N3.frac (118271627267076183450097425111987153602127601) (104641450347583546055459504430372360100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (104641450347583546055459504430372360100000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((1242729616077 : Int)-1) * 104641450347583546055459504430372360100000000 < (118271627267076183450097425111987153602127601 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 50963813582357406145390206281239464767845375 rfl
  have hInt18 : (118271627267076183450097425111987153602127601 : Int) * 1099511627776 ≤ (1242729616077 : Int) * 104641450347583546055459504430372360100000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 53677636765226139910069298149132895332154624 rfl
  have hBridge19 : (rup (q11EdgeS003G024082P00LogArgument / pow2z q11EdgeS003G024082P00LogK)) = N3.frac (1242729616077) 1099511627776 := root129_rup_cert (1242729616077 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS003G024082P00LogUp = N3.frac (1242729616077) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1242729616077 : Int) * 1099511627776 = (1242729616077 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS003G024082P00LogArgument / pow2z q11EdgeS003G024082P00LogK)) = q11EdgeS003G024082P00LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS003G024082P00LogY_exact : logCoordinate q11EdgeS003G024082P00LogDown = q11EdgeS003G024082P00LogY := by
  have hBridge1 : q11EdgeS003G024082P00LogDown = N3.frac (310682404019) (274877906944) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((310682404019 : Int) * 1 - (1 : Int) * 274877906944) * (274877906944 : Int) = (35804497075 : Int) * 274877906944 * 1 := rfl
  have hBridge7 : (q11EdgeS003G024082P00LogDown - (1 : Rat)) = N3.frac (35804497075) (274877906944) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((310682404019 : Int) * 1 + (1 : Int) * 274877906944) * (274877906944 : Int) = (585560310963 : Int) * 274877906944 * 1 := rfl
  have hBridge13 : (q11EdgeS003G024082P00LogDown + (1 : Rat)) = N3.frac (585560310963) (274877906944) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (585560310963 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (585560310963 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (35804497075 : Int) * 274877906944 * (585560310963 : Int) = (35804497075 : Int) * 274877906944 * (585560310963 : Int) := rfl
  have hBridge19 : ((q11EdgeS003G024082P00LogDown - (1 : Rat)) / (q11EdgeS003G024082P00LogDown + (1 : Rat))) = N3.frac (35804497075) (585560310963) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS003G024082P00LogDown = ((q11EdgeS003G024082P00LogDown - (1 : Rat)) / (q11EdgeS003G024082P00LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS003G024082P00LogDown = N3.frac (35804497075) (585560310963) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS003G024082P00LogY = N3.frac (35804497075) (585560310963) := rfl
  have hInt23 : (585560310963 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (585560310963 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (35804497075 : Int) * 585560310963 = (35804497075 : Int) * 585560310963 := rfl
  have hBridge26 : logCoordinate q11EdgeS003G024082P00LogDown = q11EdgeS003G024082P00LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS003G024082P00LogH0 : Rat := ((40598189689424082703590581528797396054823834510871214805327750552290195183986028094039682781353171199928282601342530972 : Rat) / 40547543014938893868606397154341524986702165822711118042764756887481107203036862801330394597563829199888304009361331597)
def q11EdgeS003G024082P00LogH1 : Rat := ((39507157044250206844014515551651891517067464860814308903941559380008887722993264174186784062071 : Rat) / 118255480673192556383378055471534777746405989202560074841001182659894832420484727994933810038213)
def q11EdgeS003G024082P00LogH2 : Rat := ((345811676839244666742298239967981491624213781013881969855671599998445152 : Rat) / 1724439715631545646224383884970093075258913390328237284275217098692366385)
def q11EdgeS003G024082P00LogH3 : Rat := ((144112493998732289139669807614428924723238047919 : Rat) / 1005853535385955286951585899718007970707488082933)
def q11EdgeS003G024082P00LogH4 : Rat := ((46706510044729394936564 : Rat) / 419076628391770870873451)
def q11EdgeS003G024082P00LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS003G024082P00LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS003G024082P00LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS003G024082P00LogP1 : Rat := ((1281962010793683555625 : Rat) / 342880877775085257987369)
def q11EdgeS003G024082P00LogP2 : Rat := ((1643426597118184433175877198969542469140625 : Rat) / 117567296343812955617717832434572360212563542161)
def q11EdgeS003G024082P00LogP3 : Rat := ((2106810465033448588514313216771720018776390650643223088134765625 : Rat) / 40311577768010157963686896012287890070987585747932819632407672436964409)
def q11EdgeS003G024082P00LogP4 : Rat := ((2700850980115455290679179095429917556520129627493231556350171785404799780426025390625 : Rat) / 13822069169593935161693538951218350645683816919779749007389748622585110282913799376031224549921)
def q11EdgeS003G024082P00LogP5 : Rat := ((3462388353322900105615515426449287710507822136981282772008829263128282680382142135746407265567779541015625 : Rat) / 4739323209538312270356591875182775647796357044212987823180296259575713828926386561194461706208759257129801767327947849)
def q11EdgeS003G024082P00LogP6 : Rat := ((4438650335574455897643986582838546349262214626271484542837200814468275986244082608712961112499214383492436966955661773681640625 : Rat) / 1625023302146330828910257760387970992700529368877799931469006198658244463238394194116246546785748670240024057678774609216815476029590732719281)
theorem q11EdgeS003G024082P00LogH6_exact : hsum (q11EdgeS003G024082P00LogY ^ 2) 6 0 = q11EdgeS003G024082P00LogH6 := by
  have hBridge1 : q11EdgeS003G024082P00LogY = N3.frac (35804497075) (585560310963) := rfl
  have hInt2 : (585560310963 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (585560310963 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (342880877775085257987369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (35804497075 : Int) * (35804497075 : Int) * (342880877775085257987369 : Int) = (1281962010793683555625 : Int) * 585560310963 * 585560310963 := rfl
  have hBridge6 : (q11EdgeS003G024082P00LogY * q11EdgeS003G024082P00LogY) = N3.frac (1281962010793683555625) (342880877775085257987369) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G024082P00LogY ^ 2) = (q11EdgeS003G024082P00LogY * q11EdgeS003G024082P00LogY) := pow_two q11EdgeS003G024082P00LogY
  have hBridge8 : (q11EdgeS003G024082P00LogY ^ 2) = N3.frac (1281962010793683555625) (342880877775085257987369) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G024082P00LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS003G024082P00LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS003G024082P00LogH5_exact : hsum (q11EdgeS003G024082P00LogY ^ 2) 5 1 = q11EdgeS003G024082P00LogH5 := by
  have hBridge1 : q11EdgeS003G024082P00LogY = N3.frac (35804497075) (585560310963) := rfl
  have hInt2 : (585560310963 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (585560310963 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (342880877775085257987369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (35804497075 : Int) * (35804497075 : Int) * (342880877775085257987369 : Int) = (1281962010793683555625 : Int) * 585560310963 * 585560310963 := rfl
  have hBridge6 : (q11EdgeS003G024082P00LogY * q11EdgeS003G024082P00LogY) = N3.frac (1281962010793683555625) (342880877775085257987369) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G024082P00LogY ^ 2) = (q11EdgeS003G024082P00LogY * q11EdgeS003G024082P00LogY) := pow_two q11EdgeS003G024082P00LogY
  have hBridge8 : (q11EdgeS003G024082P00LogY ^ 2) = N3.frac (1281962010793683555625) (342880877775085257987369) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G024082P00LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G024082P00LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (342880877775085257987369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1281962010793683555625 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 342880877775085257987369 * 1 := rfl
  have hBridge23 : ((q11EdgeS003G024082P00LogY ^ 2) * q11EdgeS003G024082P00LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS003G024082P00LogY ^ 2) * q11EdgeS003G024082P00LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS003G024082P00LogY ^ 2) * q11EdgeS003G024082P00LogH6)) = q11EdgeS003G024082P00LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G024082P00LogY ^ 2) 5 0 q11EdgeS003G024082P00LogH6 q11EdgeS003G024082P00LogH5 q11EdgeS003G024082P00LogH6_exact hBridge32
theorem q11EdgeS003G024082P00LogH4_exact : hsum (q11EdgeS003G024082P00LogY ^ 2) 4 2 = q11EdgeS003G024082P00LogH4 := by
  have hBridge1 : q11EdgeS003G024082P00LogY = N3.frac (35804497075) (585560310963) := rfl
  have hInt2 : (585560310963 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (585560310963 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (342880877775085257987369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (35804497075 : Int) * (35804497075 : Int) * (342880877775085257987369 : Int) = (1281962010793683555625 : Int) * 585560310963 * 585560310963 := rfl
  have hBridge6 : (q11EdgeS003G024082P00LogY * q11EdgeS003G024082P00LogY) = N3.frac (1281962010793683555625) (342880877775085257987369) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G024082P00LogY ^ 2) = (q11EdgeS003G024082P00LogY * q11EdgeS003G024082P00LogY) := pow_two q11EdgeS003G024082P00LogY
  have hBridge8 : (q11EdgeS003G024082P00LogY ^ 2) = N3.frac (1281962010793683555625) (342880877775085257987369) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G024082P00LogH4 = N3.frac (46706510044729394936564) (419076628391770870873451) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G024082P00LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (342880877775085257987369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (3771689655525937837861059 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1281962010793683555625 : Int) * (1 : Int) * (3771689655525937837861059 : Int) = (1281962010793683555625 : Int) * 342880877775085257987369 * 11 := rfl
  have hBridge23 : ((q11EdgeS003G024082P00LogY ^ 2) * q11EdgeS003G024082P00LogH5) = N3.frac (1281962010793683555625) (3771689655525937837861059) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (3771689655525937837861059 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (419076628391770870873451 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 3771689655525937837861059 + (1281962010793683555625 : Int) * 9) * (419076628391770870873451 : Int) = (46706510044729394936564 : Int) * 9 * 3771689655525937837861059 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS003G024082P00LogY ^ 2) * q11EdgeS003G024082P00LogH5)) = N3.frac (46706510044729394936564) (419076628391770870873451) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (419076628391770870873451 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (419076628391770870873451 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (46706510044729394936564 : Int) * 419076628391770870873451 = (46706510044729394936564 : Int) * 419076628391770870873451 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS003G024082P00LogY ^ 2) * q11EdgeS003G024082P00LogH5)) = q11EdgeS003G024082P00LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G024082P00LogY ^ 2) 4 1 q11EdgeS003G024082P00LogH5 q11EdgeS003G024082P00LogH4 q11EdgeS003G024082P00LogH5_exact hBridge32
theorem q11EdgeS003G024082P00LogH3_exact : hsum (q11EdgeS003G024082P00LogY ^ 2) 3 3 = q11EdgeS003G024082P00LogH3 := by
  have hBridge1 : q11EdgeS003G024082P00LogY = N3.frac (35804497075) (585560310963) := rfl
  have hInt2 : (585560310963 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (585560310963 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (342880877775085257987369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (35804497075 : Int) * (35804497075 : Int) * (342880877775085257987369 : Int) = (1281962010793683555625 : Int) * 585560310963 * 585560310963 := rfl
  have hBridge6 : (q11EdgeS003G024082P00LogY * q11EdgeS003G024082P00LogY) = N3.frac (1281962010793683555625) (342880877775085257987369) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G024082P00LogY ^ 2) = (q11EdgeS003G024082P00LogY * q11EdgeS003G024082P00LogY) := pow_two q11EdgeS003G024082P00LogY
  have hBridge8 : (q11EdgeS003G024082P00LogY ^ 2) = N3.frac (1281962010793683555625) (342880877775085257987369) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G024082P00LogH3 = N3.frac (144112493998732289139669807614428924723238047919) (1005853535385955286951585899718007970707488082933) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G024082P00LogH4 = N3.frac (46706510044729394936564) (419076628391770870873451) := rfl
  have hInt19 : (342880877775085257987369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (419076628391770870873451 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (143693362197993612421655128531143995815355440419 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1281962010793683555625 : Int) * (46706510044729394936564 : Int) * (143693362197993612421655128531143995815355440419 : Int) = (59875971534096674002097011897846986840372500 : Int) * 342880877775085257987369 * 419076628391770870873451 := rfl
  have hBridge23 : ((q11EdgeS003G024082P00LogY ^ 2) * q11EdgeS003G024082P00LogH4) = N3.frac (59875971534096674002097011897846986840372500) (143693362197993612421655128531143995815355440419) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (143693362197993612421655128531143995815355440419 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1005853535385955286951585899718007970707488082933 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 143693362197993612421655128531143995815355440419 + (59875971534096674002097011897846986840372500 : Int) * 7) * (1005853535385955286951585899718007970707488082933 : Int) = (144112493998732289139669807614428924723238047919 : Int) * 7 * 143693362197993612421655128531143995815355440419 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS003G024082P00LogY ^ 2) * q11EdgeS003G024082P00LogH4)) = N3.frac (144112493998732289139669807614428924723238047919) (1005853535385955286951585899718007970707488082933) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1005853535385955286951585899718007970707488082933 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1005853535385955286951585899718007970707488082933 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (144112493998732289139669807614428924723238047919 : Int) * 1005853535385955286951585899718007970707488082933 = (144112493998732289139669807614428924723238047919 : Int) * 1005853535385955286951585899718007970707488082933 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS003G024082P00LogY ^ 2) * q11EdgeS003G024082P00LogH4)) = q11EdgeS003G024082P00LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G024082P00LogY ^ 2) 3 2 q11EdgeS003G024082P00LogH4 q11EdgeS003G024082P00LogH3 q11EdgeS003G024082P00LogH4_exact hBridge32
theorem q11EdgeS003G024082P00LogH2_exact : hsum (q11EdgeS003G024082P00LogY ^ 2) 2 4 = q11EdgeS003G024082P00LogH2 := by
  have hBridge1 : q11EdgeS003G024082P00LogY = N3.frac (35804497075) (585560310963) := rfl
  have hInt2 : (585560310963 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (585560310963 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (342880877775085257987369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (35804497075 : Int) * (35804497075 : Int) * (342880877775085257987369 : Int) = (1281962010793683555625 : Int) * 585560310963 * 585560310963 := rfl
  have hBridge6 : (q11EdgeS003G024082P00LogY * q11EdgeS003G024082P00LogY) = N3.frac (1281962010793683555625) (342880877775085257987369) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G024082P00LogY ^ 2) = (q11EdgeS003G024082P00LogY * q11EdgeS003G024082P00LogY) := pow_two q11EdgeS003G024082P00LogY
  have hBridge8 : (q11EdgeS003G024082P00LogY ^ 2) = N3.frac (1281962010793683555625) (342880877775085257987369) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G024082P00LogH2 = N3.frac (345811676839244666742298239967981491624213781013881969855671599998445152) (1724439715631545646224383884970093075258913390328237284275217098692366385) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G024082P00LogH3 = N3.frac (144112493998732289139669807614428924723238047919) (1005853535385955286951585899718007970707488082933) := rfl
  have hInt19 : (342880877775085257987369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1005853535385955286951585899718007970707488082933 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (344887943126309129244876776994018615051782678065647456855043419738473277 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1281962010793683555625 : Int) * (144112493998732289139669807614428924723238047919 : Int) * (344887943126309129244876776994018615051782678065647456855043419738473277 : Int) = (184746742587107499484292594792575314486220589646902600125636051994375 : Int) * 342880877775085257987369 * 1005853535385955286951585899718007970707488082933 := rfl
  have hBridge23 : ((q11EdgeS003G024082P00LogY ^ 2) * q11EdgeS003G024082P00LogH3) = N3.frac (184746742587107499484292594792575314486220589646902600125636051994375) (344887943126309129244876776994018615051782678065647456855043419738473277) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (344887943126309129244876776994018615051782678065647456855043419738473277 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1724439715631545646224383884970093075258913390328237284275217098692366385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 344887943126309129244876776994018615051782678065647456855043419738473277 + (184746742587107499484292594792575314486220589646902600125636051994375 : Int) * 5) * (1724439715631545646224383884970093075258913390328237284275217098692366385 : Int) = (345811676839244666742298239967981491624213781013881969855671599998445152 : Int) * 5 * 344887943126309129244876776994018615051782678065647456855043419738473277 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS003G024082P00LogY ^ 2) * q11EdgeS003G024082P00LogH3)) = N3.frac (345811676839244666742298239967981491624213781013881969855671599998445152) (1724439715631545646224383884970093075258913390328237284275217098692366385) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1724439715631545646224383884970093075258913390328237284275217098692366385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1724439715631545646224383884970093075258913390328237284275217098692366385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (345811676839244666742298239967981491624213781013881969855671599998445152 : Int) * 1724439715631545646224383884970093075258913390328237284275217098692366385 = (345811676839244666742298239967981491624213781013881969855671599998445152 : Int) * 1724439715631545646224383884970093075258913390328237284275217098692366385 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS003G024082P00LogY ^ 2) * q11EdgeS003G024082P00LogH3)) = q11EdgeS003G024082P00LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G024082P00LogY ^ 2) 2 3 q11EdgeS003G024082P00LogH3 q11EdgeS003G024082P00LogH2 q11EdgeS003G024082P00LogH3_exact hBridge32
theorem q11EdgeS003G024082P00LogH1_exact : hsum (q11EdgeS003G024082P00LogY ^ 2) 1 5 = q11EdgeS003G024082P00LogH1 := by
  have hBridge1 : q11EdgeS003G024082P00LogY = N3.frac (35804497075) (585560310963) := rfl
  have hInt2 : (585560310963 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (585560310963 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (342880877775085257987369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (35804497075 : Int) * (35804497075 : Int) * (342880877775085257987369 : Int) = (1281962010793683555625 : Int) * 585560310963 * 585560310963 := rfl
  have hBridge6 : (q11EdgeS003G024082P00LogY * q11EdgeS003G024082P00LogY) = N3.frac (1281962010793683555625) (342880877775085257987369) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G024082P00LogY ^ 2) = (q11EdgeS003G024082P00LogY * q11EdgeS003G024082P00LogY) := pow_two q11EdgeS003G024082P00LogY
  have hBridge8 : (q11EdgeS003G024082P00LogY ^ 2) = N3.frac (1281962010793683555625) (342880877775085257987369) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G024082P00LogH1 = N3.frac (39507157044250206844014515551651891517067464860814308903941559380008887722993264174186784062071) (118255480673192556383378055471534777746405989202560074841001182659894832420484727994933810038213) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G024082P00LogH2 = N3.frac (345811676839244666742298239967981491624213781013881969855671599998445152) (1724439715631545646224383884970093075258913390328237284275217098692366385) := rfl
  have hInt19 : (342880877775085257987369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1724439715631545646224383884970093075258913390328237284275217098692366385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (118255480673192556383378055471534777746405989202560074841001182659894832420484727994933810038213 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1281962010793683555625 : Int) * (345811676839244666742298239967981491624213781013881969855671599998445152 : Int) * (118255480673192556383378055471534777746405989202560074841001182659894832420484727994933810038213 : Int) = (88663486519354716221830394473632268265468459960950623607831826710610249498354842542180716000 : Int) * 342880877775085257987369 * 1724439715631545646224383884970093075258913390328237284275217098692366385 := rfl
  have hBridge23 : ((q11EdgeS003G024082P00LogY ^ 2) * q11EdgeS003G024082P00LogH2) = N3.frac (88663486519354716221830394473632268265468459960950623607831826710610249498354842542180716000) (118255480673192556383378055471534777746405989202560074841001182659894832420484727994933810038213) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (118255480673192556383378055471534777746405989202560074841001182659894832420484727994933810038213 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (118255480673192556383378055471534777746405989202560074841001182659894832420484727994933810038213 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 118255480673192556383378055471534777746405989202560074841001182659894832420484727994933810038213 + (88663486519354716221830394473632268265468459960950623607831826710610249498354842542180716000 : Int) * 3) * (118255480673192556383378055471534777746405989202560074841001182659894832420484727994933810038213 : Int) = (39507157044250206844014515551651891517067464860814308903941559380008887722993264174186784062071 : Int) * 3 * 118255480673192556383378055471534777746405989202560074841001182659894832420484727994933810038213 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS003G024082P00LogY ^ 2) * q11EdgeS003G024082P00LogH2)) = N3.frac (39507157044250206844014515551651891517067464860814308903941559380008887722993264174186784062071) (118255480673192556383378055471534777746405989202560074841001182659894832420484727994933810038213) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (118255480673192556383378055471534777746405989202560074841001182659894832420484727994933810038213 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (118255480673192556383378055471534777746405989202560074841001182659894832420484727994933810038213 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (39507157044250206844014515551651891517067464860814308903941559380008887722993264174186784062071 : Int) * 118255480673192556383378055471534777746405989202560074841001182659894832420484727994933810038213 = (39507157044250206844014515551651891517067464860814308903941559380008887722993264174186784062071 : Int) * 118255480673192556383378055471534777746405989202560074841001182659894832420484727994933810038213 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS003G024082P00LogY ^ 2) * q11EdgeS003G024082P00LogH2)) = q11EdgeS003G024082P00LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G024082P00LogY ^ 2) 1 4 q11EdgeS003G024082P00LogH2 q11EdgeS003G024082P00LogH1 q11EdgeS003G024082P00LogH2_exact hBridge32
theorem q11EdgeS003G024082P00LogH0_exact : hsum (q11EdgeS003G024082P00LogY ^ 2) 0 6 = q11EdgeS003G024082P00LogH0 := by
  have hBridge1 : q11EdgeS003G024082P00LogY = N3.frac (35804497075) (585560310963) := rfl
  have hInt2 : (585560310963 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (585560310963 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (342880877775085257987369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (35804497075 : Int) * (35804497075 : Int) * (342880877775085257987369 : Int) = (1281962010793683555625 : Int) * 585560310963 * 585560310963 := rfl
  have hBridge6 : (q11EdgeS003G024082P00LogY * q11EdgeS003G024082P00LogY) = N3.frac (1281962010793683555625) (342880877775085257987369) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G024082P00LogY ^ 2) = (q11EdgeS003G024082P00LogY * q11EdgeS003G024082P00LogY) := pow_two q11EdgeS003G024082P00LogY
  have hBridge8 : (q11EdgeS003G024082P00LogY ^ 2) = N3.frac (1281962010793683555625) (342880877775085257987369) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G024082P00LogH0 = N3.frac (40598189689424082703590581528797396054823834510871214805327750552290195183986028094039682781353171199928282601342530972) (40547543014938893868606397154341524986702165822711118042764756887481107203036862801330394597563829199888304009361331597) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G024082P00LogH1 = N3.frac (39507157044250206844014515551651891517067464860814308903941559380008887722993264174186784062071) (118255480673192556383378055471534777746405989202560074841001182659894832420484727994933810038213) := rfl
  have hInt19 : (342880877775085257987369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (118255480673192556383378055471534777746405989202560074841001182659894832420484727994933810038213 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (40547543014938893868606397154341524986702165822711118042764756887481107203036862801330394597563829199888304009361331597 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1281962010793683555625 : Int) * (39507157044250206844014515551651891517067464860814308903941559380008887722993264174186784062071 : Int) * (40547543014938893868606397154341524986702165822711118042764756887481107203036862801330394597563829199888304009361331597 : Int) = (50646674485188834984184374455871068121668688160096762562993664809087980949165292709288183789342000039978591981199375 : Int) * 342880877775085257987369 * 118255480673192556383378055471534777746405989202560074841001182659894832420484727994933810038213 := rfl
  have hBridge23 : ((q11EdgeS003G024082P00LogY ^ 2) * q11EdgeS003G024082P00LogH1) = N3.frac (50646674485188834984184374455871068121668688160096762562993664809087980949165292709288183789342000039978591981199375) (40547543014938893868606397154341524986702165822711118042764756887481107203036862801330394597563829199888304009361331597) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (40547543014938893868606397154341524986702165822711118042764756887481107203036862801330394597563829199888304009361331597 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (40547543014938893868606397154341524986702165822711118042764756887481107203036862801330394597563829199888304009361331597 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 40547543014938893868606397154341524986702165822711118042764756887481107203036862801330394597563829199888304009361331597 + (50646674485188834984184374455871068121668688160096762562993664809087980949165292709288183789342000039978591981199375 : Int) * 1) * (40547543014938893868606397154341524986702165822711118042764756887481107203036862801330394597563829199888304009361331597 : Int) = (40598189689424082703590581528797396054823834510871214805327750552290195183986028094039682781353171199928282601342530972 : Int) * 1 * 40547543014938893868606397154341524986702165822711118042764756887481107203036862801330394597563829199888304009361331597 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS003G024082P00LogY ^ 2) * q11EdgeS003G024082P00LogH1)) = N3.frac (40598189689424082703590581528797396054823834510871214805327750552290195183986028094039682781353171199928282601342530972) (40547543014938893868606397154341524986702165822711118042764756887481107203036862801330394597563829199888304009361331597) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (40547543014938893868606397154341524986702165822711118042764756887481107203036862801330394597563829199888304009361331597 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (40547543014938893868606397154341524986702165822711118042764756887481107203036862801330394597563829199888304009361331597 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (40598189689424082703590581528797396054823834510871214805327750552290195183986028094039682781353171199928282601342530972 : Int) * 40547543014938893868606397154341524986702165822711118042764756887481107203036862801330394597563829199888304009361331597 = (40598189689424082703590581528797396054823834510871214805327750552290195183986028094039682781353171199928282601342530972 : Int) * 40547543014938893868606397154341524986702165822711118042764756887481107203036862801330394597563829199888304009361331597 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS003G024082P00LogY ^ 2) * q11EdgeS003G024082P00LogH1)) = q11EdgeS003G024082P00LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G024082P00LogY ^ 2) 0 5 q11EdgeS003G024082P00LogH1 q11EdgeS003G024082P00LogH0 q11EdgeS003G024082P00LogH1_exact hBridge32
theorem q11EdgeS003G024082P00LogP0_exact : (q11EdgeS003G024082P00LogY ^ 2) ^ (0 : Nat) = q11EdgeS003G024082P00LogP0 := by
  have hBridge1 : q11EdgeS003G024082P00LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS003G024082P00LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS003G024082P00LogP1_exact : (q11EdgeS003G024082P00LogY ^ 2) ^ (1 : Nat) = q11EdgeS003G024082P00LogP1 := by
  have hBridge1 : q11EdgeS003G024082P00LogP1 = N3.frac (1281962010793683555625) (342880877775085257987369) := rfl
  have hBridge2 : q11EdgeS003G024082P00LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS003G024082P00LogY = N3.frac (35804497075) (585560310963) := rfl
  have hInt4 : (585560310963 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (585560310963 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (342880877775085257987369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (35804497075 : Int) * (35804497075 : Int) * (342880877775085257987369 : Int) = (1281962010793683555625 : Int) * 585560310963 * 585560310963 := rfl
  have hBridge8 : (q11EdgeS003G024082P00LogY * q11EdgeS003G024082P00LogY) = N3.frac (1281962010793683555625) (342880877775085257987369) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G024082P00LogY ^ 2) = (q11EdgeS003G024082P00LogY * q11EdgeS003G024082P00LogY) := pow_two q11EdgeS003G024082P00LogY
  have hBridge10 : (q11EdgeS003G024082P00LogY ^ 2) = N3.frac (1281962010793683555625) (342880877775085257987369) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (342880877775085257987369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (342880877775085257987369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (1281962010793683555625 : Int) * (342880877775085257987369 : Int) = (1281962010793683555625 : Int) * 1 * 342880877775085257987369 := rfl
  have hBridge15 : (q11EdgeS003G024082P00LogP0 * (q11EdgeS003G024082P00LogY ^ 2)) = N3.frac (1281962010793683555625) (342880877775085257987369) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (342880877775085257987369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (342880877775085257987369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1281962010793683555625 : Int) * 342880877775085257987369 = (1281962010793683555625 : Int) * 342880877775085257987369 := rfl
  have hBridge19 : (q11EdgeS003G024082P00LogP0 * (q11EdgeS003G024082P00LogY ^ 2)) = q11EdgeS003G024082P00LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G024082P00LogY ^ 2) 0 q11EdgeS003G024082P00LogP0 q11EdgeS003G024082P00LogP1 q11EdgeS003G024082P00LogP0_exact hBridge19
theorem q11EdgeS003G024082P00LogP2_exact : (q11EdgeS003G024082P00LogY ^ 2) ^ (2 : Nat) = q11EdgeS003G024082P00LogP2 := by
  have hBridge1 : q11EdgeS003G024082P00LogP2 = N3.frac (1643426597118184433175877198969542469140625) (117567296343812955617717832434572360212563542161) := rfl
  have hBridge2 : q11EdgeS003G024082P00LogP1 = N3.frac (1281962010793683555625) (342880877775085257987369) := rfl
  have hBridge3 : q11EdgeS003G024082P00LogY = N3.frac (35804497075) (585560310963) := rfl
  have hInt4 : (585560310963 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (585560310963 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (342880877775085257987369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (35804497075 : Int) * (35804497075 : Int) * (342880877775085257987369 : Int) = (1281962010793683555625 : Int) * 585560310963 * 585560310963 := rfl
  have hBridge8 : (q11EdgeS003G024082P00LogY * q11EdgeS003G024082P00LogY) = N3.frac (1281962010793683555625) (342880877775085257987369) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G024082P00LogY ^ 2) = (q11EdgeS003G024082P00LogY * q11EdgeS003G024082P00LogY) := pow_two q11EdgeS003G024082P00LogY
  have hBridge10 : (q11EdgeS003G024082P00LogY ^ 2) = N3.frac (1281962010793683555625) (342880877775085257987369) := hBridge9.trans hBridge8
  have hInt11 : (342880877775085257987369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (342880877775085257987369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (117567296343812955617717832434572360212563542161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1281962010793683555625 : Int) * (1281962010793683555625 : Int) * (117567296343812955617717832434572360212563542161 : Int) = (1643426597118184433175877198969542469140625 : Int) * 342880877775085257987369 * 342880877775085257987369 := rfl
  have hBridge15 : (q11EdgeS003G024082P00LogP1 * (q11EdgeS003G024082P00LogY ^ 2)) = N3.frac (1643426597118184433175877198969542469140625) (117567296343812955617717832434572360212563542161) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (117567296343812955617717832434572360212563542161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (117567296343812955617717832434572360212563542161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1643426597118184433175877198969542469140625 : Int) * 117567296343812955617717832434572360212563542161 = (1643426597118184433175877198969542469140625 : Int) * 117567296343812955617717832434572360212563542161 := rfl
  have hBridge19 : (q11EdgeS003G024082P00LogP1 * (q11EdgeS003G024082P00LogY ^ 2)) = q11EdgeS003G024082P00LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G024082P00LogY ^ 2) 1 q11EdgeS003G024082P00LogP1 q11EdgeS003G024082P00LogP2 q11EdgeS003G024082P00LogP1_exact hBridge19
theorem q11EdgeS003G024082P00LogP3_exact : (q11EdgeS003G024082P00LogY ^ 2) ^ (3 : Nat) = q11EdgeS003G024082P00LogP3 := by
  have hBridge1 : q11EdgeS003G024082P00LogP3 = N3.frac (2106810465033448588514313216771720018776390650643223088134765625) (40311577768010157963686896012287890070987585747932819632407672436964409) := rfl
  have hBridge2 : q11EdgeS003G024082P00LogP2 = N3.frac (1643426597118184433175877198969542469140625) (117567296343812955617717832434572360212563542161) := rfl
  have hBridge3 : q11EdgeS003G024082P00LogY = N3.frac (35804497075) (585560310963) := rfl
  have hInt4 : (585560310963 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (585560310963 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (342880877775085257987369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (35804497075 : Int) * (35804497075 : Int) * (342880877775085257987369 : Int) = (1281962010793683555625 : Int) * 585560310963 * 585560310963 := rfl
  have hBridge8 : (q11EdgeS003G024082P00LogY * q11EdgeS003G024082P00LogY) = N3.frac (1281962010793683555625) (342880877775085257987369) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G024082P00LogY ^ 2) = (q11EdgeS003G024082P00LogY * q11EdgeS003G024082P00LogY) := pow_two q11EdgeS003G024082P00LogY
  have hBridge10 : (q11EdgeS003G024082P00LogY ^ 2) = N3.frac (1281962010793683555625) (342880877775085257987369) := hBridge9.trans hBridge8
  have hInt11 : (117567296343812955617717832434572360212563542161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (342880877775085257987369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (40311577768010157963686896012287890070987585747932819632407672436964409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1643426597118184433175877198969542469140625 : Int) * (1281962010793683555625 : Int) * (40311577768010157963686896012287890070987585747932819632407672436964409 : Int) = (2106810465033448588514313216771720018776390650643223088134765625 : Int) * 117567296343812955617717832434572360212563542161 * 342880877775085257987369 := rfl
  have hBridge15 : (q11EdgeS003G024082P00LogP2 * (q11EdgeS003G024082P00LogY ^ 2)) = N3.frac (2106810465033448588514313216771720018776390650643223088134765625) (40311577768010157963686896012287890070987585747932819632407672436964409) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (40311577768010157963686896012287890070987585747932819632407672436964409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (40311577768010157963686896012287890070987585747932819632407672436964409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (2106810465033448588514313216771720018776390650643223088134765625 : Int) * 40311577768010157963686896012287890070987585747932819632407672436964409 = (2106810465033448588514313216771720018776390650643223088134765625 : Int) * 40311577768010157963686896012287890070987585747932819632407672436964409 := rfl
  have hBridge19 : (q11EdgeS003G024082P00LogP2 * (q11EdgeS003G024082P00LogY ^ 2)) = q11EdgeS003G024082P00LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G024082P00LogY ^ 2) 2 q11EdgeS003G024082P00LogP2 q11EdgeS003G024082P00LogP3 q11EdgeS003G024082P00LogP2_exact hBridge19
theorem q11EdgeS003G024082P00LogP4_exact : (q11EdgeS003G024082P00LogY ^ 2) ^ (4 : Nat) = q11EdgeS003G024082P00LogP4 := by
  have hBridge1 : q11EdgeS003G024082P00LogP4 = N3.frac (2700850980115455290679179095429917556520129627493231556350171785404799780426025390625) (13822069169593935161693538951218350645683816919779749007389748622585110282913799376031224549921) := rfl
  have hBridge2 : q11EdgeS003G024082P00LogP3 = N3.frac (2106810465033448588514313216771720018776390650643223088134765625) (40311577768010157963686896012287890070987585747932819632407672436964409) := rfl
  have hBridge3 : q11EdgeS003G024082P00LogY = N3.frac (35804497075) (585560310963) := rfl
  have hInt4 : (585560310963 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (585560310963 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (342880877775085257987369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (35804497075 : Int) * (35804497075 : Int) * (342880877775085257987369 : Int) = (1281962010793683555625 : Int) * 585560310963 * 585560310963 := rfl
  have hBridge8 : (q11EdgeS003G024082P00LogY * q11EdgeS003G024082P00LogY) = N3.frac (1281962010793683555625) (342880877775085257987369) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G024082P00LogY ^ 2) = (q11EdgeS003G024082P00LogY * q11EdgeS003G024082P00LogY) := pow_two q11EdgeS003G024082P00LogY
  have hBridge10 : (q11EdgeS003G024082P00LogY ^ 2) = N3.frac (1281962010793683555625) (342880877775085257987369) := hBridge9.trans hBridge8
  have hInt11 : (40311577768010157963686896012287890070987585747932819632407672436964409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (342880877775085257987369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (13822069169593935161693538951218350645683816919779749007389748622585110282913799376031224549921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (2106810465033448588514313216771720018776390650643223088134765625 : Int) * (1281962010793683555625 : Int) * (13822069169593935161693538951218350645683816919779749007389748622585110282913799376031224549921 : Int) = (2700850980115455290679179095429917556520129627493231556350171785404799780426025390625 : Int) * 40311577768010157963686896012287890070987585747932819632407672436964409 * 342880877775085257987369 := rfl
  have hBridge15 : (q11EdgeS003G024082P00LogP3 * (q11EdgeS003G024082P00LogY ^ 2)) = N3.frac (2700850980115455290679179095429917556520129627493231556350171785404799780426025390625) (13822069169593935161693538951218350645683816919779749007389748622585110282913799376031224549921) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (13822069169593935161693538951218350645683816919779749007389748622585110282913799376031224549921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (13822069169593935161693538951218350645683816919779749007389748622585110282913799376031224549921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (2700850980115455290679179095429917556520129627493231556350171785404799780426025390625 : Int) * 13822069169593935161693538951218350645683816919779749007389748622585110282913799376031224549921 = (2700850980115455290679179095429917556520129627493231556350171785404799780426025390625 : Int) * 13822069169593935161693538951218350645683816919779749007389748622585110282913799376031224549921 := rfl
  have hBridge19 : (q11EdgeS003G024082P00LogP3 * (q11EdgeS003G024082P00LogY ^ 2)) = q11EdgeS003G024082P00LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G024082P00LogY ^ 2) 3 q11EdgeS003G024082P00LogP3 q11EdgeS003G024082P00LogP4 q11EdgeS003G024082P00LogP3_exact hBridge19
theorem q11EdgeS003G024082P00LogP5_exact : (q11EdgeS003G024082P00LogY ^ 2) ^ (5 : Nat) = q11EdgeS003G024082P00LogP5 := by
  have hBridge1 : q11EdgeS003G024082P00LogP5 = N3.frac (3462388353322900105615515426449287710507822136981282772008829263128282680382142135746407265567779541015625) (4739323209538312270356591875182775647796357044212987823180296259575713828926386561194461706208759257129801767327947849) := rfl
  have hBridge2 : q11EdgeS003G024082P00LogP4 = N3.frac (2700850980115455290679179095429917556520129627493231556350171785404799780426025390625) (13822069169593935161693538951218350645683816919779749007389748622585110282913799376031224549921) := rfl
  have hBridge3 : q11EdgeS003G024082P00LogY = N3.frac (35804497075) (585560310963) := rfl
  have hInt4 : (585560310963 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (585560310963 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (342880877775085257987369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (35804497075 : Int) * (35804497075 : Int) * (342880877775085257987369 : Int) = (1281962010793683555625 : Int) * 585560310963 * 585560310963 := rfl
  have hBridge8 : (q11EdgeS003G024082P00LogY * q11EdgeS003G024082P00LogY) = N3.frac (1281962010793683555625) (342880877775085257987369) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G024082P00LogY ^ 2) = (q11EdgeS003G024082P00LogY * q11EdgeS003G024082P00LogY) := pow_two q11EdgeS003G024082P00LogY
  have hBridge10 : (q11EdgeS003G024082P00LogY ^ 2) = N3.frac (1281962010793683555625) (342880877775085257987369) := hBridge9.trans hBridge8
  have hInt11 : (13822069169593935161693538951218350645683816919779749007389748622585110282913799376031224549921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (342880877775085257987369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4739323209538312270356591875182775647796357044212987823180296259575713828926386561194461706208759257129801767327947849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (2700850980115455290679179095429917556520129627493231556350171785404799780426025390625 : Int) * (1281962010793683555625 : Int) * (4739323209538312270356591875182775647796357044212987823180296259575713828926386561194461706208759257129801767327947849 : Int) = (3462388353322900105615515426449287710507822136981282772008829263128282680382142135746407265567779541015625 : Int) * 13822069169593935161693538951218350645683816919779749007389748622585110282913799376031224549921 * 342880877775085257987369 := rfl
  have hBridge15 : (q11EdgeS003G024082P00LogP4 * (q11EdgeS003G024082P00LogY ^ 2)) = N3.frac (3462388353322900105615515426449287710507822136981282772008829263128282680382142135746407265567779541015625) (4739323209538312270356591875182775647796357044212987823180296259575713828926386561194461706208759257129801767327947849) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (4739323209538312270356591875182775647796357044212987823180296259575713828926386561194461706208759257129801767327947849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (4739323209538312270356591875182775647796357044212987823180296259575713828926386561194461706208759257129801767327947849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (3462388353322900105615515426449287710507822136981282772008829263128282680382142135746407265567779541015625 : Int) * 4739323209538312270356591875182775647796357044212987823180296259575713828926386561194461706208759257129801767327947849 = (3462388353322900105615515426449287710507822136981282772008829263128282680382142135746407265567779541015625 : Int) * 4739323209538312270356591875182775647796357044212987823180296259575713828926386561194461706208759257129801767327947849 := rfl
  have hBridge19 : (q11EdgeS003G024082P00LogP4 * (q11EdgeS003G024082P00LogY ^ 2)) = q11EdgeS003G024082P00LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G024082P00LogY ^ 2) 4 q11EdgeS003G024082P00LogP4 q11EdgeS003G024082P00LogP5 q11EdgeS003G024082P00LogP4_exact hBridge19
theorem q11EdgeS003G024082P00LogP6_exact : (q11EdgeS003G024082P00LogY ^ 2) ^ (6 : Nat) = q11EdgeS003G024082P00LogP6 := by
  have hBridge1 : q11EdgeS003G024082P00LogP6 = N3.frac (4438650335574455897643986582838546349262214626271484542837200814468275986244082608712961112499214383492436966955661773681640625) (1625023302146330828910257760387970992700529368877799931469006198658244463238394194116246546785748670240024057678774609216815476029590732719281) := rfl
  have hBridge2 : q11EdgeS003G024082P00LogP5 = N3.frac (3462388353322900105615515426449287710507822136981282772008829263128282680382142135746407265567779541015625) (4739323209538312270356591875182775647796357044212987823180296259575713828926386561194461706208759257129801767327947849) := rfl
  have hBridge3 : q11EdgeS003G024082P00LogY = N3.frac (35804497075) (585560310963) := rfl
  have hInt4 : (585560310963 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (585560310963 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (342880877775085257987369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (35804497075 : Int) * (35804497075 : Int) * (342880877775085257987369 : Int) = (1281962010793683555625 : Int) * 585560310963 * 585560310963 := rfl
  have hBridge8 : (q11EdgeS003G024082P00LogY * q11EdgeS003G024082P00LogY) = N3.frac (1281962010793683555625) (342880877775085257987369) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G024082P00LogY ^ 2) = (q11EdgeS003G024082P00LogY * q11EdgeS003G024082P00LogY) := pow_two q11EdgeS003G024082P00LogY
  have hBridge10 : (q11EdgeS003G024082P00LogY ^ 2) = N3.frac (1281962010793683555625) (342880877775085257987369) := hBridge9.trans hBridge8
  have hInt11 : (4739323209538312270356591875182775647796357044212987823180296259575713828926386561194461706208759257129801767327947849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (342880877775085257987369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1625023302146330828910257760387970992700529368877799931469006198658244463238394194116246546785748670240024057678774609216815476029590732719281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3462388353322900105615515426449287710507822136981282772008829263128282680382142135746407265567779541015625 : Int) * (1281962010793683555625 : Int) * (1625023302146330828910257760387970992700529368877799931469006198658244463238394194116246546785748670240024057678774609216815476029590732719281 : Int) = (4438650335574455897643986582838546349262214626271484542837200814468275986244082608712961112499214383492436966955661773681640625 : Int) * 4739323209538312270356591875182775647796357044212987823180296259575713828926386561194461706208759257129801767327947849 * 342880877775085257987369 := rfl
  have hBridge15 : (q11EdgeS003G024082P00LogP5 * (q11EdgeS003G024082P00LogY ^ 2)) = N3.frac (4438650335574455897643986582838546349262214626271484542837200814468275986244082608712961112499214383492436966955661773681640625) (1625023302146330828910257760387970992700529368877799931469006198658244463238394194116246546785748670240024057678774609216815476029590732719281) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1625023302146330828910257760387970992700529368877799931469006198658244463238394194116246546785748670240024057678774609216815476029590732719281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1625023302146330828910257760387970992700529368877799931469006198658244463238394194116246546785748670240024057678774609216815476029590732719281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (4438650335574455897643986582838546349262214626271484542837200814468275986244082608712961112499214383492436966955661773681640625 : Int) * 1625023302146330828910257760387970992700529368877799931469006198658244463238394194116246546785748670240024057678774609216815476029590732719281 = (4438650335574455897643986582838546349262214626271484542837200814468275986244082608712961112499214383492436966955661773681640625 : Int) * 1625023302146330828910257760387970992700529368877799931469006198658244463238394194116246546785748670240024057678774609216815476029590732719281 := rfl
  have hBridge19 : (q11EdgeS003G024082P00LogP5 * (q11EdgeS003G024082P00LogY ^ 2)) = q11EdgeS003G024082P00LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G024082P00LogY ^ 2) 5 q11EdgeS003G024082P00LogP5 q11EdgeS003G024082P00LogP6 q11EdgeS003G024082P00LogP5_exact hBridge19
def q11EdgeS003G024082P00LogPositive : QI := ⟨((829437772037 : Rat) / 549755813888), ((414718886019 : Rat) / 274877906944)⟩
theorem q11EdgeS003G024082P00LogPositive_exact : logPos q11EdgeS003G024082P00LogArgument q11EdgeS003G024082P00LogK = q11EdgeS003G024082P00LogPositive := by
  refine q11LogPos082_exact q11EdgeS003G024082P00LogArgument q11EdgeS003G024082P00LogK q11EdgeS003G024082P00LogDown q11EdgeS003G024082P00LogUp q11EdgeS003G024082P00LogY q11EdgeS003G024082P00LogH0 q11EdgeS003G024082P00LogP6 q11EdgeS003G024082P00LogPositive
    q11EdgeS003G024082P00LogDown_exact q11EdgeS003G024082P00LogUp_exact q11EdgeS003G024082P00LogY_exact q11EdgeS003G024082P00LogH0_exact q11EdgeS003G024082P00LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G024082P00LogDown = N3.frac (310682404019) (274877906944) := rfl
  have hBridge5 : q11EdgeS003G024082P00LogUp = N3.frac (1242729616077) (1099511627776) := rfl
  have hBridge6 : q11EdgeS003G024082P00LogY = N3.frac (35804497075) (585560310963) := rfl
  have hBridge7 : q11EdgeS003G024082P00LogH0 = N3.frac (40598189689424082703590581528797396054823834510871214805327750552290195183986028094039682781353171199928282601342530972) (40547543014938893868606397154341524986702165822711118042764756887481107203036862801330394597563829199888304009361331597) := rfl
  have hBridge8 : q11EdgeS003G024082P00LogP6 = N3.frac (4438650335574455897643986582838546349262214626271484542837200814468275986244082608712961112499214383492436966955661773681640625) (1625023302146330828910257760387970992700529368877799931469006198658244463238394194116246546785748670240024057678774609216815476029590732719281) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (274877906944 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 274877906943 rfl
  have hInt11 : (0 : Int) * 274877906944 < (310682404019 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 310682404018 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS003G024082P00LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt14 : 0 < (585560310963 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 585560310962 rfl
  have hInt15 : (0 : Int) * 585560310963 ≤ (35804497075 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 35804497075 rfl
  have hBridge16 : (0 : Rat) ≤ q11EdgeS003G024082P00LogY := by simpa only [hBridge1, hBridge6] using N3.le hInt13 hInt14 hInt15
  have hInt17 : (585560310963 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (40547543014938893868606397154341524986702165822711118042764756887481107203036862801330394597563829199888304009361331597 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (23743031896613237248144415981147301676716954659012313008838730975290533135597804559898993150652971068527614780588300992967077397911 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (35804497075 : Int) * (40598189689424082703590581528797396054823834510871214805327750552290195183986028094039682781353171199928282601342530972 : Int) * (23743031896613237248144415981147301676716954659012313008838730975290533135597804559898993150652971068527614780588300992967077397911 : Int) = (1453597763985279727595267068345375395312556522384772466199054139065803928016206829733911647078887482769806434609542041260070906900 : Int) * 585560310963 * 40547543014938893868606397154341524986702165822711118042764756887481107203036862801330394597563829199888304009361331597 := rfl
  have hBridge21 : (q11EdgeS003G024082P00LogY * q11EdgeS003G024082P00LogH0) = N3.frac (1453597763985279727595267068345375395312556522384772466199054139065803928016206829733911647078887482769806434609542041260070906900) (23743031896613237248144415981147301676716954659012313008838730975290533135597804559898993150652971068527614780588300992967077397911) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (23743031896613237248144415981147301676716954659012313008838730975290533135597804559898993150652971068527614780588300992967077397911 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (23743031896613237248144415981147301676716954659012313008838730975290533135597804559898993150652971068527614780588300992967077397911 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2 : Int) * (1453597763985279727595267068345375395312556522384772466199054139065803928016206829733911647078887482769806434609542041260070906900 : Int) * (23743031896613237248144415981147301676716954659012313008838730975290533135597804559898993150652971068527614780588300992967077397911 : Int) = (2907195527970559455190534136690750790625113044769544932398108278131607856032413659467823294157774965539612869219084082520141813800 : Int) * 1 * 23743031896613237248144415981147301676716954659012313008838730975290533135597804559898993150652971068527614780588300992967077397911 := rfl
  have hBridge26 : ((2 : Rat) * (q11EdgeS003G024082P00LogY * q11EdgeS003G024082P00LogH0)) = N3.frac (2907195527970559455190534136690750790625113044769544932398108278131607856032413659467823294157774965539612869219084082520141813800) (23743031896613237248144415981147301676716954659012313008838730975290533135597804559898993150652971068527614780588300992967077397911) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge21).trans (N3.mul hInt22 hInt23 hInt24 hInt25)
  have hInt27 : (585560310963 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1625023302146330828910257760387970992700529368877799931469006198658244463238394194116246546785748670240024057678774609216815476029590732719281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (951549150126926585506164084593264238010345780374798662218291359082896181257547126307483112906237919482512231062984308137787276032478022040725200945777603 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (35804497075 : Int) * (4438650335574455897643986582838546349262214626271484542837200814468275986244082608712961112499214383492436966955661773681640625 : Int) * (951549150126926585506164084593264238010345780374798662218291359082896181257547126307483112906237919482512231062984308137787276032478022040725200945777603 : Int) = (158923642957023374631910616996581977959410891994359586469922268762817005229768995999721585667066867333552887667985863630473613739013671875 : Int) * 585560310963 * 1625023302146330828910257760387970992700529368877799931469006198658244463238394194116246546785748670240024057678774609216815476029590732719281 := rfl
  have hBridge31 : (q11EdgeS003G024082P00LogY * q11EdgeS003G024082P00LogP6) = N3.frac (158923642957023374631910616996581977959410891994359586469922268762817005229768995999721585667066867333552887667985863630473613739013671875) (951549150126926585506164084593264238010345780374798662218291359082896181257547126307483112906237919482512231062984308137787276032478022040725200945777603) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge8).trans (N3.mul hInt27 hInt28 hInt29 hInt30)
  have hInt32 : (585560310963 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (585560310963 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (342880877775085257987369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (35804497075 : Int) * (35804497075 : Int) * (342880877775085257987369 : Int) = (1281962010793683555625 : Int) * 585560310963 * 585560310963 := rfl
  have hBridge36 : (q11EdgeS003G024082P00LogY * q11EdgeS003G024082P00LogY) = N3.frac (1281962010793683555625) (342880877775085257987369) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt32 hInt33 hInt34 hInt35)
  have hBridge37 : (q11EdgeS003G024082P00LogY ^ 2) = (q11EdgeS003G024082P00LogY * q11EdgeS003G024082P00LogY) := pow_two q11EdgeS003G024082P00LogY
  have hBridge38 : (q11EdgeS003G024082P00LogY ^ 2) = N3.frac (1281962010793683555625) (342880877775085257987369) := hBridge37.trans hBridge36
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (342880877775085257987369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (342880877775085257987369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((1 : Int) * 342880877775085257987369 - (1281962010793683555625 : Int) * 1) * (342880877775085257987369 : Int) = (341598915764291574431744 : Int) * 1 * 342880877775085257987369 := rfl
  have hBridge43 : ((1 : Rat) - (q11EdgeS003G024082P00LogY ^ 2)) = N3.frac (341598915764291574431744) (342880877775085257987369) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge38).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (951549150126926585506164084593264238010345780374798662218291359082896181257547126307483112906237919482512231062984308137787276032478022040725200945777603 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (342880877775085257987369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (947991500981307262829146697679703848305713332234323626682571597468636577306813674281834725634096541807144133382790652794879739976685210985924718103625728 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (341598915764291574431744 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (158923642957023374631910616996581977959410891994359586469922268762817005229768995999721585667066867333552887667985863630473613739013671875 : Int) * 342880877775085257987369 * (947991500981307262829146697679703848305713332234323626682571597468636577306813674281834725634096541807144133382790652794879739976685210985924718103625728 : Int) = (158923642957023374631910616996581977959410891994359586469922268762817005229768995999721585667066867333552887667985863630473613739013671875 : Int) * 951549150126926585506164084593264238010345780374798662218291359082896181257547126307483112906237919482512231062984308137787276032478022040725200945777603 * (341598915764291574431744 : Int) := rfl
  have hBridge49 : ((q11EdgeS003G024082P00LogY * q11EdgeS003G024082P00LogP6) / ((1 : Rat) - (q11EdgeS003G024082P00LogY ^ 2))) = N3.frac (158923642957023374631910616996581977959410891994359586469922268762817005229768995999721585667066867333552887667985863630473613739013671875) (947991500981307262829146697679703848305713332234323626682571597468636577306813674281834725634096541807144133382790652794879739976685210985924718103625728) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge31 hBridge43).trans (N3.div hInt44 hInt47 hInt45 hInt46 hInt48)
  have hInt50 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (947991500981307262829146697679703848305713332234323626682571597468636577306813674281834725634096541807144133382790652794879739976685210985924718103625728 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (473995750490653631414573348839851924152856666117161813341285798734318288653406837140917362817048270903572066691395326397439869988342605492962359051812864 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (2 : Int) * (158923642957023374631910616996581977959410891994359586469922268762817005229768995999721585667066867333552887667985863630473613739013671875 : Int) * (473995750490653631414573348839851924152856666117161813341285798734318288653406837140917362817048270903572066691395326397439869988342605492962359051812864 : Int) = (158923642957023374631910616996581977959410891994359586469922268762817005229768995999721585667066867333552887667985863630473613739013671875 : Int) * 1 * 947991500981307262829146697679703848305713332234323626682571597468636577306813674281834725634096541807144133382790652794879739976685210985924718103625728 := rfl
  have hBridge54 : ((2 : Rat) * ((q11EdgeS003G024082P00LogY * q11EdgeS003G024082P00LogP6) / ((1 : Rat) - (q11EdgeS003G024082P00LogY ^ 2)))) = N3.frac (158923642957023374631910616996581977959410891994359586469922268762817005229768995999721585667066867333552887667985863630473613739013671875) (473995750490653631414573348839851924152856666117161813341285798734318288653406837140917362817048270903572066691395326397439869988342605492962359051812864) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge49).trans (N3.mul hInt50 hInt51 hInt52 hInt53)
  have hInt55 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge56 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt55
  have hBridge57 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge58 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge60 : (q11EdgeS003G024082P00LogK : Rat) = (2 : Rat) := by simp only [q11EdgeS003G024082P00LogK, Int.cast_ofNat]
  have hBridge61 : (q11EdgeS003G024082P00LogK : Rat) = N3.frac (2) (1) := hBridge60.trans hBridge59
  have hInt62 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : (0 : Int) * 1 ≤ (2 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hBridge65 : (0 : Rat) ≤ (q11EdgeS003G024082P00LogK : Rat) := by simpa only [hBridge1, hBridge61] using N3.le hInt62 hInt63 hInt64
  have hInt66 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt67 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : ((1242729616077 : Int) * 274877906944 - (310682404019 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 274877906944 := rfl
  have hBridge70 : (q11EdgeS003G024082P00LogUp - q11EdgeS003G024082P00LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt66 hInt67 hInt68 hInt69)
  have hInt71 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt72 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1242729616076 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (310682404019 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (1 : Int) * 274877906944 * (1242729616076 : Int) = (1 : Int) * 1099511627776 * (310682404019 : Int) := rfl
  have hBridge76 : ((q11EdgeS003G024082P00LogUp - q11EdgeS003G024082P00LogDown) / q11EdgeS003G024082P00LogDown) = N3.frac (1) (1242729616076) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge70 hBridge4).trans (N3.div hInt71 hInt74 hInt72 hInt73 hInt75)
  have hInt77 : (23743031896613237248144415981147301676716954659012313008838730975290533135597804559898993150652971068527614780588300992967077397911 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt78 : (473995750490653631414573348839851924152856666117161813341285798734318288653406837140917362817048270903572066691395326397439869988342605492962359051812864 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (36497672787780329618922147860668598159769963291021459627279006502542508226312326459850636936912716859575049135237440132602869989102380622958101646989590528 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : ((2907195527970559455190534136690750790625113044769544932398108278131607856032413659467823294157774965539612869219084082520141813800 : Int) * 473995750490653631414573348839851924152856666117161813341285798734318288653406837140917362817048270903572066691395326397439869988342605492962359051812864 - (158923642957023374631910616996581977959410891994359586469922268762817005229768995999721585667066867333552887667985863630473613739013671875 : Int) * 23743031896613237248144415981147301676716954659012313008838730975290533135597804559898993150652971068527614780588300992967077397911) * (36497672787780329618922147860668598159769963291021459627279006502542508226312326459850636936912716859575049135237440132602869989102380622958101646989590528 : Int) = (4468926781212919153782790035971499685583171503433106718321791510904734234843137897586285722458200791904567590038101338395779099610506477663710724004968025 : Int) * 23743031896613237248144415981147301676716954659012313008838730975290533135597804559898993150652971068527614780588300992967077397911 * 473995750490653631414573348839851924152856666117161813341285798734318288653406837140917362817048270903572066691395326397439869988342605492962359051812864 := rfl
  have hBridge81 : (((2 : Rat) * (q11EdgeS003G024082P00LogY * q11EdgeS003G024082P00LogH0)) - ((2 : Rat) * ((q11EdgeS003G024082P00LogY * q11EdgeS003G024082P00LogP6) / ((1 : Rat) - (q11EdgeS003G024082P00LogY ^ 2))))) = N3.frac (4468926781212919153782790035971499685583171503433106718321791510904734234843137897586285722458200791904567590038101338395779099610506477663710724004968025) (36497672787780329618922147860668598159769963291021459627279006502542508226312326459850636936912716859575049135237440132602869989102380622958101646989590528) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge26 hBridge54).trans (N3.sub hInt77 hInt78 hInt79 hInt80)
  have hInt82 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt83 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (2 : Int) * (693147180559945309417 : Int) * (500000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge86 : ((q11EdgeS003G024082P00LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge57).trans (N3.mul hInt82 hInt83 hInt84 hInt85)
  have hInt87 : (36497672787780329618922147860668598159769963291021459627279006502542508226312326459850636936912716859575049135237440132602869989102380622958101646989590528 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (17403446573152699288807939462980555610547048230658273519172194720526937592655337552953070133644445829188847129458160463620600695182028113822031806464000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : ((4468926781212919153782790035971499685583171503433106718321791510904734234843137897586285722458200791904567590038101338395779099610506477663710724004968025 : Int) * 500000000000000000000 + (693147180559945309417 : Int) * 36497672787780329618922147860668598159769963291021459627279006502542508226312326459850636936912716859575049135237440132602869989102380622958101646989590528) * (17403446573152699288807939462980555610547048230658273519172194720526937592655337552953070133644445829188847129458160463620600695182028113822031806464000000000000000000000 : Int) = (26257250194984277910110315410847504953065517479571939769579823508143507303687362289100378585525673981236749126555618624395276675673987049629271233349088303459581961421101 : Int) * 36497672787780329618922147860668598159769963291021459627279006502542508226312326459850636936912716859575049135237440132602869989102380622958101646989590528 * 500000000000000000000 := rfl
  have hBridge91 : ((((2 : Rat) * (q11EdgeS003G024082P00LogY * q11EdgeS003G024082P00LogH0)) - ((2 : Rat) * ((q11EdgeS003G024082P00LogY * q11EdgeS003G024082P00LogP6) / ((1 : Rat) - (q11EdgeS003G024082P00LogY ^ 2))))) + ((q11EdgeS003G024082P00LogK : Rat) * L2.lo)) = N3.frac (26257250194984277910110315410847504953065517479571939769579823508143507303687362289100378585525673981236749126555618624395276675673987049629271233349088303459581961421101) (17403446573152699288807939462980555610547048230658273519172194720526937592655337552953070133644445829188847129458160463620600695182028113822031806464000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge81 hBridge86).trans (N3.add hInt87 hInt88 hInt89 hInt90)
  have hInt92 : (23743031896613237248144415981147301676716954659012313008838730975290533135597804559898993150652971068527614780588300992967077397911 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (473995750490653631414573348839851924152856666117161813341285798734318288653406837140917362817048270903572066691395326397439869988342605492962359051812864 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (36497672787780329618922147860668598159769963291021459627279006502542508226312326459850636936912716859575049135237440132602869989102380622958101646989590528 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : ((2907195527970559455190534136690750790625113044769544932398108278131607856032413659467823294157774965539612869219084082520141813800 : Int) * 473995750490653631414573348839851924152856666117161813341285798734318288653406837140917362817048270903572066691395326397439869988342605492962359051812864 + (158923642957023374631910616996581977959410891994359586469922268762817005229768995999721585667066867333552887667985863630473613739013671875 : Int) * 23743031896613237248144415981147301676716954659012313008838730975290533135597804559898993150652971068527614780588300992967077397911) * (36497672787780329618922147860668598159769963291021459627279006502542508226312326459850636936912716859575049135237440132602869989102380622958101646989590528 : Int) = (4468926781212943628023805417571192999818188977057712467599158642281050602872527371405091106883584749028760318335670705540479969433505570600226532110436775 : Int) * 23743031896613237248144415981147301676716954659012313008838730975290533135597804559898993150652971068527614780588300992967077397911 * 473995750490653631414573348839851924152856666117161813341285798734318288653406837140917362817048270903572066691395326397439869988342605492962359051812864 := rfl
  have hBridge96 : (((2 : Rat) * (q11EdgeS003G024082P00LogY * q11EdgeS003G024082P00LogH0)) + ((2 : Rat) * ((q11EdgeS003G024082P00LogY * q11EdgeS003G024082P00LogP6) / ((1 : Rat) - (q11EdgeS003G024082P00LogY ^ 2))))) = N3.frac (4468926781212943628023805417571192999818188977057712467599158642281050602872527371405091106883584749028760318335670705540479969433505570600226532110436775) (36497672787780329618922147860668598159769963291021459627279006502542508226312326459850636936912716859575049135237440132602869989102380622958101646989590528) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge26 hBridge54).trans (N3.add hInt92 hInt93 hInt94 hInt95)
  have hInt97 : (36497672787780329618922147860668598159769963291021459627279006502542508226312326459850636936912716859575049135237440132602869989102380622958101646989590528 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1242729616076 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (36497672787780329618922147860668598159769963291021459627279006502542508226312326459850636936912716859575049135237440132602869989102380622958101646989590528 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : ((4468926781212943628023805417571192999818188977057712467599158642281050602872527371405091106883584749028760318335670705540479969433505570600226532110436775 : Int) * 1242729616076 + (1 : Int) * 36497672787780329618922147860668598159769963291021459627279006502542508226312326459850636936912716859575049135237440132602869989102380622958101646989590528) * (36497672787780329618922147860668598159769963291021459627279006502542508226312326459850636936912716859575049135237440132602869989102380622958101646989590528 : Int) = (4468926781242312585128910965227936159175514632076634309653000384498922582913907698292840615233904513438630481729624066282867704334144972547700346941409703 : Int) * 36497672787780329618922147860668598159769963291021459627279006502542508226312326459850636936912716859575049135237440132602869989102380622958101646989590528 * 1242729616076 := rfl
  have hBridge101 : ((((2 : Rat) * (q11EdgeS003G024082P00LogY * q11EdgeS003G024082P00LogH0)) + ((2 : Rat) * ((q11EdgeS003G024082P00LogY * q11EdgeS003G024082P00LogP6) / ((1 : Rat) - (q11EdgeS003G024082P00LogY ^ 2))))) + ((q11EdgeS003G024082P00LogUp - q11EdgeS003G024082P00LogDown) / q11EdgeS003G024082P00LogDown)) = N3.frac (4468926781242312585128910965227936159175514632076634309653000384498922582913907698292840615233904513438630481729624066282867704334144972547700346941409703) (36497672787780329618922147860668598159769963291021459627279006502542508226312326459850636936912716859575049135237440132602869989102380622958101646989590528) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge96 hBridge76).trans (N3.add hInt97 hInt98 hInt99 hInt100)
  have hInt102 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (2 : Int) * (693147180559945309418 : Int) * (250000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge106 : ((q11EdgeS003G024082P00LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (250000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge58).trans (N3.mul hInt102 hInt103 hInt104 hInt105)
  have hInt107 : (36497672787780329618922147860668598159769963291021459627279006502542508226312326459850636936912716859575049135237440132602869989102380622958101646989590528 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (17403446573152699288807939462980555610547048230658273519172194720526937592655337552953070133644445829188847129458160463620600695182028113822031806464000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : ((4468926781242312585128910965227936159175514632076634309653000384498922582913907698292840615233904513438630481729624066282867704334144972547700346941409703 : Int) * 250000000000000000000 + (346573590279972654709 : Int) * 36497672787780329618922147860668598159769963291021459627279006502542508226312326459850636936912716859575049135237440132602869989102380622958101646989590528) * (17403446573152699288807939462980555610547048230658273519172194720526937592655337552953070133644445829188847129458160463620600695182028113822031806464000000000000000000000 : Int) = (26257250194998293790418045262966949386673661965219553670551593222583009670385306841384447603521664912964046034726961551186581599205573398710880655515267216216461864877779 : Int) * 36497672787780329618922147860668598159769963291021459627279006502542508226312326459850636936912716859575049135237440132602869989102380622958101646989590528 * 250000000000000000000 := rfl
  have hBridge111 : (((((2 : Rat) * (q11EdgeS003G024082P00LogY * q11EdgeS003G024082P00LogH0)) + ((2 : Rat) * ((q11EdgeS003G024082P00LogY * q11EdgeS003G024082P00LogP6) / ((1 : Rat) - (q11EdgeS003G024082P00LogY ^ 2))))) + ((q11EdgeS003G024082P00LogUp - q11EdgeS003G024082P00LogDown) / q11EdgeS003G024082P00LogDown)) + ((q11EdgeS003G024082P00LogK : Rat) * L2.hi)) = N3.frac (26257250194998293790418045262966949386673661965219553670551593222583009670385306841384447603521664912964046034726961551186581599205573398710880655515267216216461864877779) (17403446573152699288807939462980555610547048230658273519172194720526937592655337552953070133644445829188847129458160463620600695182028113822031806464000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge101 hBridge106).trans (N3.add hInt107 hInt108 hInt109 hInt110)
  have hInt112 : 0 < (17403446573152699288807939462980555610547048230658273519172194720526937592655337552953070133644445829188847129458160463620600695182028113822031806464000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt113 : (1658875544074 : Int) * 17403446573152699288807939462980555610547048230658273519172194720526937592655337552953070133644445829188847129458160463620600695182028113822031806464000000000000000000000 ≤ (26257250194984277910110315410847504953065517479571939769579823508143507303687362289100378585525673981236749126555618624395276675673987049629271233349088303459581961421101 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 7381921470368869566993808524241718731961792458260925898864532293869607973446757891076264385239661796995409999692539181402005054536698560166146488071214626601594704101376 rfl
  have hInt114 : (26257250194984277910110315410847504953065517479571939769579823508143507303687362289100378585525673981236749126555618624395276675673987049629271233349088303459581961421101 : Int) * 1099511627776 < ((1658875544074 : Int)+1) * 17403446573152699288807939462980555610547048230658273519172194720526937592655337552953070133644445829188847129458160463620600695182028113822031806464000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 10021525102783829721814130938738836878585255772397347620307662426657329619208579661876805748404784032193437129765621282218595640645329553655885318392785373398405295898623 rfl
  have hBridge115 : (rdn ((((2 : Rat) * (q11EdgeS003G024082P00LogY * q11EdgeS003G024082P00LogH0)) - ((2 : Rat) * ((q11EdgeS003G024082P00LogY * q11EdgeS003G024082P00LogP6) / ((1 : Rat) - (q11EdgeS003G024082P00LogY ^ 2))))) + ((q11EdgeS003G024082P00LogK : Rat) * L2.lo))) = N3.frac (1658875544074) 1099511627776 := root129_rdn_cert (1658875544074 : Int) hInt112 hBridge91 hInt113 hInt114
  have hInt116 : 0 < (17403446573152699288807939462980555610547048230658273519172194720526937592655337552953070133644445829188847129458160463620600695182028113822031806464000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt117 : ((1658875544076 : Int)-1) * 17403446573152699288807939462980555610547048230658273519172194720526937592655337552953070133644445829188847129458160463620600695182028113822031806464000000000000000000000 < (26257250194998293790418045262966949386673661965219553670551593222583009670385306841384447603521664912964046034726961551186581599205573398710880655515267216216461864877779 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5389098269081803777303981838534467466820974015438439326488276256804139176039685067625021037210322803731819822446055833159117589576008878138267020970129019195351581589503 rfl
  have hInt118 : (26257250194998293790418045262966949386673661965219553670551593222583009670385306841384447603521664912964046034726961551186581599205573398710880655515267216216461864877779 : Int) * 1099511627776 ≤ (1658875544076 : Int) * 17403446573152699288807939462980555610547048230658273519172194720526937592655337552953070133644445829188847129458160463620600695182028113822031806464000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 12014348304070895511503957624446088143726074215219834192683918463722798416615652485328049096434123025457027307012104630461483105606019235683764785493870980804648418410496 rfl
  have hBridge119 : (rup (((((2 : Rat) * (q11EdgeS003G024082P00LogY * q11EdgeS003G024082P00LogH0)) + ((2 : Rat) * ((q11EdgeS003G024082P00LogY * q11EdgeS003G024082P00LogP6) / ((1 : Rat) - (q11EdgeS003G024082P00LogY ^ 2))))) + ((q11EdgeS003G024082P00LogUp - q11EdgeS003G024082P00LogDown) / q11EdgeS003G024082P00LogDown)) + ((q11EdgeS003G024082P00LogK : Rat) * L2.hi))) = N3.frac (1658875544076) 1099511627776 := root129_rup_cert (1658875544076 : Int) hInt116 hBridge111 hInt117 hInt118
  have hBridge120 : q11EdgeS003G024082P00LogPositive.lo = N3.frac (829437772037) (549755813888) := rfl
  have hBridge121 : q11EdgeS003G024082P00LogPositive.hi = N3.frac (414718886019) (274877906944) := rfl
  have hInt122 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt123 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (1658875544074 : Int) * 549755813888 = (829437772037 : Int) * 1099511627776 := rfl
  have hBridge125 : (rdn ((((2 : Rat) * (q11EdgeS003G024082P00LogY * q11EdgeS003G024082P00LogH0)) - ((2 : Rat) * ((q11EdgeS003G024082P00LogY * q11EdgeS003G024082P00LogP6) / ((1 : Rat) - (q11EdgeS003G024082P00LogY ^ 2))))) + ((q11EdgeS003G024082P00LogK : Rat) * L2.lo))) = q11EdgeS003G024082P00LogPositive.lo := by simpa only [hBridge115, hBridge120] using N3.eq hInt122 hInt123 hInt124
  have hInt126 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt127 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (1658875544076 : Int) * 274877906944 = (414718886019 : Int) * 1099511627776 := rfl
  have hBridge129 : (rup (((((2 : Rat) * (q11EdgeS003G024082P00LogY * q11EdgeS003G024082P00LogH0)) + ((2 : Rat) * ((q11EdgeS003G024082P00LogY * q11EdgeS003G024082P00LogP6) / ((1 : Rat) - (q11EdgeS003G024082P00LogY ^ 2))))) + ((q11EdgeS003G024082P00LogUp - q11EdgeS003G024082P00LogDown) / q11EdgeS003G024082P00LogDown)) + ((q11EdgeS003G024082P00LogK : Rat) * L2.hi))) = q11EdgeS003G024082P00LogPositive.hi := by simpa only [hBridge119, hBridge121] using N3.eq hInt126 hInt127 hInt128
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge65, abs_of_nonneg hBridge16]
  exact ⟨hBridge125, hBridge129⟩
def q11EdgeS003G024082P00LogValue : QI := ⟨((829437772037 : Rat) / 549755813888), ((414718886019 : Rat) / 274877906944)⟩
theorem q11EdgeS003G024082P00LogValue_exact : logI q11EdgeS003G024082P00LogArgument = q11EdgeS003G024082P00LogValue := by
  refine q11LogI082_exact q11EdgeS003G024082P00LogArgument q11EdgeS003G024082P00LogK q11EdgeS003G024082P00LogPositive q11EdgeS003G024082P00LogValue q11EdgeS003G024082P00LogK_exact q11EdgeS003G024082P00LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G024082P00LogArgument = N3.frac (118271627267076183450097425111987153602127601) (26160362586895886513864876107593090025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (26160362586895886513864876107593090025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 26160362586895886513864876107593090024999999 rfl
  have hInt7 : (0 : Int) * 26160362586895886513864876107593090025000000 < (118271627267076183450097425111987153602127601 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 118271627267076183450097425111987153602127600 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS003G024082P00LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS003G024082P00LogPositive.lo = N3.frac (829437772037) (549755813888) := rfl
  have hBridge10 : q11EdgeS003G024082P00LogPositive.hi = N3.frac (414718886019) (274877906944) := rfl
  have hBridge11 : q11EdgeS003G024082P00LogValue.lo = N3.frac (829437772037) (549755813888) := rfl
  have hBridge12 : q11EdgeS003G024082P00LogValue.hi = N3.frac (414718886019) (274877906944) := rfl
  have hInt13 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (829437772037 : Int) * 549755813888 = (829437772037 : Int) * 549755813888 := rfl
  have hBridge16 : q11EdgeS003G024082P00LogPositive.lo = q11EdgeS003G024082P00LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (414718886019 : Int) * 274877906944 = (414718886019 : Int) * 274877906944 := rfl
  have hBridge20 : q11EdgeS003G024082P00LogPositive.hi = q11EdgeS003G024082P00LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS003G024082P00AtanMagnitude : Rat := ((10736088981335107312551 : Rat) / 1734364624850000000000)
def q11EdgeS003G024082P00AtanReduced : Rat := ((1734364624850000000000 : Rat) / 10736088981335107312551)
def q11EdgeS003G024082P00AtanRatio : Rat := ((-3798630481935107312551 : Rat) / 44678720550190429250204)
def q11EdgeS003G024082P00AtanDown : Rat := ((-93481602273 : Rat) / 1099511627776)
def q11EdgeS003G024082P00AtanUp : Rat := ((-2921300071 : Rat) / 34359738368)
def q11EdgeS003G024082P00AtanIndex : Nat := 1
theorem q11EdgeS003G024082P00AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS003G024082P00AtanArgument = q11EdgeS003G024082P00AtanMagnitude := by
  have hBridge1 : q11EdgeS003G024082P00AtanArgument = N3.frac (10736088981335107312551) (1734364624850000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (1734364624850000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1734364624849999999999 rfl
  have hInt5 : (0 : Int) * 1734364624850000000000 ≤ (10736088981335107312551 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 10736088981335107312551 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS003G024082P00AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS003G024082P00AtanMagnitude = N3.frac (10736088981335107312551) (1734364624850000000000) := rfl
  have hInt8 : (1734364624850000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (1734364624850000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (10736088981335107312551 : Int) * 1734364624850000000000 = (10736088981335107312551 : Int) * 1734364624850000000000 := rfl
  have hBridge11 : q11EdgeS003G024082P00AtanArgument = q11EdgeS003G024082P00AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS003G024082P00AtanReduced_exact : q11AtanPArg082 q11EdgeS003G024082P00AtanMagnitude = q11EdgeS003G024082P00AtanReduced := by
  have hBridge1 : q11EdgeS003G024082P00AtanMagnitude = N3.frac (10736088981335107312551) (1734364624850000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (1734364624850000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1734364624849999999999 rfl
  have hInt5 : (1 : Int) * 1734364624850000000000 < (10736088981335107312551 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 9001724356485107312550 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS003G024082P00AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1734364624850000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (10736088981335107312551 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (10736088981335107312551 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 1734364624850000000000 * (10736088981335107312551 : Int) = (1734364624850000000000 : Int) * 1 * (10736088981335107312551 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS003G024082P00AtanMagnitude) = N3.frac (1734364624850000000000) (10736088981335107312551) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS003G024082P00AtanReduced = N3.frac (1734364624850000000000) (10736088981335107312551) := rfl
  have hInt14 : (10736088981335107312551 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (10736088981335107312551 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1734364624850000000000 : Int) * 10736088981335107312551 = (1734364624850000000000 : Int) * 10736088981335107312551 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS003G024082P00AtanMagnitude) = q11EdgeS003G024082P00AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS003G024082P00AtanIndex_exact : atIdx q11EdgeS003G024082P00AtanReduced = q11EdgeS003G024082P00AtanIndex := by
  have hBridge1 : q11EdgeS003G024082P00AtanReduced = N3.frac (1734364624850000000000) (10736088981335107312551) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt11 : 0 < (10736088981335107312551 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 10736088981335107312550 rfl
  have hInt12 : (1 : Int) * 10736088981335107312551 ≤ (1734364624850000000000 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3138828017464892687449 rfl
  have hBridge13 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS003G024082P00AtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt10 hInt11 hInt12
  have hBridge14 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge15 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3 : Int) * 1 * (8 : Int) = (3 : Int) * 1 * (8 : Int) := rfl
  have hBridge21 : ((3 : Rat) / (8 : Rat)) = N3.frac (3) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge14 hBridge15).trans (N3.div hInt16 hInt19 hInt17 hInt18 hInt20)
  have hInt22 : 0 < (10736088981335107312551 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 10736088981335107312550 rfl
  have hInt23 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt24 : (1734364624850000000000 : Int) * 8 < (3 : Int) * 10736088981335107312551 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 18333349945205321937652 rfl
  have hBridge25 : q11EdgeS003G024082P00AtanReduced < ((3 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge21] using N3.lt hInt22 hInt23 hInt24
  simp only [atIdx, if_neg (not_lt_of_ge hBridge13), if_pos hBridge25, q11EdgeS003G024082P00AtanIndex]
theorem q11EdgeS003G024082P00AtanRatio_exact : (q11EdgeS003G024082P00AtanReduced - (q11EdgeS003G024082P00AtanIndex : Rat) / 4) / (1 + q11EdgeS003G024082P00AtanReduced * ((q11EdgeS003G024082P00AtanIndex : Rat) / 4)) = q11EdgeS003G024082P00AtanRatio := by
  have hBridge1 : q11EdgeS003G024082P00AtanReduced = N3.frac (1734364624850000000000) (10736088981335107312551) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (q11EdgeS003G024082P00AtanIndex : Rat) = (1 : Rat) := by simp only [q11EdgeS003G024082P00AtanIndex, Nat.cast_one]
  have hBridge4 : (q11EdgeS003G024082P00AtanIndex : Rat) = N3.frac (1) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) * 1 * (4 : Int) = (1 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS003G024082P00AtanIndex : Rat) / (4 : Rat)) = N3.frac (1) (4) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (10736088981335107312551 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (42944355925340429250204 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((1734364624850000000000 : Int) * 4 - (1 : Int) * 10736088981335107312551) * (42944355925340429250204 : Int) = (-3798630481935107312551 : Int) * 10736088981335107312551 * 4 := rfl
  have hBridge16 : (q11EdgeS003G024082P00AtanReduced - ((q11EdgeS003G024082P00AtanIndex : Rat) / (4 : Rat))) = N3.frac (-3798630481935107312551) (42944355925340429250204) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (10736088981335107312551 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (10736088981335107312551 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1734364624850000000000 : Int) * (1 : Int) * (10736088981335107312551 : Int) = (433591156212500000000 : Int) * 10736088981335107312551 * 4 := rfl
  have hBridge22 : (q11EdgeS003G024082P00AtanReduced * ((q11EdgeS003G024082P00AtanIndex : Rat) / (4 : Rat))) = N3.frac (433591156212500000000) (10736088981335107312551) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (10736088981335107312551 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (10736088981335107312551 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 10736088981335107312551 + (433591156212500000000 : Int) * 1) * (10736088981335107312551 : Int) = (11169680137547607312551 : Int) * 1 * 10736088981335107312551 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS003G024082P00AtanReduced * ((q11EdgeS003G024082P00AtanIndex : Rat) / (4 : Rat)))) = N3.frac (11169680137547607312551) (10736088981335107312551) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (42944355925340429250204 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (10736088981335107312551 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (44678720550190429250204 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11169680137547607312551 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (-3798630481935107312551 : Int) * 10736088981335107312551 * (44678720550190429250204 : Int) = (-3798630481935107312551 : Int) * 42944355925340429250204 * (11169680137547607312551 : Int) := rfl
  have hBridge33 : ((q11EdgeS003G024082P00AtanReduced - ((q11EdgeS003G024082P00AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS003G024082P00AtanReduced * ((q11EdgeS003G024082P00AtanIndex : Rat) / (4 : Rat))))) = N3.frac (-3798630481935107312551) (44678720550190429250204) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS003G024082P00AtanRatio = N3.frac (-3798630481935107312551) (44678720550190429250204) := rfl
  have hInt35 : (44678720550190429250204 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (44678720550190429250204 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (-3798630481935107312551 : Int) * 44678720550190429250204 = (-3798630481935107312551 : Int) * 44678720550190429250204 := rfl
  have hBridge38 : ((q11EdgeS003G024082P00AtanReduced - ((q11EdgeS003G024082P00AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS003G024082P00AtanReduced * ((q11EdgeS003G024082P00AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS003G024082P00AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS003G024082P00AtanDown_exact : rdn q11EdgeS003G024082P00AtanRatio = q11EdgeS003G024082P00AtanDown := by
  have hBridge1 : q11EdgeS003G024082P00AtanRatio = N3.frac (-3798630481935107312551) (44678720550190429250204) := rfl
  have hInt2 : 0 < (44678720550190429250204 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (-93481602273 : Int) * 44678720550190429250204 ≤ (-3798630481935107312551 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 27412237954525127097116 rfl
  have hInt4 : (-3798630481935107312551 : Int) * 1099511627776 < ((-93481602273 : Int)+1) * 44678720550190429250204 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 17266482595665302153087 rfl
  have hBridge5 : (rdn q11EdgeS003G024082P00AtanRatio) = N3.frac (-93481602273) 1099511627776 := root129_rdn_cert (-93481602273 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS003G024082P00AtanDown = N3.frac (-93481602273) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (-93481602273 : Int) * 1099511627776 = (-93481602273 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS003G024082P00AtanRatio) = q11EdgeS003G024082P00AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS003G024082P00AtanUp_exact : rup q11EdgeS003G024082P00AtanRatio = q11EdgeS003G024082P00AtanUp := by
  have hBridge1 : q11EdgeS003G024082P00AtanRatio = N3.frac (-3798630481935107312551) (44678720550190429250204) := rfl
  have hInt2 : 0 < (44678720550190429250204 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((-93481602272 : Int)-1) * 44678720550190429250204 < (-3798630481935107312551 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 27412237954525127097115 rfl
  have hInt4 : (-3798630481935107312551 : Int) * 1099511627776 ≤ (-93481602272 : Int) * 44678720550190429250204 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 17266482595665302153088 rfl
  have hBridge5 : (rup q11EdgeS003G024082P00AtanRatio) = N3.frac (-93481602272) 1099511627776 := root129_rup_cert (-93481602272 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS003G024082P00AtanUp = N3.frac (-2921300071) (34359738368) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (-93481602272 : Int) * 34359738368 = (-2921300071 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS003G024082P00AtanRatio) = q11EdgeS003G024082P00AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS003G024082P00AtanH0 : Rat := ((991781071162402561783821165431623143963148382064671427988604048561115388422393645727664306314005412205155374715322252233117 : Rat) / (385 * 2 ^ 400))
def q11EdgeS003G024082P00AtanH1 : Rat := ((818806649078739193614758745986260060324396321781460689001390455828838169085475678635190948446154601 : Rat) / (1155 * 2 ^ 320))
def q11EdgeS003G024082P00AtanH2 : Rat := ((135348701772924918872038008295525616734195312118938595005479173171796016157 : Rat) / (385 * 2 ^ 240))
def q11EdgeS003G024082P00AtanH3 : Rat := ((15986666787035175660960742941644249737461951205511 : Rat) / (77 * 2 ^ 160))
def q11EdgeS003G024082P00AtanH4 : Rat := ((13219534726089174692869175 : Rat) / (99 * 2 ^ 80))
def q11EdgeS003G024082P00AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS003G024082P00AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS003G024082P00AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS003G024082P00AtanP1 : Rat := ((8738809963527358766529 : Rat) / (1 * 2 ^ 80))
def q11EdgeS003G024082P00AtanP2 : Rat := ((76366799578645037455316139525488988330707841 : Rat) / (1 * 2 ^ 160))
def q11EdgeS003G024082P00AtanP3 : Rat := ((667354949040560156584586451281603787965088356014674044763228653889 : Rat) / (1 * 2 ^ 240))
def q11EdgeS003G024082P00AtanP4 : Rat := ((5831888077884939870225277588862163909289285546566487566916809459122599490877492098881281 : Rat) / (1 * 2 ^ 320))
def q11EdgeS003G024082P00AtanP5 : Rat := ((50963761641197329808869165421136631526855214731287740262561214167930476653257969280254757178117578648967443649 : Rat) / (1 * 2 ^ 400))
def q11EdgeS003G024082P00AtanP6 : Rat := ((445362628008928643459522537064417532771974525379462012405289507156731616970786053591927365915154184543369271248973892349214954824321 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS003G024082P00AtanH6_exact : hsum (-q11EdgeS003G024082P00AtanDown ^ 2) 6 0 = q11EdgeS003G024082P00AtanH6 := by
  have hBridge1 : q11EdgeS003G024082P00AtanDown = N3.frac (-93481602273) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-93481602273 : Int) * (-93481602273 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (8738809963527358766529 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G024082P00AtanDown * q11EdgeS003G024082P00AtanDown) = N3.frac (8738809963527358766529) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G024082P00AtanDown ^ 2) = (q11EdgeS003G024082P00AtanDown * q11EdgeS003G024082P00AtanDown) := pow_two q11EdgeS003G024082P00AtanDown
  have hBridge8 : (q11EdgeS003G024082P00AtanDown ^ 2) = N3.frac (8738809963527358766529) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G024082P00AtanDown ^ 2)) = N3.frac (-8738809963527358766529) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (8738809963527358766529) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G024082P00AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS003G024082P00AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS003G024082P00AtanH5_exact : hsum (-q11EdgeS003G024082P00AtanDown ^ 2) 5 1 = q11EdgeS003G024082P00AtanH5 := by
  have hBridge1 : q11EdgeS003G024082P00AtanDown = N3.frac (-93481602273) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-93481602273 : Int) * (-93481602273 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (8738809963527358766529 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G024082P00AtanDown * q11EdgeS003G024082P00AtanDown) = N3.frac (8738809963527358766529) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G024082P00AtanDown ^ 2) = (q11EdgeS003G024082P00AtanDown * q11EdgeS003G024082P00AtanDown) := pow_two q11EdgeS003G024082P00AtanDown
  have hBridge8 : (q11EdgeS003G024082P00AtanDown ^ 2) = N3.frac (8738809963527358766529) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G024082P00AtanDown ^ 2)) = N3.frac (-8738809963527358766529) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (8738809963527358766529) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G024082P00AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G024082P00AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-8738809963527358766529 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS003G024082P00AtanDown ^ 2)) * q11EdgeS003G024082P00AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS003G024082P00AtanDown ^ 2)) * q11EdgeS003G024082P00AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS003G024082P00AtanDown ^ 2)) * q11EdgeS003G024082P00AtanH6)) = q11EdgeS003G024082P00AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G024082P00AtanDown ^ 2) 5 0 q11EdgeS003G024082P00AtanH6 q11EdgeS003G024082P00AtanH5 q11EdgeS003G024082P00AtanH6_exact hBridge33
private theorem root158SharedFracBridge_3180e221e177729c : q11EdgeS003G024082P00AtanH4 = N3.frac (13219534726089174692869175) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS003G024082P00AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G024082P00AtanH4_exact : hsum (-q11EdgeS003G024082P00AtanDown ^ 2) 4 2 = q11EdgeS003G024082P00AtanH4 := by
  have hBridge1 : q11EdgeS003G024082P00AtanDown = N3.frac (-93481602273) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-93481602273 : Int) * (-93481602273 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (8738809963527358766529 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G024082P00AtanDown * q11EdgeS003G024082P00AtanDown) = N3.frac (8738809963527358766529) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G024082P00AtanDown ^ 2) = (q11EdgeS003G024082P00AtanDown * q11EdgeS003G024082P00AtanDown) := pow_two q11EdgeS003G024082P00AtanDown
  have hBridge8 : (q11EdgeS003G024082P00AtanDown ^ 2) = N3.frac (8738809963527358766529) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G024082P00AtanDown ^ 2)) = N3.frac (-8738809963527358766529) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (8738809963527358766529) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G024082P00AtanH4 = N3.frac (13219534726089174692869175) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_3180e221e177729c
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G024082P00AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-8738809963527358766529 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-8738809963527358766529 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS003G024082P00AtanDown ^ 2)) * q11EdgeS003G024082P00AtanH5) = N3.frac (-8738809963527358766529) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-8738809963527358766529 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13219534726089174692869175 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS003G024082P00AtanDown ^ 2)) * q11EdgeS003G024082P00AtanH5)) = N3.frac (13219534726089174692869175) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (13219534726089174692869175 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13219534726089174692869175 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS003G024082P00AtanDown ^ 2)) * q11EdgeS003G024082P00AtanH5)) = q11EdgeS003G024082P00AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G024082P00AtanDown ^ 2) 4 1 q11EdgeS003G024082P00AtanH5 q11EdgeS003G024082P00AtanH4 q11EdgeS003G024082P00AtanH5_exact hBridge33
private theorem root158SharedFracBridge_d87a441024a43e18 : q11EdgeS003G024082P00AtanH3 = N3.frac (15986666787035175660960742941644249737461951205511) (((77 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS003G024082P00AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G024082P00AtanH3_exact : hsum (-q11EdgeS003G024082P00AtanDown ^ 2) 3 3 = q11EdgeS003G024082P00AtanH3 := by
  have hBridge1 : q11EdgeS003G024082P00AtanDown = N3.frac (-93481602273) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-93481602273 : Int) * (-93481602273 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (8738809963527358766529 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G024082P00AtanDown * q11EdgeS003G024082P00AtanDown) = N3.frac (8738809963527358766529) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G024082P00AtanDown ^ 2) = (q11EdgeS003G024082P00AtanDown * q11EdgeS003G024082P00AtanDown) := pow_two q11EdgeS003G024082P00AtanDown
  have hBridge8 : (q11EdgeS003G024082P00AtanDown ^ 2) = N3.frac (8738809963527358766529) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G024082P00AtanDown ^ 2)) = N3.frac (-8738809963527358766529) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (8738809963527358766529) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G024082P00AtanH3 = N3.frac (15986666787035175660960742941644249737461951205511) (((77 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_d87a441024a43e18
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G024082P00AtanH4 = N3.frac (13219534726089174692869175) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_3180e221e177729c
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((11 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-8738809963527358766529 : Int) * (13219534726089174692869175 : Int) * (((11 * 2 ^ 160 : Nat) : Int) : Int) = (-12835889086393777039970031176409068393329538175 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G024082P00AtanDown ^ 2)) * q11EdgeS003G024082P00AtanH4) = N3.frac (-12835889086393777039970031176409068393329538175) (((11 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 160 : Nat) : Int) + (-12835889086393777039970031176409068393329538175 : Int) * 7) * (((77 * 2 ^ 160 : Nat) : Int) : Int) = (15986666787035175660960742941644249737461951205511 : Int) * 7 * ((11 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS003G024082P00AtanDown ^ 2)) * q11EdgeS003G024082P00AtanH4)) = N3.frac (15986666787035175660960742941644249737461951205511) (((77 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt31 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt32 : (15986666787035175660960742941644249737461951205511 : Int) * ((77 * 2 ^ 160 : Nat) : Int) = (15986666787035175660960742941644249737461951205511 : Int) * ((77 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS003G024082P00AtanDown ^ 2)) * q11EdgeS003G024082P00AtanH4)) = q11EdgeS003G024082P00AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G024082P00AtanDown ^ 2) 3 2 q11EdgeS003G024082P00AtanH4 q11EdgeS003G024082P00AtanH3 q11EdgeS003G024082P00AtanH4_exact hBridge33
private theorem root158SharedFracBridge_76e9b6afc5b0908a : q11EdgeS003G024082P00AtanH2 = N3.frac (135348701772924918872038008295525616734195312118938595005479173171796016157) (((385 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS003G024082P00AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G024082P00AtanH2_exact : hsum (-q11EdgeS003G024082P00AtanDown ^ 2) 2 4 = q11EdgeS003G024082P00AtanH2 := by
  have hBridge1 : q11EdgeS003G024082P00AtanDown = N3.frac (-93481602273) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-93481602273 : Int) * (-93481602273 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (8738809963527358766529 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G024082P00AtanDown * q11EdgeS003G024082P00AtanDown) = N3.frac (8738809963527358766529) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G024082P00AtanDown ^ 2) = (q11EdgeS003G024082P00AtanDown * q11EdgeS003G024082P00AtanDown) := pow_two q11EdgeS003G024082P00AtanDown
  have hBridge8 : (q11EdgeS003G024082P00AtanDown ^ 2) = N3.frac (8738809963527358766529) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G024082P00AtanDown ^ 2)) = N3.frac (-8738809963527358766529) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (8738809963527358766529) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G024082P00AtanH2 = N3.frac (135348701772924918872038008295525616734195312118938595005479173171796016157) (((385 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_76e9b6afc5b0908a
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G024082P00AtanH3 = N3.frac (15986666787035175660960742941644249737461951205511) (((77 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_d87a441024a43e18
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt22 : (((77 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt23 : (-8738809963527358766529 : Int) * (15986666787035175660960742941644249737461951205511 : Int) * (((77 * 2 ^ 240 : Nat) : Int) : Int) = (-139704443002134901175179852335821796904189588096812953976900865547141319 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((77 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G024082P00AtanDown ^ 2)) * q11EdgeS003G024082P00AtanH3) = N3.frac (-139704443002134901175179852335821796904189588096812953976900865547141319) (((77 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((77 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt27 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((77 * 2 ^ 240 : Nat) : Int) + (-139704443002134901175179852335821796904189588096812953976900865547141319 : Int) * 5) * (((385 * 2 ^ 240 : Nat) : Int) : Int) = (135348701772924918872038008295525616734195312118938595005479173171796016157 : Int) * 5 * ((77 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS003G024082P00AtanDown ^ 2)) * q11EdgeS003G024082P00AtanH3)) = N3.frac (135348701772924918872038008295525616734195312118938595005479173171796016157) (((385 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (135348701772924918872038008295525616734195312118938595005479173171796016157 : Int) * ((385 * 2 ^ 240 : Nat) : Int) = (135348701772924918872038008295525616734195312118938595005479173171796016157 : Int) * ((385 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS003G024082P00AtanDown ^ 2)) * q11EdgeS003G024082P00AtanH3)) = q11EdgeS003G024082P00AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G024082P00AtanDown ^ 2) 2 3 q11EdgeS003G024082P00AtanH3 q11EdgeS003G024082P00AtanH2 q11EdgeS003G024082P00AtanH3_exact hBridge33
private theorem root158SharedFracBridge_f7982fc40e869a25 : q11EdgeS003G024082P00AtanH1 = N3.frac (818806649078739193614758745986260060324396321781460689001390455828838169085475678635190948446154601) (((1155 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS003G024082P00AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G024082P00AtanH1_exact : hsum (-q11EdgeS003G024082P00AtanDown ^ 2) 1 5 = q11EdgeS003G024082P00AtanH1 := by
  have hBridge1 : q11EdgeS003G024082P00AtanDown = N3.frac (-93481602273) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-93481602273 : Int) * (-93481602273 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (8738809963527358766529 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G024082P00AtanDown * q11EdgeS003G024082P00AtanDown) = N3.frac (8738809963527358766529) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G024082P00AtanDown ^ 2) = (q11EdgeS003G024082P00AtanDown * q11EdgeS003G024082P00AtanDown) := pow_two q11EdgeS003G024082P00AtanDown
  have hBridge8 : (q11EdgeS003G024082P00AtanDown ^ 2) = N3.frac (8738809963527358766529) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G024082P00AtanDown ^ 2)) = N3.frac (-8738809963527358766529) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (8738809963527358766529) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G024082P00AtanH1 = N3.frac (818806649078739193614758745986260060324396321781460689001390455828838169085475678635190948446154601) (((1155 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_f7982fc40e869a25
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G024082P00AtanH2 = N3.frac (135348701772924918872038008295525616734195312118938595005479173171796016157) (((385 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_76e9b6afc5b0908a
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt22 : (((385 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt23 : (-8738809963527358766529 : Int) * (135348701772924918872038008295525616734195312118938595005479173171796016157 : Int) * (((385 * 2 ^ 320 : Nat) : Int) : Int) = (-1182786583603729369108203629672501265881639775283542476073521060905475113356977707883151674809053 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((385 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G024082P00AtanDown ^ 2)) * q11EdgeS003G024082P00AtanH2) = N3.frac (-1182786583603729369108203629672501265881639775283542476073521060905475113356977707883151674809053) (((385 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((385 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt27 : (((1155 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt28 : ((1 : Int) * ((385 * 2 ^ 320 : Nat) : Int) + (-1182786583603729369108203629672501265881639775283542476073521060905475113356977707883151674809053 : Int) * 3) * (((1155 * 2 ^ 320 : Nat) : Int) : Int) = (818806649078739193614758745986260060324396321781460689001390455828838169085475678635190948446154601 : Int) * 3 * ((385 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS003G024082P00AtanDown ^ 2)) * q11EdgeS003G024082P00AtanH2)) = N3.frac (818806649078739193614758745986260060324396321781460689001390455828838169085475678635190948446154601) (((1155 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((1155 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt31 : (((1155 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt32 : (818806649078739193614758745986260060324396321781460689001390455828838169085475678635190948446154601 : Int) * ((1155 * 2 ^ 320 : Nat) : Int) = (818806649078739193614758745986260060324396321781460689001390455828838169085475678635190948446154601 : Int) * ((1155 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS003G024082P00AtanDown ^ 2)) * q11EdgeS003G024082P00AtanH2)) = q11EdgeS003G024082P00AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G024082P00AtanDown ^ 2) 1 4 q11EdgeS003G024082P00AtanH2 q11EdgeS003G024082P00AtanH1 q11EdgeS003G024082P00AtanH2_exact hBridge33
private theorem root158SharedFracBridge_91afdf834fc61f67 : q11EdgeS003G024082P00AtanH0 = N3.frac (991781071162402561783821165431623143963148382064671427988604048561115388422393645727664306314005412205155374715322252233117) (((385 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS003G024082P00AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G024082P00AtanH0_exact : hsum (-q11EdgeS003G024082P00AtanDown ^ 2) 0 6 = q11EdgeS003G024082P00AtanH0 := by
  have hBridge1 : q11EdgeS003G024082P00AtanDown = N3.frac (-93481602273) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-93481602273 : Int) * (-93481602273 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (8738809963527358766529 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G024082P00AtanDown * q11EdgeS003G024082P00AtanDown) = N3.frac (8738809963527358766529) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G024082P00AtanDown ^ 2) = (q11EdgeS003G024082P00AtanDown * q11EdgeS003G024082P00AtanDown) := pow_two q11EdgeS003G024082P00AtanDown
  have hBridge8 : (q11EdgeS003G024082P00AtanDown ^ 2) = N3.frac (8738809963527358766529) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G024082P00AtanDown ^ 2)) = N3.frac (-8738809963527358766529) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (8738809963527358766529) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G024082P00AtanH0 = N3.frac (991781071162402561783821165431623143963148382064671427988604048561115388422393645727664306314005412205155374715322252233117) (((385 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_91afdf834fc61f67
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G024082P00AtanH1 = N3.frac (818806649078739193614758745986260060324396321781460689001390455828838169085475678635190948446154601) (((1155 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_f7982fc40e869a25
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((1155 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt22 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt23 : (-8738809963527358766529 : Int) * (818806649078739193614758745986260060324396321781460689001390455828838169085475678635190948446154601 : Int) * (((385 * 2 ^ 400 : Nat) : Int) : Int) = (-2385131901057245233707715789536427653788348174579624451199803707033946054090214204749154698847652897667346494185532716643 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1155 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G024082P00AtanDown ^ 2)) * q11EdgeS003G024082P00AtanH1) = N3.frac (-2385131901057245233707715789536427653788348174579624451199803707033946054090214204749154698847652897667346494185532716643) (((385 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt27 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((385 * 2 ^ 400 : Nat) : Int) + (-2385131901057245233707715789536427653788348174579624451199803707033946054090214204749154698847652897667346494185532716643 : Int) * 1) * (((385 * 2 ^ 400 : Nat) : Int) : Int) = (991781071162402561783821165431623143963148382064671427988604048561115388422393645727664306314005412205155374715322252233117 : Int) * 1 * ((385 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS003G024082P00AtanDown ^ 2)) * q11EdgeS003G024082P00AtanH1)) = N3.frac (991781071162402561783821165431623143963148382064671427988604048561115388422393645727664306314005412205155374715322252233117) (((385 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (991781071162402561783821165431623143963148382064671427988604048561115388422393645727664306314005412205155374715322252233117 : Int) * ((385 * 2 ^ 400 : Nat) : Int) = (991781071162402561783821165431623143963148382064671427988604048561115388422393645727664306314005412205155374715322252233117 : Int) * ((385 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS003G024082P00AtanDown ^ 2)) * q11EdgeS003G024082P00AtanH1)) = q11EdgeS003G024082P00AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G024082P00AtanDown ^ 2) 0 5 q11EdgeS003G024082P00AtanH1 q11EdgeS003G024082P00AtanH0 q11EdgeS003G024082P00AtanH1_exact hBridge33
theorem q11EdgeS003G024082P00AtanP0_exact : (q11EdgeS003G024082P00AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS003G024082P00AtanP0 := by
  have hBridge1 : q11EdgeS003G024082P00AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS003G024082P00AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_4c685085c981cde4 : q11EdgeS003G024082P00AtanP1 = N3.frac (8738809963527358766529) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS003G024082P00AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G024082P00AtanP1_exact : (q11EdgeS003G024082P00AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS003G024082P00AtanP1 := by
  have hBridge1 : q11EdgeS003G024082P00AtanP1 = N3.frac (8738809963527358766529) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_4c685085c981cde4
  have hBridge2 : q11EdgeS003G024082P00AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS003G024082P00AtanDown = N3.frac (-93481602273) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-93481602273 : Int) * (-93481602273 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (8738809963527358766529 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G024082P00AtanDown * q11EdgeS003G024082P00AtanDown) = N3.frac (8738809963527358766529) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G024082P00AtanDown ^ 2) = (q11EdgeS003G024082P00AtanDown * q11EdgeS003G024082P00AtanDown) := pow_two q11EdgeS003G024082P00AtanDown
  have hBridge10 : (q11EdgeS003G024082P00AtanDown ^ 2) = N3.frac (8738809963527358766529) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (8738809963527358766529 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (8738809963527358766529 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G024082P00AtanP0 * (q11EdgeS003G024082P00AtanDown ^ 2)) = N3.frac (8738809963527358766529) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (8738809963527358766529 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (8738809963527358766529 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G024082P00AtanP0 * (q11EdgeS003G024082P00AtanDown ^ 2)) = q11EdgeS003G024082P00AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G024082P00AtanDown ^ 2) 0 q11EdgeS003G024082P00AtanP0 q11EdgeS003G024082P00AtanP1 q11EdgeS003G024082P00AtanP0_exact hBridge19
private theorem root158SharedFracBridge_c2b309238d0e59b4 : q11EdgeS003G024082P00AtanP2 = N3.frac (76366799578645037455316139525488988330707841) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS003G024082P00AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G024082P00AtanP2_exact : (q11EdgeS003G024082P00AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS003G024082P00AtanP2 := by
  have hBridge1 : q11EdgeS003G024082P00AtanP2 = N3.frac (76366799578645037455316139525488988330707841) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_c2b309238d0e59b4
  have hBridge2 : q11EdgeS003G024082P00AtanP1 = N3.frac (8738809963527358766529) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_4c685085c981cde4
  have hBridge3 : q11EdgeS003G024082P00AtanDown = N3.frac (-93481602273) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-93481602273 : Int) * (-93481602273 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (8738809963527358766529 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G024082P00AtanDown * q11EdgeS003G024082P00AtanDown) = N3.frac (8738809963527358766529) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G024082P00AtanDown ^ 2) = (q11EdgeS003G024082P00AtanDown * q11EdgeS003G024082P00AtanDown) := pow_two q11EdgeS003G024082P00AtanDown
  have hBridge10 : (q11EdgeS003G024082P00AtanDown ^ 2) = N3.frac (8738809963527358766529) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (8738809963527358766529 : Int) * (8738809963527358766529 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (76366799578645037455316139525488988330707841 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G024082P00AtanP1 * (q11EdgeS003G024082P00AtanDown ^ 2)) = N3.frac (76366799578645037455316139525488988330707841) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (76366799578645037455316139525488988330707841 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (76366799578645037455316139525488988330707841 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G024082P00AtanP1 * (q11EdgeS003G024082P00AtanDown ^ 2)) = q11EdgeS003G024082P00AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G024082P00AtanDown ^ 2) 1 q11EdgeS003G024082P00AtanP1 q11EdgeS003G024082P00AtanP2 q11EdgeS003G024082P00AtanP1_exact hBridge19
private theorem root158SharedFracBridge_4f85410ef66f5163 : q11EdgeS003G024082P00AtanP3 = N3.frac (667354949040560156584586451281603787965088356014674044763228653889) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS003G024082P00AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G024082P00AtanP3_exact : (q11EdgeS003G024082P00AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS003G024082P00AtanP3 := by
  have hBridge1 : q11EdgeS003G024082P00AtanP3 = N3.frac (667354949040560156584586451281603787965088356014674044763228653889) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_4f85410ef66f5163
  have hBridge2 : q11EdgeS003G024082P00AtanP2 = N3.frac (76366799578645037455316139525488988330707841) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_c2b309238d0e59b4
  have hBridge3 : q11EdgeS003G024082P00AtanDown = N3.frac (-93481602273) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-93481602273 : Int) * (-93481602273 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (8738809963527358766529 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G024082P00AtanDown * q11EdgeS003G024082P00AtanDown) = N3.frac (8738809963527358766529) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G024082P00AtanDown ^ 2) = (q11EdgeS003G024082P00AtanDown * q11EdgeS003G024082P00AtanDown) := pow_two q11EdgeS003G024082P00AtanDown
  have hBridge10 : (q11EdgeS003G024082P00AtanDown ^ 2) = N3.frac (8738809963527358766529) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (76366799578645037455316139525488988330707841 : Int) * (8738809963527358766529 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (667354949040560156584586451281603787965088356014674044763228653889 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G024082P00AtanP2 * (q11EdgeS003G024082P00AtanDown ^ 2)) = N3.frac (667354949040560156584586451281603787965088356014674044763228653889) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (667354949040560156584586451281603787965088356014674044763228653889 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (667354949040560156584586451281603787965088356014674044763228653889 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G024082P00AtanP2 * (q11EdgeS003G024082P00AtanDown ^ 2)) = q11EdgeS003G024082P00AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G024082P00AtanDown ^ 2) 2 q11EdgeS003G024082P00AtanP2 q11EdgeS003G024082P00AtanP3 q11EdgeS003G024082P00AtanP2_exact hBridge19
private theorem root158SharedFracBridge_71b6412831580040 : q11EdgeS003G024082P00AtanP4 = N3.frac (5831888077884939870225277588862163909289285546566487566916809459122599490877492098881281) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS003G024082P00AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G024082P00AtanP4_exact : (q11EdgeS003G024082P00AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS003G024082P00AtanP4 := by
  have hBridge1 : q11EdgeS003G024082P00AtanP4 = N3.frac (5831888077884939870225277588862163909289285546566487566916809459122599490877492098881281) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_71b6412831580040
  have hBridge2 : q11EdgeS003G024082P00AtanP3 = N3.frac (667354949040560156584586451281603787965088356014674044763228653889) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_4f85410ef66f5163
  have hBridge3 : q11EdgeS003G024082P00AtanDown = N3.frac (-93481602273) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-93481602273 : Int) * (-93481602273 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (8738809963527358766529 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G024082P00AtanDown * q11EdgeS003G024082P00AtanDown) = N3.frac (8738809963527358766529) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G024082P00AtanDown ^ 2) = (q11EdgeS003G024082P00AtanDown * q11EdgeS003G024082P00AtanDown) := pow_two q11EdgeS003G024082P00AtanDown
  have hBridge10 : (q11EdgeS003G024082P00AtanDown ^ 2) = N3.frac (8738809963527358766529) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (667354949040560156584586451281603787965088356014674044763228653889 : Int) * (8738809963527358766529 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (5831888077884939870225277588862163909289285546566487566916809459122599490877492098881281 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G024082P00AtanP3 * (q11EdgeS003G024082P00AtanDown ^ 2)) = N3.frac (5831888077884939870225277588862163909289285546566487566916809459122599490877492098881281) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (5831888077884939870225277588862163909289285546566487566916809459122599490877492098881281 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (5831888077884939870225277588862163909289285546566487566916809459122599490877492098881281 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G024082P00AtanP3 * (q11EdgeS003G024082P00AtanDown ^ 2)) = q11EdgeS003G024082P00AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G024082P00AtanDown ^ 2) 3 q11EdgeS003G024082P00AtanP3 q11EdgeS003G024082P00AtanP4 q11EdgeS003G024082P00AtanP3_exact hBridge19
private theorem root158SharedFracBridge_94bfd59e78b0d92e : q11EdgeS003G024082P00AtanP5 = N3.frac (50963761641197329808869165421136631526855214731287740262561214167930476653257969280254757178117578648967443649) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS003G024082P00AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G024082P00AtanP5_exact : (q11EdgeS003G024082P00AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS003G024082P00AtanP5 := by
  have hBridge1 : q11EdgeS003G024082P00AtanP5 = N3.frac (50963761641197329808869165421136631526855214731287740262561214167930476653257969280254757178117578648967443649) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_94bfd59e78b0d92e
  have hBridge2 : q11EdgeS003G024082P00AtanP4 = N3.frac (5831888077884939870225277588862163909289285546566487566916809459122599490877492098881281) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_71b6412831580040
  have hBridge3 : q11EdgeS003G024082P00AtanDown = N3.frac (-93481602273) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-93481602273 : Int) * (-93481602273 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (8738809963527358766529 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G024082P00AtanDown * q11EdgeS003G024082P00AtanDown) = N3.frac (8738809963527358766529) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G024082P00AtanDown ^ 2) = (q11EdgeS003G024082P00AtanDown * q11EdgeS003G024082P00AtanDown) := pow_two q11EdgeS003G024082P00AtanDown
  have hBridge10 : (q11EdgeS003G024082P00AtanDown ^ 2) = N3.frac (8738809963527358766529) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (5831888077884939870225277588862163909289285546566487566916809459122599490877492098881281 : Int) * (8738809963527358766529 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (50963761641197329808869165421136631526855214731287740262561214167930476653257969280254757178117578648967443649 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G024082P00AtanP4 * (q11EdgeS003G024082P00AtanDown ^ 2)) = N3.frac (50963761641197329808869165421136631526855214731287740262561214167930476653257969280254757178117578648967443649) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (50963761641197329808869165421136631526855214731287740262561214167930476653257969280254757178117578648967443649 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (50963761641197329808869165421136631526855214731287740262561214167930476653257969280254757178117578648967443649 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G024082P00AtanP4 * (q11EdgeS003G024082P00AtanDown ^ 2)) = q11EdgeS003G024082P00AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G024082P00AtanDown ^ 2) 4 q11EdgeS003G024082P00AtanP4 q11EdgeS003G024082P00AtanP5 q11EdgeS003G024082P00AtanP4_exact hBridge19
private theorem root158SharedFracBridge_77ccf5f3803558d5 : q11EdgeS003G024082P00AtanP6 = N3.frac (445362628008928643459522537064417532771974525379462012405289507156731616970786053591927365915154184543369271248973892349214954824321) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS003G024082P00AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G024082P00AtanP6_exact : (q11EdgeS003G024082P00AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS003G024082P00AtanP6 := by
  have hBridge1 : q11EdgeS003G024082P00AtanP6 = N3.frac (445362628008928643459522537064417532771974525379462012405289507156731616970786053591927365915154184543369271248973892349214954824321) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_77ccf5f3803558d5
  have hBridge2 : q11EdgeS003G024082P00AtanP5 = N3.frac (50963761641197329808869165421136631526855214731287740262561214167930476653257969280254757178117578648967443649) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_94bfd59e78b0d92e
  have hBridge3 : q11EdgeS003G024082P00AtanDown = N3.frac (-93481602273) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-93481602273 : Int) * (-93481602273 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (8738809963527358766529 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G024082P00AtanDown * q11EdgeS003G024082P00AtanDown) = N3.frac (8738809963527358766529) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G024082P00AtanDown ^ 2) = (q11EdgeS003G024082P00AtanDown * q11EdgeS003G024082P00AtanDown) := pow_two q11EdgeS003G024082P00AtanDown
  have hBridge10 : (q11EdgeS003G024082P00AtanDown ^ 2) = N3.frac (8738809963527358766529) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (50963761641197329808869165421136631526855214731287740262561214167930476653257969280254757178117578648967443649 : Int) * (8738809963527358766529 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (445362628008928643459522537064417532771974525379462012405289507156731616970786053591927365915154184543369271248973892349214954824321 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G024082P00AtanP5 * (q11EdgeS003G024082P00AtanDown ^ 2)) = N3.frac (445362628008928643459522537064417532771974525379462012405289507156731616970786053591927365915154184543369271248973892349214954824321) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (445362628008928643459522537064417532771974525379462012405289507156731616970786053591927365915154184543369271248973892349214954824321 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (445362628008928643459522537064417532771974525379462012405289507156731616970786053591927365915154184543369271248973892349214954824321 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G024082P00AtanP5 * (q11EdgeS003G024082P00AtanDown ^ 2)) = q11EdgeS003G024082P00AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G024082P00AtanDown ^ 2) 5 q11EdgeS003G024082P00AtanP5 q11EdgeS003G024082P00AtanP6 q11EdgeS003G024082P00AtanP5_exact hBridge19
def q11EdgeS003G024082P00AtanSeries : QI := ⟨((-1457085271319224196163578034879713185663394792054902761639147384208823060277244909083021204360042916149814345851942238112435088504457391441975888240538819391713 : Rat) / (5005 * 2 ^ 520)), ((-1457085271303567787095961226449295936736670056143431199732456747273343264425662050285717231688170801124842300101577229056615063204715432800577433827082690203423 : Rat) / (5005 * 2 ^ 520))⟩
def q11EdgeS003G024082P00AtanShifted : QI := ⟨((262397902927624575024153211879498081594123107314124257831477789399668153181888020057371465259546897171120103796861422580372997213389263464210810120165598264633419690705833711 : Rat) / (477313995361328125 * 2 ^ 520)), ((262397902929117686548923483249372172794971605602362204814731665190521371205722453461390593706581483463944415697179147676453910121777050361476649693395837273591466891061080337 : Rat) / (477313995361328125 * 2 ^ 520))⟩
def q11EdgeS003G024082P00AtanPositive : QI := ⟨((2311087983566493083448073030957894322419409818167851857172799704439769423703688841272898956037850444479019676080360085035793780484859849128201547193116934297906857523621809903 : Rat) / (477313995361328125 * 2 ^ 520)), ((2311087983567986194981034962324028508649966323672400871034475726950845411363205211325578659310387728845439371386723385285144787320276855103167952950853251502980859364269469969 : Rat) / (477313995361328125 * 2 ^ 520))⟩
def q11EdgeS003G024082P00AtanValue : QI := ⟨((1551009265463 : Rat) / 1099511627776), ((1551009265465 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_353972a1598d0e13 : q11EdgeS003G024082P00AtanSeries.lo = N3.frac (-1457085271319224196163578034879713185663394792054902761639147384208823060277244909083021204360042916149814345851942238112435088504457391441975888240538819391713) (((5005 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G024082P00AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_9d8681fd211b0956 : q11EdgeS003G024082P00AtanSeries.hi = N3.frac (-1457085271303567787095961226449295936736670056143431199732456747273343264425662050285717231688170801124842300101577229056615063204715432800577433827082690203423) (((5005 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G024082P00AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G024082P00AtanSeries_exact : atser q11EdgeS003G024082P00AtanRatio = q11EdgeS003G024082P00AtanSeries := by
  refine q11Atser082_exact q11EdgeS003G024082P00AtanRatio q11EdgeS003G024082P00AtanDown q11EdgeS003G024082P00AtanUp q11EdgeS003G024082P00AtanH0 q11EdgeS003G024082P00AtanP6 q11EdgeS003G024082P00AtanSeries
    q11EdgeS003G024082P00AtanDown_exact q11EdgeS003G024082P00AtanUp_exact q11EdgeS003G024082P00AtanH0_exact q11EdgeS003G024082P00AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G024082P00AtanDown = N3.frac (-93481602273) (1099511627776) := rfl
  have hBridge5 : q11EdgeS003G024082P00AtanUp = N3.frac (-2921300071) (34359738368) := rfl
  have hBridge6 : q11EdgeS003G024082P00AtanH0 = N3.frac (991781071162402561783821165431623143963148382064671427988604048561115388422393645727664306314005412205155374715322252233117) (((385 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_91afdf834fc61f67
  have hBridge7 : q11EdgeS003G024082P00AtanP6 = N3.frac (445362628008928643459522537064417532771974525379462012405289507156731616970786053591927365915154184543369271248973892349214954824321) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_77ccf5f3803558d5
  have hInt8 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : (-93481602273 : Int) * 1 < (0 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 93481602272 rfl
  have hBridge11 : q11EdgeS003G024082P00AtanDown < (0 : Rat) := by simpa only [hBridge4, hBridge1] using N3.lt hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt14 : (((385 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt15 : (-93481602273 : Int) * (991781071162402561783821165431623143963148382064671427988604048561115388422393645727664306314005412205155374715322252233117 : Int) * (((385 * 2 ^ 440 : Nat) : Int) : Int) = (-92713283636293626071791479593038331120784858021053060995657644044067766673762111716555980356104296593331754619306035382282829473074941 : Int) * 1099511627776 * ((385 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS003G024082P00AtanDown * q11EdgeS003G024082P00AtanH0) = N3.frac (-92713283636293626071791479593038331120784858021053060995657644044067766673762111716555980356104296593331754619306035382282829473074941) (((385 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (-q11EdgeS003G024082P00AtanDown) = N3.frac (93481602273) (1099511627776) := (congrArg (fun a : Rat => -a) hBridge4).trans (N3.neg (-93481602273) (1099511627776))
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (93481602273 : Int) * (445362628008928643459522537064417532771974525379462012405289507156731616970786053591927365915154184543369271248973892349214954824321 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (41633212058788717340720508584335780778997665782410812246383465789445772092267198922055817063984980142954890334266431363950030030670838309281633 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge22 : ((-q11EdgeS003G024082P00AtanDown) * q11EdgeS003G024082P00AtanP6) = N3.frac (41633212058788717340720508584335780778997665782410812246383465789445772092267198922055817063984980142954890334266431363950030030670838309281633) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hBridge23 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt24 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt27 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (41633212058788717340720508584335780778997665782410812246383465789445772092267198922055817063984980142954890334266431363950030030670838309281633 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (41633212058788717340720508584335780778997665782410812246383465789445772092267198922055817063984980142954890334266431363950030030670838309281633 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge29 : (((-q11EdgeS003G024082P00AtanDown) * q11EdgeS003G024082P00AtanP6) / (13 : Rat)) = N3.frac (41633212058788717340720508584335780778997665782410812246383465789445772092267198922055817063984980142954890334266431363950030030670838309281633) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge22 hBridge23).trans (N3.div hInt24 hInt27 hInt25 hInt26 hInt28)
  have hInt30 : (((385 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt32 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt33 : ((-92713283636293626071791479593038331120784858021053060995657644044067766673762111716555980356104296593331754619306035382282829473074941 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (41633212058788717340720508584335780778997665782410812246383465789445772092267198922055817063984980142954890334266431363950030030670838309281633 : Int) * ((385 * 2 ^ 440 : Nat) : Int)) * (((5005 * 2 ^ 520 : Nat) : Int) : Int) = (-1457085271319224196163578034879713185663394792054902761639147384208823060277244909083021204360042916149814345851942238112435088504457391441975888240538819391713 : Int) * ((385 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((q11EdgeS003G024082P00AtanDown * q11EdgeS003G024082P00AtanH0) - (((-q11EdgeS003G024082P00AtanDown) * q11EdgeS003G024082P00AtanP6) / (13 : Rat))) = N3.frac (-1457085271319224196163578034879713185663394792054902761639147384208823060277244909083021204360042916149814345851942238112435088504457391441975888240538819391713) (((5005 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge29).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (((385 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt36 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt37 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt38 : ((-92713283636293626071791479593038331120784858021053060995657644044067766673762111716555980356104296593331754619306035382282829473074941 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (41633212058788717340720508584335780778997665782410812246383465789445772092267198922055817063984980142954890334266431363950030030670838309281633 : Int) * ((385 * 2 ^ 440 : Nat) : Int)) * (((5005 * 2 ^ 520 : Nat) : Int) : Int) = (-1457085271319192138590292767567360830871784853503702933436494927883393345008587035838510158616872933170675077417232162846877703352307149918852271695040672534303 : Int) * ((385 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge39 : ((q11EdgeS003G024082P00AtanDown * q11EdgeS003G024082P00AtanH0) + (((-q11EdgeS003G024082P00AtanDown) * q11EdgeS003G024082P00AtanP6) / (13 : Rat))) = N3.frac (-1457085271319192138590292767567360830871784853503702933436494927883393345008587035838510158616872933170675077417232162846877703352307149918852271695040672534303) (((5005 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge29).trans (N3.add hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((-2921300071 : Int) * 1099511627776 - (-93481602273 : Int) * 34359738368) * (1099511627776 : Int) = (1 : Int) * 34359738368 * 1099511627776 := rfl
  have hBridge44 : (q11EdgeS003G024082P00AtanUp - q11EdgeS003G024082P00AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt46 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt48 : ((-1457085271319192138590292767567360830871784853503702933436494927883393345008587035838510158616872933170675077417232162846877703352307149918852271695040672534303 : Int) * 1099511627776 + (1 : Int) * ((5005 * 2 ^ 520 : Nat) : Int)) * (((5005 * 2 ^ 520 : Nat) : Int) : Int) = (-1457085271303567787095961226449295936736670056143431199732456747273343264425662050285717231688170801124842300101577229056615063204715432800577433827082690203423 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge49 : (((q11EdgeS003G024082P00AtanDown * q11EdgeS003G024082P00AtanH0) + (((-q11EdgeS003G024082P00AtanDown) * q11EdgeS003G024082P00AtanP6) / (13 : Rat))) + (q11EdgeS003G024082P00AtanUp - q11EdgeS003G024082P00AtanDown)) = N3.frac (-1457085271303567787095961226449295936736670056143431199732456747273343264425662050285717231688170801124842300101577229056615063204715432800577433827082690203423) (((5005 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge39 hBridge44).trans (N3.add hInt45 hInt46 hInt47 hInt48)
  have hInt50 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge51 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt50
  have hBridge52 : q11EdgeS003G024082P00AtanSeries.lo = N3.frac (-1457085271319224196163578034879713185663394792054902761639147384208823060277244909083021204360042916149814345851942238112435088504457391441975888240538819391713) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_353972a1598d0e13
  have hBridge53 : q11EdgeS003G024082P00AtanSeries.hi = N3.frac (-1457085271303567787095961226449295936736670056143431199732456747273343264425662050285717231688170801124842300101577229056615063204715432800577433827082690203423) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_9d8681fd211b0956
  have hInt54 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt55 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt56 : (-1457085271319224196163578034879713185663394792054902761639147384208823060277244909083021204360042916149814345851942238112435088504457391441975888240538819391713 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) = (-1457085271319224196163578034879713185663394792054902761639147384208823060277244909083021204360042916149814345851942238112435088504457391441975888240538819391713 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge57 : ((q11EdgeS003G024082P00AtanDown * q11EdgeS003G024082P00AtanH0) - (((-q11EdgeS003G024082P00AtanDown) * q11EdgeS003G024082P00AtanP6) / (13 : Rat))) = q11EdgeS003G024082P00AtanSeries.lo := by simpa only [hBridge34, hBridge52] using N3.eq hInt54 hInt55 hInt56
  have hInt58 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt59 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt60 : (-1457085271303567787095961226449295936736670056143431199732456747273343264425662050285717231688170801124842300101577229056615063204715432800577433827082690203423 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) = (-1457085271303567787095961226449295936736670056143431199732456747273343264425662050285717231688170801124842300101577229056615063204715432800577433827082690203423 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge61 : (((q11EdgeS003G024082P00AtanDown * q11EdgeS003G024082P00AtanH0) + (((-q11EdgeS003G024082P00AtanDown) * q11EdgeS003G024082P00AtanP6) / (13 : Rat))) + (q11EdgeS003G024082P00AtanUp - q11EdgeS003G024082P00AtanDown)) = q11EdgeS003G024082P00AtanSeries.hi := by simpa only [hBridge49, hBridge53] using N3.eq hInt58 hInt59 hInt60
  simp only [q11QIFields082, q11AtserFinish082, abs_of_neg hBridge11, nAtan, hBridge51]
  exact ⟨hBridge57, hBridge61⟩
private theorem root158SharedFracBridge_126e7466415cbb70 : q11EdgeS003G024082P00AtanShifted.lo = N3.frac (262397902927624575024153211879498081594123107314124257831477789399668153181888020057371465259546897171120103796861422580372997213389263464210810120165598264633419690705833711) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G024082P00AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_8cb39501a58cbfe2 : q11EdgeS003G024082P00AtanShifted.hi = N3.frac (262397902929117686548923483249372172794971605602362204814731665190521371205722453461390593706581483463944415697179147676453910121777050361476649693395837273591466891061080337) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G024082P00AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G024082P00AtanShifted_exact : atanS q11EdgeS003G024082P00AtanReduced = q11EdgeS003G024082P00AtanShifted := by
  refine q11AtanS082_exact q11EdgeS003G024082P00AtanReduced q11EdgeS003G024082P00AtanRatio q11EdgeS003G024082P00AtanIndex q11EdgeS003G024082P00AtanSeries q11EdgeS003G024082P00AtanShifted
    q11EdgeS003G024082P00AtanIndex_exact q11EdgeS003G024082P00AtanRatio_exact q11EdgeS003G024082P00AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt4 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge5 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt4
  have hBridge6 : (atTab 1).lo = N3.frac (244978663126864154172) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : (atTab 1).hi = N3.frac (244978663126864154174) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS003G024082P00AtanSeries.lo = N3.frac (-1457085271319224196163578034879713185663394792054902761639147384208823060277244909083021204360042916149814345851942238112435088504457391441975888240538819391713) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_353972a1598d0e13
  have hBridge9 : q11EdgeS003G024082P00AtanSeries.hi = N3.frac (-1457085271303567787095961226449295936736670056143431199732456747273343264425662050285717231688170801124842300101577229056615063204715432800577433827082690203423) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_9d8681fd211b0956
  have hInt10 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt12 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt13 : ((244978663126864154172 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) + (-1457085271319224196163578034879713185663394792054902761639147384208823060277244909083021204360042916149814345851942238112435088504457391441975888240538819391713 : Int) * 1000000000000000000000) * (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) = (262397902927624575024153211879498081594123107314124257831477789399668153181888020057371465259546897171120103796861422580372997213389263464210810120165598264633419690705833711 : Int) * 1000000000000000000000 * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge14 : ((atTab 1).lo + q11EdgeS003G024082P00AtanSeries.lo) = N3.frac (262397902927624575024153211879498081594123107314124257831477789399668153181888020057371465259546897171120103796861422580372997213389263464210810120165598264633419690705833711) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge6 hBridge8).trans (N3.add hInt10 hInt11 hInt12 hInt13)
  have hInt15 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt17 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt18 : ((244978663126864154174 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) + (-1457085271303567787095961226449295936736670056143431199732456747273343264425662050285717231688170801124842300101577229056615063204715432800577433827082690203423 : Int) * 1000000000000000000000) * (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) = (262397902929117686548923483249372172794971605602362204814731665190521371205722453461390593706581483463944415697179147676453910121777050361476649693395837273591466891061080337 : Int) * 1000000000000000000000 * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge19 : ((atTab 1).hi + q11EdgeS003G024082P00AtanSeries.hi) = N3.frac (262397902929117686548923483249372172794971605602362204814731665190521371205722453461390593706581483463944415697179147676453910121777050361476649693395837273591466891061080337) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge7 hBridge9).trans (N3.add hInt15 hInt16 hInt17 hInt18)
  have hBridge20 : q11EdgeS003G024082P00AtanShifted.lo = N3.frac (262397902927624575024153211879498081594123107314124257831477789399668153181888020057371465259546897171120103796861422580372997213389263464210810120165598264633419690705833711) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_126e7466415cbb70
  have hBridge21 : q11EdgeS003G024082P00AtanShifted.hi = N3.frac (262397902929117686548923483249372172794971605602362204814731665190521371205722453461390593706581483463944415697179147676453910121777050361476649693395837273591466891061080337) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_8cb39501a58cbfe2
  have hInt22 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt23 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt24 : (262397902927624575024153211879498081594123107314124257831477789399668153181888020057371465259546897171120103796861422580372997213389263464210810120165598264633419690705833711 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) = (262397902927624575024153211879498081594123107314124257831477789399668153181888020057371465259546897171120103796861422580372997213389263464210810120165598264633419690705833711 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((atTab 1).lo + q11EdgeS003G024082P00AtanSeries.lo) = q11EdgeS003G024082P00AtanShifted.lo := by simpa only [hBridge14, hBridge20] using N3.eq hInt22 hInt23 hInt24
  have hInt26 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt27 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt28 : (262397902929117686548923483249372172794971605602362204814731665190521371205722453461390593706581483463944415697179147676453910121777050361476649693395837273591466891061080337 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) = (262397902929117686548923483249372172794971605602362204814731665190521371205722453461390593706581483463944415697179147676453910121777050361476649693395837273591466891061080337 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge29 : ((atTab 1).hi + q11EdgeS003G024082P00AtanSeries.hi) = q11EdgeS003G024082P00AtanShifted.hi := by simpa only [hBridge19, hBridge21] using N3.eq hInt26 hInt27 hInt28
  simp only [q11QIFields082, q11EdgeS003G024082P00AtanIndex, add]
  exact ⟨hBridge25, hBridge29⟩
private theorem root158SharedFracBridge_3107b5686c8aa20b : q11EdgeS003G024082P00AtanPositive.lo = N3.frac (2311087983566493083448073030957894322419409818167851857172799704439769423703688841272898956037850444479019676080360085035793780484859849128201547193116934297906857523621809903) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G024082P00AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_69d5aefd451b7bdb : q11EdgeS003G024082P00AtanPositive.hi = N3.frac (2311087983567986194981034962324028508649966323672400871034475726950845411363205211325578659310387728845439371386723385285144787320276855103167952950853251502980859364269469969) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G024082P00AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G024082P00AtanPositive_exact : atanP q11EdgeS003G024082P00AtanMagnitude = q11EdgeS003G024082P00AtanPositive := by
  refine q11AtanP082_exact q11EdgeS003G024082P00AtanMagnitude q11EdgeS003G024082P00AtanReduced q11EdgeS003G024082P00AtanShifted q11EdgeS003G024082P00AtanPositive
    q11EdgeS003G024082P00AtanReduced_exact q11EdgeS003G024082P00AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G024082P00AtanMagnitude = N3.frac (10736088981335107312551) (1734364624850000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (1734364624850000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1734364624849999999999 rfl
  have hInt7 : (1 : Int) * 1734364624850000000000 < (10736088981335107312551 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 9001724356485107312550 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS003G024082P00AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS003G024082P00AtanShifted.lo = N3.frac (262397902927624575024153211879498081594123107314124257831477789399668153181888020057371465259546897171120103796861422580372997213389263464210810120165598264633419690705833711) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_126e7466415cbb70
  have hBridge24 : q11EdgeS003G024082P00AtanShifted.hi = N3.frac (262397902929117686548923483249372172794971605602362204814731665190521371205722453461390593706581483463944415697179147676453910121777050361476649693395837273591466891061080337) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_8cb39501a58cbfe2
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt32 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt33 : ((157079632679489661923 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) - (262397902929117686548923483249372172794971605602362204814731665190521371205722453461390593706581483463944415697179147676453910121777050361476649693395837273591466891061080337 : Int) * 100000000000000000000) * (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) = (2311087983566493083448073030957894322419409818167851857172799704439769423703688841272898956037850444479019676080360085035793780484859849128201547193116934297906857523621809903 : Int) * 100000000000000000000 * ((477313995361328125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS003G024082P00AtanShifted.hi) = N3.frac (2311087983566493083448073030957894322419409818167851857172799704439769423703688841272898956037850444479019676080360085035793780484859849128201547193116934297906857523621809903) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt42 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt43 : ((314159265358979323847 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) - (262397902927624575024153211879498081594123107314124257831477789399668153181888020057371465259546897171120103796861422580372997213389263464210810120165598264633419690705833711 : Int) * 200000000000000000000) * (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) = (2311087983567986194981034962324028508649966323672400871034475726950845411363205211325578659310387728845439371386723385285144787320276855103167952950853251502980859364269469969 : Int) * 200000000000000000000 * ((477313995361328125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS003G024082P00AtanShifted.lo) = N3.frac (2311087983567986194981034962324028508649966323672400871034475726950845411363205211325578659310387728845439371386723385285144787320276855103167952950853251502980859364269469969) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS003G024082P00AtanPositive.lo = N3.frac (2311087983566493083448073030957894322419409818167851857172799704439769423703688841272898956037850444479019676080360085035793780484859849128201547193116934297906857523621809903) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_3107b5686c8aa20b
  have hBridge46 : q11EdgeS003G024082P00AtanPositive.hi = N3.frac (2311087983567986194981034962324028508649966323672400871034475726950845411363205211325578659310387728845439371386723385285144787320276855103167952950853251502980859364269469969) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_69d5aefd451b7bdb
  have hInt47 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt48 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt49 : (2311087983566493083448073030957894322419409818167851857172799704439769423703688841272898956037850444479019676080360085035793780484859849128201547193116934297906857523621809903 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) = (2311087983566493083448073030957894322419409818167851857172799704439769423703688841272898956037850444479019676080360085035793780484859849128201547193116934297906857523621809903 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS003G024082P00AtanShifted.hi) = q11EdgeS003G024082P00AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt52 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt53 : (2311087983567986194981034962324028508649966323672400871034475726950845411363205211325578659310387728845439371386723385285144787320276855103167952950853251502980859364269469969 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) = (2311087983567986194981034962324028508649966323672400871034475726950845411363205211325578659310387728845439371386723385285144787320276855103167952950853251502980859364269469969 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS003G024082P00AtanShifted.lo) = q11EdgeS003G024082P00AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS003G024082P00AtanValue_exact : atanI q11EdgeS003G024082P00AtanArgument = q11EdgeS003G024082P00AtanValue := by
  refine q11AtanI082_exact q11EdgeS003G024082P00AtanArgument q11EdgeS003G024082P00AtanMagnitude q11EdgeS003G024082P00AtanPositive q11EdgeS003G024082P00AtanValue
    q11EdgeS003G024082P00AtanMagnitude_exact q11EdgeS003G024082P00AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G024082P00AtanArgument = N3.frac (10736088981335107312551) (1734364624850000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (1734364624850000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1734364624849999999999 rfl
  have hInt7 : (0 : Int) * 1734364624850000000000 ≤ (10736088981335107312551 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 10736088981335107312551 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS003G024082P00AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS003G024082P00AtanPositive.lo = N3.frac (2311087983566493083448073030957894322419409818167851857172799704439769423703688841272898956037850444479019676080360085035793780484859849128201547193116934297906857523621809903) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_3107b5686c8aa20b
  have hBridge10 : q11EdgeS003G024082P00AtanPositive.hi = N3.frac (2311087983567986194981034962324028508649966323672400871034475726950845411363205211325578659310387728845439371386723385285144787320276855103167952950853251502980859364269469969) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_69d5aefd451b7bdb
  have hInt11 : 0 < ((477313995361328125 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt12 : (1551009265463 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) ≤ (2311087983566493083448073030957894322419409818167851857172799704439769423703688841272898956037850444479019676080360085035793780484859849128201547193116934297906857523621809903 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 346084288637493851014188636873437958104473399989529032514960624498528793404276571826687282209631486527727793351102627167300354845284418713173631820608081430328577462766665728 rfl
  have hInt13 : (2311087983566493083448073030957894322419409818167851857172799704439769423703688841272898956037850444479019676080360085035793780484859849128201547193116934297906857523621809903 : Int) * 1099511627776 < ((1551009265463 : Int)+1) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 1292247710614525154927412806388775417579955944055024894621426705233586171696263042892389398999483544126290992054741188372812882055931220510017296237874606569671422537233334271 rfl
  have hBridge14 : (rdn q11EdgeS003G024082P00AtanPositive.lo) = N3.frac (1551009265463) 1099511627776 := root129_rdn_cert (1551009265463 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((477313995361328125 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt16 : ((1551009265465 : Int)-1) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) < (2311087983567986194981034962324028508649966323672400871034475726950845411363205211325578659310387728845439371386723385285144787320276855103167952950853251502980859364269469969 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 349445781443566680091577736411533580073034459771966320080951475508146321844376373051754292373232475359168275936611024821041885231699481094739538904515963779257458715938258943 rfl
  have hInt17 : (2311087983567986194981034962324028508649966323672400871034475726950845411363205211325578659310387728845439371386723385285144787320276855103167952950853251502980859364269469969 : Int) * 1099511627776 ≤ (1551009265465 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 1288886217808452325850023706850679795611394884272587607055435854223968643256163241667322388835882555294850509469232790719071351669516158128451389153966724220742541284061741056 rfl
  have hBridge18 : (rup q11EdgeS003G024082P00AtanPositive.hi) = N3.frac (1551009265465) 1099511627776 := root129_rup_cert (1551009265465 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS003G024082P00AtanValue.lo = N3.frac (1551009265463) (1099511627776) := rfl
  have hBridge20 : q11EdgeS003G024082P00AtanValue.hi = N3.frac (1551009265465) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1551009265463 : Int) * 1099511627776 = (1551009265463 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS003G024082P00AtanPositive.lo) = q11EdgeS003G024082P00AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1551009265465 : Int) * 1099511627776 = (1551009265465 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS003G024082P00AtanPositive.hi) = q11EdgeS003G024082P00AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS003G024082P00 : EV := ⟨⟨((-10241095127 : Rat) / 274877906944), ((-5120547563 : Rat) / 137438953472)⟩, ⟨((829437772037 : Rat) / 1099511627776), ((414718886019 : Rat) / 549755813888)⟩, ⟨((1551009265463 : Rat) / 1099511627776), ((1551009265465 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS003G024082P00AtU_exact : edge q11EdgeS003G024082P00U q11EdgeS003G024082Y = q11EdgeS003G024082P00 := by
  refine q11Edge082_exact q11EdgeS003G024082P00U q11EdgeS003G024082Y q11EdgeS003G024082P00LogArgument q11EdgeS003G024082P00AtanArgument q11EdgeS003G024082P00LogValue q11EdgeS003G024082P00AtanValue q11EdgeS003G024082P00
    q11EdgeS003G024082P00LogArgument_exact q11EdgeS003G024082P00AtanArgument_exact q11EdgeS003G024082P00LogValue_exact q11EdgeS003G024082P00AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G024082P00U = N3.frac (10736088981335107312551) (5114720186568947245000) := rfl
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
  have hInt18 : (0 : Int) * 5114720186568947245000 ≤ (10736088981335107312551 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 10736088981335107312551 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS003G024082P00U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (1022944037313789449 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1022944037313789448 rfl
  have hInt22 : (0 : Int) * 1022944037313789449 ≤ (346872924970000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 346872924970000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS003G024082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS003G024082P00LogValue.lo = N3.frac (829437772037) (549755813888) := rfl
  have hBridge25 : q11EdgeS003G024082P00LogValue.hi = N3.frac (414718886019) (274877906944) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (829437772037 : Int) * (1099511627776 : Int) = (829437772037 : Int) * 2 * 549755813888 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G024082P00LogValue.lo) = N3.frac (829437772037) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (414718886019 : Int) * (549755813888 : Int) = (414718886019 : Int) * 2 * 274877906944 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G024082P00LogValue.hi) = N3.frac (414718886019) (549755813888) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS003G024082P00AtanValue.lo = N3.frac (1551009265463) (1099511627776) := rfl
  have hBridge37 : q11EdgeS003G024082P00AtanValue.hi = N3.frac (1551009265465) (1099511627776) := rfl
  have hInt38 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((829437772037 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-270073855739 : Int) * 1099511627776 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G024082P00LogValue.lo) - (1 : Rat)) = N3.frac (-270073855739) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (5114720186568947245000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (5623694317953189597804620677120000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (10736088981335107312551 : Int) * (-270073855739 : Int) * (5623694317953189597804620677120000 : Int) = (-2899536946746165235945982758080189 : Int) * 5114720186568947245000 * 1099511627776 := rfl
  have hBridge47 : (q11EdgeS003G024082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G024082P00LogValue.lo) - (1 : Rat))) = N3.frac (-2899536946746165235945982758080189) (5623694317953189597804620677120000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (1022944037313789449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (8787022371801858746569719808 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (346872924970000000 : Int) * (1551009265463 : Int) * (8787022371801858746569719808 : Int) = (4203149379427515713368046875 : Int) * 1022944037313789449 * 1099511627776 := rfl
  have hBridge52 : (q11EdgeS003G024082Y * q11EdgeS003G024082P00AtanValue.lo) = N3.frac (4203149379427515713368046875) (8787022371801858746569719808) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (5623694317953189597804620677120000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (8787022371801858746569719808 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (5623694317953189597804620677120000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-2899536946746165235945982758080189 : Int) * 8787022371801858746569719808 + (4203149379427515713368046875 : Int) * 5623694317953189597804620677120000) * (5623694317953189597804620677120000 : Int) = (-209521343912555179390432758080189 : Int) * 5623694317953189597804620677120000 * 8787022371801858746569719808 := rfl
  have hBridge57 : ((q11EdgeS003G024082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G024082P00LogValue.lo) - (1 : Rat))) + (q11EdgeS003G024082Y * q11EdgeS003G024082P00AtanValue.lo)) = N3.frac (-209521343912555179390432758080189) (5623694317953189597804620677120000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((414718886019 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (-135036927869 : Int) * 549755813888 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G024082P00LogValue.hi) - (1 : Rat)) = N3.frac (-135036927869) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (5114720186568947245000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (2811847158976594798902310338560000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (10736088981335107312551 : Int) * (-135036927869 : Int) * (2811847158976594798902310338560000 : Int) = (-1449768473367714573482323825383819 : Int) * 5114720186568947245000 * 549755813888 := rfl
  have hBridge67 : (q11EdgeS003G024082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G024082P00LogValue.hi) - (1 : Rat))) = N3.frac (-1449768473367714573482323825383819) (2811847158976594798902310338560000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (1022944037313789449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (8787022371801858746569719808 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (346872924970000000 : Int) * (1551009265465 : Int) * (8787022371801858746569719808 : Int) = (4203149379432935602820703125 : Int) * 1022944037313789449 * 1099511627776 := rfl
  have hBridge72 : (q11EdgeS003G024082Y * q11EdgeS003G024082P00AtanValue.hi) = N3.frac (4203149379432935602820703125) (8787022371801858746569719808) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (2811847158976594798902310338560000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (8787022371801858746569719808 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (2811847158976594798902310338560000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-1449768473367714573482323825383819 : Int) * 8787022371801858746569719808 + (4203149379432935602820703125 : Int) * 2811847158976594798902310338560000) * (2811847158976594798902310338560000 : Int) = (-104760671949175180579698825383819 : Int) * 2811847158976594798902310338560000 * 8787022371801858746569719808 := rfl
  have hBridge77 : ((q11EdgeS003G024082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G024082P00LogValue.hi) - (1 : Rat))) + (q11EdgeS003G024082Y * q11EdgeS003G024082P00AtanValue.hi)) = N3.frac (-104760671949175180579698825383819) (2811847158976594798902310338560000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (5623694317953189597804620677120000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-40964380508 : Int) * 5623694317953189597804620677120000 ≤ (-209521343912555179390432758080189 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2203340521741553580326465449230336 rfl
  have hInt80 : (-209521343912555179390432758080189 : Int) * 1099511627776 < ((-40964380508 : Int)+1) * 5623694317953189597804620677120000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3420353796211636017478155227889663 rfl
  have hBridge81 : (rdn ((q11EdgeS003G024082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G024082P00LogValue.lo) - (1 : Rat))) + (q11EdgeS003G024082Y * q11EdgeS003G024082P00AtanValue.lo))) = N3.frac (-40964380508) 1099511627776 := root129_rdn_cert (-40964380508 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (2811847158976594798902310338560000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-40964380504 : Int)-1) * 2811847158976594798902310338560000 < (-104760671949175180579698825383819 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 475310191674798234769197111443455 rfl
  have hInt84 : (-104760671949175180579698825383819 : Int) * 1099511627776 ≤ (-40964380504 : Int) * 2811847158976594798902310338560000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2336536967301796564133113227116544 rfl
  have hBridge85 : (rup ((q11EdgeS003G024082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G024082P00LogValue.hi) - (1 : Rat))) + (q11EdgeS003G024082Y * q11EdgeS003G024082P00AtanValue.hi))) = N3.frac (-40964380504) 1099511627776 := root129_rup_cert (-40964380504 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS003G024082P00.g.lo = N3.frac (-10241095127) (274877906944) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-40964380508 : Int) * 274877906944 = (-10241095127 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS003G024082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G024082P00LogValue.lo) - (1 : Rat))) + (q11EdgeS003G024082Y * q11EdgeS003G024082P00AtanValue.lo))) = q11EdgeS003G024082P00.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS003G024082P00.g.hi = N3.frac (-5120547563) (137438953472) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-40964380504 : Int) * 137438953472 = (-5120547563 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS003G024082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G024082P00LogValue.hi) - (1 : Rat))) + (q11EdgeS003G024082Y * q11EdgeS003G024082P00AtanValue.hi))) = q11EdgeS003G024082P00.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS003G024082P00.l.lo = N3.frac (829437772037) (1099511627776) := rfl
  have hInt97 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (829437772037 : Int) * 1099511627776 = (829437772037 : Int) * 1099511627776 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G024082P00LogValue.lo) = q11EdgeS003G024082P00.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS003G024082P00.l.hi = N3.frac (414718886019) (549755813888) := rfl
  have hInt102 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (414718886019 : Int) * 549755813888 = (414718886019 : Int) * 549755813888 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G024082P00LogValue.hi) = q11EdgeS003G024082P00.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS003G024082P00.a.lo = N3.frac (1551009265463) (1099511627776) := rfl
  have hInt107 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (1551009265463 : Int) * 1099511627776 = (1551009265463 : Int) * 1099511627776 := rfl
  have hBridge110 : q11EdgeS003G024082P00AtanValue.lo = q11EdgeS003G024082P00.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS003G024082P00.a.hi = N3.frac (1551009265465) (1099511627776) := rfl
  have hInt112 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (1551009265465 : Int) * 1099511627776 = (1551009265465 : Int) * 1099511627776 := rfl
  have hBridge115 : q11EdgeS003G024082P00AtanValue.hi = q11EdgeS003G024082P00.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS003G024082P00_exact : edge (q11EdgeS003G024082X - pinnedEdge 0) q11EdgeS003G024082Y = q11EdgeS003G024082P00 := by
  rw [q11EdgeS003G024082P00U_exact]
  exact q11EdgeS003G024082P00AtU_exact

end Li2Lean.P0.Q11Data
end
