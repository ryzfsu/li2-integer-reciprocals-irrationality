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
def q11EdgeS003G024082F02U : Rat := ((24801569494399712236301 : Rat) / 5114720186568947245000)
def q11EdgeS003G024082F02LogArgument : Rat := ((618125870037469478886125071875236746462162601 : Rat) / 26160362586895886513864876107593090025000000)
def q11EdgeS003G024082F02AtanArgument : Rat := ((24801569494399712236301 : Rat) / 1734364624850000000000)
theorem q11EdgeS003G024082F02U_exact : q11EdgeS003G024082X + frequencyEdge 2 = q11EdgeS003G024082F02U := by
  have hBridge1 : q11EdgeS003G024082X = N3.frac (12014769027977344123801) (5114720186568947245000) := rfl
  have hBridge2 : frequencyEdge 2 = N3.frac (5) (2) := by simp only [frequencyEdge, frequencyEdge2Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (5114720186568947245000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (5114720186568947245000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((12014769027977344123801 : Int) * 2 + (5 : Int) * 5114720186568947245000) * (5114720186568947245000 : Int) = (24801569494399712236301 : Int) * 5114720186568947245000 * 2 := rfl
  have hBridge7 : (q11EdgeS003G024082X + frequencyEdge 2) = N3.frac (24801569494399712236301) (5114720186568947245000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge2).trans (N3.add hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS003G024082F02U = N3.frac (24801569494399712236301) (5114720186568947245000) := rfl
  have hInt9 : (5114720186568947245000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (5114720186568947245000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (24801569494399712236301 : Int) * 5114720186568947245000 = (24801569494399712236301 : Int) * 5114720186568947245000 := rfl
  have hBridge12 : (q11EdgeS003G024082X + frequencyEdge 2) = q11EdgeS003G024082F02U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS003G024082F02LogArgument_exact : q11EdgeS003G024082F02U ^ 2 + q11EdgeS003G024082Y ^ 2 = q11EdgeS003G024082F02LogArgument := by
  have hBridge1 : q11EdgeS003G024082F02U = N3.frac (24801569494399712236301) (5114720186568947245000) := rfl
  have hInt2 : (5114720186568947245000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (5114720186568947245000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (26160362586895886513864876107593090025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (24801569494399712236301 : Int) * (24801569494399712236301 : Int) * (26160362586895886513864876107593090025000000 : Int) = (615117849385538397648602571875236746462162601 : Int) * 5114720186568947245000 * 5114720186568947245000 := rfl
  have hBridge6 : (q11EdgeS003G024082F02U * q11EdgeS003G024082F02U) = N3.frac (615117849385538397648602571875236746462162601) (26160362586895886513864876107593090025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G024082F02U ^ 2) = (q11EdgeS003G024082F02U * q11EdgeS003G024082F02U) := pow_two q11EdgeS003G024082F02U
  have hBridge8 : (q11EdgeS003G024082F02U ^ 2) = N3.frac (615117849385538397648602571875236746462162601) (26160362586895886513864876107593090025000000) := hBridge7.trans hBridge6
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
  have hInt20 : ((615117849385538397648602571875236746462162601 : Int) * 1046414503475835460554595044303723601 + (120320826077243249500900000000000000 : Int) * 26160362586895886513864876107593090025000000) * (26160362586895886513864876107593090025000000 : Int) = (618125870037469478886125071875236746462162601 : Int) * 26160362586895886513864876107593090025000000 * 1046414503475835460554595044303723601 := rfl
  have hBridge21 : ((q11EdgeS003G024082F02U ^ 2) + (q11EdgeS003G024082Y ^ 2)) = N3.frac (618125870037469478886125071875236746462162601) (26160362586895886513864876107593090025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS003G024082F02LogArgument = N3.frac (618125870037469478886125071875236746462162601) (26160362586895886513864876107593090025000000) := rfl
  have hInt23 : (26160362586895886513864876107593090025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (26160362586895886513864876107593090025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (618125870037469478886125071875236746462162601 : Int) * 26160362586895886513864876107593090025000000 = (618125870037469478886125071875236746462162601 : Int) * 26160362586895886513864876107593090025000000 := rfl
  have hBridge26 : ((q11EdgeS003G024082F02U ^ 2) + (q11EdgeS003G024082Y ^ 2)) = q11EdgeS003G024082F02LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS003G024082F02AtanArgument_exact : q11EdgeS003G024082F02U / q11EdgeS003G024082Y = q11EdgeS003G024082F02AtanArgument := by
  have hBridge1 : q11EdgeS003G024082F02U = N3.frac (24801569494399712236301) (5114720186568947245000) := rfl
  have hBridge2 : q11EdgeS003G024082Y = N3.frac (346872924970000000) (1022944037313789449) := rfl
  have hInt3 : (5114720186568947245000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1022944037313789449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1734364624850000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (346872924970000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (24801569494399712236301 : Int) * 1022944037313789449 * (1734364624850000000000 : Int) = (24801569494399712236301 : Int) * 5114720186568947245000 * (346872924970000000 : Int) := rfl
  have hBridge8 : (q11EdgeS003G024082F02U / q11EdgeS003G024082Y) = N3.frac (24801569494399712236301) (1734364624850000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS003G024082F02AtanArgument = N3.frac (24801569494399712236301) (1734364624850000000000) := rfl
  have hInt10 : (1734364624850000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1734364624850000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (24801569494399712236301 : Int) * 1734364624850000000000 = (24801569494399712236301 : Int) * 1734364624850000000000 := rfl
  have hBridge13 : (q11EdgeS003G024082F02U / q11EdgeS003G024082Y) = q11EdgeS003G024082F02AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS003G024082F02LogK : Int := 5
def q11EdgeS003G024082F02LogDown : Rat := ((811863486311 : Rat) / 1099511627776)
def q11EdgeS003G024082F02LogUp : Rat := ((101482935789 : Rat) / 137438953472)
def q11EdgeS003G024082F02LogY : Rat := ((-287648141465 : Rat) / 1911375114087)
theorem q11EdgeS003G024082F02LogK_exact : logRed q11EdgeS003G024082F02LogArgument = q11EdgeS003G024082F02LogK := by
  have hBridge1 : q11EdgeS003G024082F02LogArgument = N3.frac (618125870037469478886125071875236746462162601) (26160362586895886513864876107593090025000000) := rfl
  have hInt2 : (26160362586895886513864876107593090025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (5362379677620316594010569685917868950597401 : Int) * 618125870037469478886125071875236746462162601 + (-126704115537016616337559599657841690751340854 : Int) * 26160362586895886513864876107593090025000000 = 1 := rfl
  have hBridge4 : q11EdgeS003G024082F02LogArgument.num = (618125870037469478886125071875236746462162601 : Int) ∧ q11EdgeS003G024082F02LogArgument.den = (26160362586895886513864876107593090025000000 : Nat) := N3.canonical hInt2 (5362379677620316594010569685917868950597401) (-126704115537016616337559599657841690751340854) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 148 ≤ 618125870037469478886125071875236746462162601 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (618125870037469478886125071875236746462162601 : Nat) < 2 ^ (148 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 618125870037469478886125071875236746462162601 = 148 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 144 ≤ 26160362586895886513864876107593090025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (26160362586895886513864876107593090025000000 : Nat) < 2 ^ (144 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 26160362586895886513864876107593090025000000 = 144 := N3.log2 hInt8 hInt9
  have hBridge11 : (16 : Rat) = N3.frac (16) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (16 : Int)
  have hInt12 : 0 ≤ (4 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4 rfl
  have hInt13 : ((2 : Int) ^ 4) = 16 := rfl
  have hBridge14 : pow2z (4 : Int) = (16 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (4 : Int) = (16 : Rat) := hBridge14
  have hBridge16 : pow2z (4 : Int) = N3.frac (16) (1) := hBridge15.trans hBridge11
  have hInt17 : (26160362586895886513864876107593090025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (418565801390334184221838017721489440400000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (16 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (618125870037469478886125071875236746462162601 : Int) * 1 * (418565801390334184221838017721489440400000000 : Int) = (618125870037469478886125071875236746462162601 : Int) * 26160362586895886513864876107593090025000000 * (16 : Int) := rfl
  have hBridge22 : (q11EdgeS003G024082F02LogArgument / pow2z (4 : Int)) = N3.frac (618125870037469478886125071875236746462162601) (418565801390334184221838017721489440400000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt40 : 0 < (418565801390334184221838017721489440400000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 418565801390334184221838017721489440399999999 rfl
  have hInt41 : (4 : Int) * 418565801390334184221838017721489440400000000 < (618125870037469478886125071875236746462162601 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 180114404551071699771023144739752477786487802 rfl
  have hBridge42 : ((4 : Rat) / (3 : Rat)) < (q11EdgeS003G024082F02LogArgument / pow2z (4 : Int)) := by simpa only [hBridge30, hBridge22] using N3.lt hInt39 hInt40 hInt41
  have hInt43 : (148 : Int) - 144 = 4 := rfl
  have he : (Nat.log2 q11EdgeS003G024082F02LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS003G024082F02LogArgument.den : Int) = 4 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 618125870037469478886125071875236746462162601 : Int) - (Nat.log2 26160362586895886513864876107593090025000000 : Int)) = 4
    rw [hBridge7, hBridge10]
    exact hInt43
  exact root129_logRed_upper q11EdgeS003G024082F02LogArgument (4) he hBridge42
theorem q11EdgeS003G024082F02LogDown_exact : rdn (q11EdgeS003G024082F02LogArgument / pow2z q11EdgeS003G024082F02LogK) = q11EdgeS003G024082F02LogDown := by
  have hBridge1 : (32 : Rat) = N3.frac (32) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (32 : Int)
  have hInt2 : 0 ≤ (5 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5 rfl
  have hInt3 : ((2 : Int) ^ 5) = 32 := rfl
  have hBridge4 : pow2z (5 : Int) = (32 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (5 : Int) = (32 : Rat) := hBridge4
  have hBridge6 : pow2z (5 : Int) = N3.frac (32) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS003G024082F02LogK = pow2z (5 : Int) := by simp only [q11EdgeS003G024082F02LogK]
  have hBridge8 : pow2z q11EdgeS003G024082F02LogK = N3.frac (32) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G024082F02LogArgument = N3.frac (618125870037469478886125071875236746462162601) (26160362586895886513864876107593090025000000) := rfl
  have hInt10 : (26160362586895886513864876107593090025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (837131602780668368443676035442978880800000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (618125870037469478886125071875236746462162601 : Int) * 1 * (837131602780668368443676035442978880800000000 : Int) = (618125870037469478886125071875236746462162601 : Int) * 26160362586895886513864876107593090025000000 * (32 : Int) := rfl
  have hBridge15 : (q11EdgeS003G024082F02LogArgument / pow2z q11EdgeS003G024082F02LogK) = N3.frac (618125870037469478886125071875236746462162601) (837131602780668368443676035442978880800000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (837131602780668368443676035442978880800000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (811863486311 : Int) * 837131602780668368443676035442978880800000000 ≤ (618125870037469478886125071875236746462162601 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 725649362598757743286916474549709889900005376 rfl
  have hInt18 : (618125870037469478886125071875236746462162601 : Int) * 1099511627776 < ((811863486311 : Int)+1) * 837131602780668368443676035442978880800000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 111482240181910625156759560893268990899994623 rfl
  have hBridge19 : (rdn (q11EdgeS003G024082F02LogArgument / pow2z q11EdgeS003G024082F02LogK)) = N3.frac (811863486311) 1099511627776 := root129_rdn_cert (811863486311 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS003G024082F02LogDown = N3.frac (811863486311) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (811863486311 : Int) * 1099511627776 = (811863486311 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS003G024082F02LogArgument / pow2z q11EdgeS003G024082F02LogK)) = q11EdgeS003G024082F02LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS003G024082F02LogUp_exact : rup (q11EdgeS003G024082F02LogArgument / pow2z q11EdgeS003G024082F02LogK) = q11EdgeS003G024082F02LogUp := by
  have hBridge1 : (32 : Rat) = N3.frac (32) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (32 : Int)
  have hInt2 : 0 ≤ (5 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5 rfl
  have hInt3 : ((2 : Int) ^ 5) = 32 := rfl
  have hBridge4 : pow2z (5 : Int) = (32 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (5 : Int) = (32 : Rat) := hBridge4
  have hBridge6 : pow2z (5 : Int) = N3.frac (32) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS003G024082F02LogK = pow2z (5 : Int) := by simp only [q11EdgeS003G024082F02LogK]
  have hBridge8 : pow2z q11EdgeS003G024082F02LogK = N3.frac (32) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G024082F02LogArgument = N3.frac (618125870037469478886125071875236746462162601) (26160362586895886513864876107593090025000000) := rfl
  have hInt10 : (26160362586895886513864876107593090025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (837131602780668368443676035442978880800000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (618125870037469478886125071875236746462162601 : Int) * 1 * (837131602780668368443676035442978880800000000 : Int) = (618125870037469478886125071875236746462162601 : Int) * 26160362586895886513864876107593090025000000 * (32 : Int) := rfl
  have hBridge15 : (q11EdgeS003G024082F02LogArgument / pow2z q11EdgeS003G024082F02LogK) = N3.frac (618125870037469478886125071875236746462162601) (837131602780668368443676035442978880800000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (837131602780668368443676035442978880800000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((811863486312 : Int)-1) * 837131602780668368443676035442978880800000000 < (618125870037469478886125071875236746462162601 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 725649362598757743286916474549709889900005375 rfl
  have hInt18 : (618125870037469478886125071875236746462162601 : Int) * 1099511627776 ≤ (811863486312 : Int) * 837131602780668368443676035442978880800000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 111482240181910625156759560893268990899994624 rfl
  have hBridge19 : (rup (q11EdgeS003G024082F02LogArgument / pow2z q11EdgeS003G024082F02LogK)) = N3.frac (811863486312) 1099511627776 := root129_rup_cert (811863486312 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS003G024082F02LogUp = N3.frac (101482935789) (137438953472) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (811863486312 : Int) * 137438953472 = (101482935789 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS003G024082F02LogArgument / pow2z q11EdgeS003G024082F02LogK)) = q11EdgeS003G024082F02LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS003G024082F02LogY_exact : logCoordinate q11EdgeS003G024082F02LogDown = q11EdgeS003G024082F02LogY := by
  have hBridge1 : q11EdgeS003G024082F02LogDown = N3.frac (811863486311) (1099511627776) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((811863486311 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-287648141465 : Int) * 1099511627776 * 1 := rfl
  have hBridge7 : (q11EdgeS003G024082F02LogDown - (1 : Rat)) = N3.frac (-287648141465) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((811863486311 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (1911375114087 : Int) * 1099511627776 * 1 := rfl
  have hBridge13 : (q11EdgeS003G024082F02LogDown + (1 : Rat)) = N3.frac (1911375114087) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1911375114087 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1911375114087 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-287648141465 : Int) * 1099511627776 * (1911375114087 : Int) = (-287648141465 : Int) * 1099511627776 * (1911375114087 : Int) := rfl
  have hBridge19 : ((q11EdgeS003G024082F02LogDown - (1 : Rat)) / (q11EdgeS003G024082F02LogDown + (1 : Rat))) = N3.frac (-287648141465) (1911375114087) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS003G024082F02LogDown = ((q11EdgeS003G024082F02LogDown - (1 : Rat)) / (q11EdgeS003G024082F02LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS003G024082F02LogDown = N3.frac (-287648141465) (1911375114087) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS003G024082F02LogY = N3.frac (-287648141465) (1911375114087) := rfl
  have hInt23 : (1911375114087 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1911375114087 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-287648141465 : Int) * 1911375114087 = (-287648141465 : Int) * 1911375114087 := rfl
  have hBridge26 : logCoordinate q11EdgeS003G024082F02LogDown = q11EdgeS003G024082F02LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS003G024082F02LogH0 : Rat := ((16832166506119506889762214536503132371977881454548585723605201887869765903670848759574058886749320712792810513151600128841716 : Rat) / 16704317760699011744128020460244994735157129866223754681489794330967746417532632767667281726453857485112852004729648374953791)
def q11EdgeS003G024082F02LogH1 : Rat := ((1545159534182631395842736073818913354150907241875449430191127269040436683696682687970911921856966533 : Rat) / 4572322851967288055878419227088957566054393738340615297879852137289022271294138206625090554848683439)
def q11EdgeS003G024082F02LogH2 : Rat := ((1272150537823998549992415475210336348536198922109703774924684260292890637856 : Rat) / 6257704313973560630880428464751486830444574404589969917371353241509436256155)
def q11EdgeS003G024082F02LogH3 : Rat := ((49817048674460566676450731312587831059828851427357 : Rat) / 342573038247067920213611308240109039539145585549199)
def q11EdgeS003G024082F02LogH4 : Rat := ((1515984302735423436866492 : Rat) / 13395634364754004974759753)
def q11EdgeS003G024082F02LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS003G024082F02LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS003G024082F02LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS003G024082F02LogP1 : Rat := ((82741453288268652346225 : Rat) / 3653354826751092265843569)
def q11EdgeS003G024082F02LogP2 : Rat := ((6846148092254743382055847055358732197271750625 : Rat) / 13347001490145503384945895126238014527499178657761)
def q11EdgeS003G024082F02LogP3 : Rat := ((566460242579865397890389051098211485058864036244260810349319360140625 : Rat) / 48761332316677095825042299725336261016451229126675090265231323959813789009)
def q11EdgeS003G024082F02LogP4 : Rat := ((46869743701083262302087422901677256875298694513609950153177528903560736956558594652187890625 : Rat) / 178142448777946287891366982873595749326794561234049946670643589764507361219252137920458073565533121)
def q11EdgeS003G024082F02LogP5 : Rat := ((3878070709076304649379078280402963047477103165692510577379907800848397015040837588389100491502689639645939931640625 : Rat) / 650817575092169288732260537412142652019108955826899533045056921985756353929842835103920067264436005913487740444012274348849)
def q11EdgeS003G024082F02LogP6 : Rat := ((320877206423639951569076022389065698179075052294850487942155218627168190033552198635712337118317538410385589960285568181555670019775390625 : Rat) / 2377667529297418112925786002084283609096038100282387363402223822341564441669251047282338397099240324638581315894275543387863726242367385813169202081)
theorem q11EdgeS003G024082F02LogH6_exact : hsum (q11EdgeS003G024082F02LogY ^ 2) 6 0 = q11EdgeS003G024082F02LogH6 := by
  have hBridge1 : q11EdgeS003G024082F02LogY = N3.frac (-287648141465) (1911375114087) := rfl
  have hInt2 : (1911375114087 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1911375114087 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3653354826751092265843569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-287648141465 : Int) * (-287648141465 : Int) * (3653354826751092265843569 : Int) = (82741453288268652346225 : Int) * 1911375114087 * 1911375114087 := rfl
  have hBridge6 : (q11EdgeS003G024082F02LogY * q11EdgeS003G024082F02LogY) = N3.frac (82741453288268652346225) (3653354826751092265843569) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G024082F02LogY ^ 2) = (q11EdgeS003G024082F02LogY * q11EdgeS003G024082F02LogY) := pow_two q11EdgeS003G024082F02LogY
  have hBridge8 : (q11EdgeS003G024082F02LogY ^ 2) = N3.frac (82741453288268652346225) (3653354826751092265843569) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G024082F02LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS003G024082F02LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS003G024082F02LogH5_exact : hsum (q11EdgeS003G024082F02LogY ^ 2) 5 1 = q11EdgeS003G024082F02LogH5 := by
  have hBridge1 : q11EdgeS003G024082F02LogY = N3.frac (-287648141465) (1911375114087) := rfl
  have hInt2 : (1911375114087 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1911375114087 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3653354826751092265843569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-287648141465 : Int) * (-287648141465 : Int) * (3653354826751092265843569 : Int) = (82741453288268652346225 : Int) * 1911375114087 * 1911375114087 := rfl
  have hBridge6 : (q11EdgeS003G024082F02LogY * q11EdgeS003G024082F02LogY) = N3.frac (82741453288268652346225) (3653354826751092265843569) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G024082F02LogY ^ 2) = (q11EdgeS003G024082F02LogY * q11EdgeS003G024082F02LogY) := pow_two q11EdgeS003G024082F02LogY
  have hBridge8 : (q11EdgeS003G024082F02LogY ^ 2) = N3.frac (82741453288268652346225) (3653354826751092265843569) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G024082F02LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G024082F02LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (3653354826751092265843569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (82741453288268652346225 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 3653354826751092265843569 * 1 := rfl
  have hBridge23 : ((q11EdgeS003G024082F02LogY ^ 2) * q11EdgeS003G024082F02LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS003G024082F02LogY ^ 2) * q11EdgeS003G024082F02LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS003G024082F02LogY ^ 2) * q11EdgeS003G024082F02LogH6)) = q11EdgeS003G024082F02LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G024082F02LogY ^ 2) 5 0 q11EdgeS003G024082F02LogH6 q11EdgeS003G024082F02LogH5 q11EdgeS003G024082F02LogH6_exact hBridge32
theorem q11EdgeS003G024082F02LogH4_exact : hsum (q11EdgeS003G024082F02LogY ^ 2) 4 2 = q11EdgeS003G024082F02LogH4 := by
  have hBridge1 : q11EdgeS003G024082F02LogY = N3.frac (-287648141465) (1911375114087) := rfl
  have hInt2 : (1911375114087 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1911375114087 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3653354826751092265843569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-287648141465 : Int) * (-287648141465 : Int) * (3653354826751092265843569 : Int) = (82741453288268652346225 : Int) * 1911375114087 * 1911375114087 := rfl
  have hBridge6 : (q11EdgeS003G024082F02LogY * q11EdgeS003G024082F02LogY) = N3.frac (82741453288268652346225) (3653354826751092265843569) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G024082F02LogY ^ 2) = (q11EdgeS003G024082F02LogY * q11EdgeS003G024082F02LogY) := pow_two q11EdgeS003G024082F02LogY
  have hBridge8 : (q11EdgeS003G024082F02LogY ^ 2) = N3.frac (82741453288268652346225) (3653354826751092265843569) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G024082F02LogH4 = N3.frac (1515984302735423436866492) (13395634364754004974759753) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G024082F02LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (3653354826751092265843569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (40186903094262014924279259 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (82741453288268652346225 : Int) * (1 : Int) * (40186903094262014924279259 : Int) = (82741453288268652346225 : Int) * 3653354826751092265843569 * 11 := rfl
  have hBridge23 : ((q11EdgeS003G024082F02LogY ^ 2) * q11EdgeS003G024082F02LogH5) = N3.frac (82741453288268652346225) (40186903094262014924279259) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (40186903094262014924279259 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (13395634364754004974759753 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 40186903094262014924279259 + (82741453288268652346225 : Int) * 9) * (13395634364754004974759753 : Int) = (1515984302735423436866492 : Int) * 9 * 40186903094262014924279259 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS003G024082F02LogY ^ 2) * q11EdgeS003G024082F02LogH5)) = N3.frac (1515984302735423436866492) (13395634364754004974759753) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (13395634364754004974759753 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (13395634364754004974759753 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1515984302735423436866492 : Int) * 13395634364754004974759753 = (1515984302735423436866492 : Int) * 13395634364754004974759753 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS003G024082F02LogY ^ 2) * q11EdgeS003G024082F02LogH5)) = q11EdgeS003G024082F02LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G024082F02LogY ^ 2) 4 1 q11EdgeS003G024082F02LogH5 q11EdgeS003G024082F02LogH4 q11EdgeS003G024082F02LogH5_exact hBridge32
theorem q11EdgeS003G024082F02LogH3_exact : hsum (q11EdgeS003G024082F02LogY ^ 2) 3 3 = q11EdgeS003G024082F02LogH3 := by
  have hBridge1 : q11EdgeS003G024082F02LogY = N3.frac (-287648141465) (1911375114087) := rfl
  have hInt2 : (1911375114087 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1911375114087 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3653354826751092265843569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-287648141465 : Int) * (-287648141465 : Int) * (3653354826751092265843569 : Int) = (82741453288268652346225 : Int) * 1911375114087 * 1911375114087 := rfl
  have hBridge6 : (q11EdgeS003G024082F02LogY * q11EdgeS003G024082F02LogY) = N3.frac (82741453288268652346225) (3653354826751092265843569) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G024082F02LogY ^ 2) = (q11EdgeS003G024082F02LogY * q11EdgeS003G024082F02LogY) := pow_two q11EdgeS003G024082F02LogY
  have hBridge8 : (q11EdgeS003G024082F02LogY ^ 2) = N3.frac (82741453288268652346225) (3653354826751092265843569) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G024082F02LogH3 = N3.frac (49817048674460566676450731312587831059828851427357) (342573038247067920213611308240109039539145585549199) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G024082F02LogH4 = N3.frac (1515984302735423436866492) (13395634364754004974759753) := rfl
  have hInt19 : (3653354826751092265843569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (13395634364754004974759753 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (48939005463866845744801615462872719934163655078457 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (82741453288268652346225 : Int) * (1515984302735423436866492 : Int) * (48939005463866845744801615462872719934163655078457 : Int) = (125434744370531561664159407102158732237885192700 : Int) * 3653354826751092265843569 * 13395634364754004974759753 := rfl
  have hBridge23 : ((q11EdgeS003G024082F02LogY ^ 2) * q11EdgeS003G024082F02LogH4) = N3.frac (125434744370531561664159407102158732237885192700) (48939005463866845744801615462872719934163655078457) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (48939005463866845744801615462872719934163655078457 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (342573038247067920213611308240109039539145585549199 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 48939005463866845744801615462872719934163655078457 + (125434744370531561664159407102158732237885192700 : Int) * 7) * (342573038247067920213611308240109039539145585549199 : Int) = (49817048674460566676450731312587831059828851427357 : Int) * 7 * 48939005463866845744801615462872719934163655078457 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS003G024082F02LogY ^ 2) * q11EdgeS003G024082F02LogH4)) = N3.frac (49817048674460566676450731312587831059828851427357) (342573038247067920213611308240109039539145585549199) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (342573038247067920213611308240109039539145585549199 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (342573038247067920213611308240109039539145585549199 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (49817048674460566676450731312587831059828851427357 : Int) * 342573038247067920213611308240109039539145585549199 = (49817048674460566676450731312587831059828851427357 : Int) * 342573038247067920213611308240109039539145585549199 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS003G024082F02LogY ^ 2) * q11EdgeS003G024082F02LogH4)) = q11EdgeS003G024082F02LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G024082F02LogY ^ 2) 3 2 q11EdgeS003G024082F02LogH4 q11EdgeS003G024082F02LogH3 q11EdgeS003G024082F02LogH4_exact hBridge32
theorem q11EdgeS003G024082F02LogH2_exact : hsum (q11EdgeS003G024082F02LogY ^ 2) 2 4 = q11EdgeS003G024082F02LogH2 := by
  have hBridge1 : q11EdgeS003G024082F02LogY = N3.frac (-287648141465) (1911375114087) := rfl
  have hInt2 : (1911375114087 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1911375114087 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3653354826751092265843569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-287648141465 : Int) * (-287648141465 : Int) * (3653354826751092265843569 : Int) = (82741453288268652346225 : Int) * 1911375114087 * 1911375114087 := rfl
  have hBridge6 : (q11EdgeS003G024082F02LogY * q11EdgeS003G024082F02LogY) = N3.frac (82741453288268652346225) (3653354826751092265843569) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G024082F02LogY ^ 2) = (q11EdgeS003G024082F02LogY * q11EdgeS003G024082F02LogY) := pow_two q11EdgeS003G024082F02LogY
  have hBridge8 : (q11EdgeS003G024082F02LogY ^ 2) = N3.frac (82741453288268652346225) (3653354826751092265843569) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G024082F02LogH2 = N3.frac (1272150537823998549992415475210336348536198922109703774924684260292890637856) (6257704313973560630880428464751486830444574404589969917371353241509436256155) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G024082F02LogH3 = N3.frac (49817048674460566676450731312587831059828851427357) (342573038247067920213611308240109039539145585549199) := rfl
  have hInt19 : (3653354826751092265843569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (342573038247067920213611308240109039539145585549199 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1251540862794712126176085692950297366088914880917993983474270648301887251231 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (82741453288268652346225 : Int) * (49817048674460566676450731312587831059828851427357 : Int) * (1251540862794712126176085692950297366088914880917993983474270648301887251231 : Int) = (4121935005857284763265956452007796489456808238341958290082722398200677325 : Int) * 3653354826751092265843569 * 342573038247067920213611308240109039539145585549199 := rfl
  have hBridge23 : ((q11EdgeS003G024082F02LogY ^ 2) * q11EdgeS003G024082F02LogH3) = N3.frac (4121935005857284763265956452007796489456808238341958290082722398200677325) (1251540862794712126176085692950297366088914880917993983474270648301887251231) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1251540862794712126176085692950297366088914880917993983474270648301887251231 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (6257704313973560630880428464751486830444574404589969917371353241509436256155 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1251540862794712126176085692950297366088914880917993983474270648301887251231 + (4121935005857284763265956452007796489456808238341958290082722398200677325 : Int) * 5) * (6257704313973560630880428464751486830444574404589969917371353241509436256155 : Int) = (1272150537823998549992415475210336348536198922109703774924684260292890637856 : Int) * 5 * 1251540862794712126176085692950297366088914880917993983474270648301887251231 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS003G024082F02LogY ^ 2) * q11EdgeS003G024082F02LogH3)) = N3.frac (1272150537823998549992415475210336348536198922109703774924684260292890637856) (6257704313973560630880428464751486830444574404589969917371353241509436256155) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (6257704313973560630880428464751486830444574404589969917371353241509436256155 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (6257704313973560630880428464751486830444574404589969917371353241509436256155 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1272150537823998549992415475210336348536198922109703774924684260292890637856 : Int) * 6257704313973560630880428464751486830444574404589969917371353241509436256155 = (1272150537823998549992415475210336348536198922109703774924684260292890637856 : Int) * 6257704313973560630880428464751486830444574404589969917371353241509436256155 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS003G024082F02LogY ^ 2) * q11EdgeS003G024082F02LogH3)) = q11EdgeS003G024082F02LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G024082F02LogY ^ 2) 2 3 q11EdgeS003G024082F02LogH3 q11EdgeS003G024082F02LogH2 q11EdgeS003G024082F02LogH3_exact hBridge32
theorem q11EdgeS003G024082F02LogH1_exact : hsum (q11EdgeS003G024082F02LogY ^ 2) 1 5 = q11EdgeS003G024082F02LogH1 := by
  have hBridge1 : q11EdgeS003G024082F02LogY = N3.frac (-287648141465) (1911375114087) := rfl
  have hInt2 : (1911375114087 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1911375114087 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3653354826751092265843569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-287648141465 : Int) * (-287648141465 : Int) * (3653354826751092265843569 : Int) = (82741453288268652346225 : Int) * 1911375114087 * 1911375114087 := rfl
  have hBridge6 : (q11EdgeS003G024082F02LogY * q11EdgeS003G024082F02LogY) = N3.frac (82741453288268652346225) (3653354826751092265843569) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G024082F02LogY ^ 2) = (q11EdgeS003G024082F02LogY * q11EdgeS003G024082F02LogY) := pow_two q11EdgeS003G024082F02LogY
  have hBridge8 : (q11EdgeS003G024082F02LogY ^ 2) = N3.frac (82741453288268652346225) (3653354826751092265843569) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G024082F02LogH1 = N3.frac (1545159534182631395842736073818913354150907241875449430191127269040436683696682687970911921856966533) (4572322851967288055878419227088957566054393738340615297879852137289022271294138206625090554848683439) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G024082F02LogH2 = N3.frac (1272150537823998549992415475210336348536198922109703774924684260292890637856) (6257704313973560630880428464751486830444574404589969917371353241509436256155) := rfl
  have hInt19 : (3653354826751092265843569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (6257704313973560630880428464751486830444574404589969917371353241509436256155 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (4572322851967288055878419227088957566054393738340615297879852137289022271294138206625090554848683439 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (82741453288268652346225 : Int) * (1272150537823998549992415475210336348536198922109703774924684260292890637856 : Int) * (4572322851967288055878419227088957566054393738340615297879852137289022271294138206625090554848683439 : Int) = (21051916860202043883262998122594165466109329095244330897843223277429259931969952429215070240738720 : Int) * 3653354826751092265843569 * 6257704313973560630880428464751486830444574404589969917371353241509436256155 := rfl
  have hBridge23 : ((q11EdgeS003G024082F02LogY ^ 2) * q11EdgeS003G024082F02LogH2) = N3.frac (21051916860202043883262998122594165466109329095244330897843223277429259931969952429215070240738720) (4572322851967288055878419227088957566054393738340615297879852137289022271294138206625090554848683439) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (4572322851967288055878419227088957566054393738340615297879852137289022271294138206625090554848683439 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (4572322851967288055878419227088957566054393738340615297879852137289022271294138206625090554848683439 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 4572322851967288055878419227088957566054393738340615297879852137289022271294138206625090554848683439 + (21051916860202043883262998122594165466109329095244330897843223277429259931969952429215070240738720 : Int) * 3) * (4572322851967288055878419227088957566054393738340615297879852137289022271294138206625090554848683439 : Int) = (1545159534182631395842736073818913354150907241875449430191127269040436683696682687970911921856966533 : Int) * 3 * 4572322851967288055878419227088957566054393738340615297879852137289022271294138206625090554848683439 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS003G024082F02LogY ^ 2) * q11EdgeS003G024082F02LogH2)) = N3.frac (1545159534182631395842736073818913354150907241875449430191127269040436683696682687970911921856966533) (4572322851967288055878419227088957566054393738340615297879852137289022271294138206625090554848683439) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (4572322851967288055878419227088957566054393738340615297879852137289022271294138206625090554848683439 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (4572322851967288055878419227088957566054393738340615297879852137289022271294138206625090554848683439 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1545159534182631395842736073818913354150907241875449430191127269040436683696682687970911921856966533 : Int) * 4572322851967288055878419227088957566054393738340615297879852137289022271294138206625090554848683439 = (1545159534182631395842736073818913354150907241875449430191127269040436683696682687970911921856966533 : Int) * 4572322851967288055878419227088957566054393738340615297879852137289022271294138206625090554848683439 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS003G024082F02LogY ^ 2) * q11EdgeS003G024082F02LogH2)) = q11EdgeS003G024082F02LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G024082F02LogY ^ 2) 1 4 q11EdgeS003G024082F02LogH2 q11EdgeS003G024082F02LogH1 q11EdgeS003G024082F02LogH2_exact hBridge32
theorem q11EdgeS003G024082F02LogH0_exact : hsum (q11EdgeS003G024082F02LogY ^ 2) 0 6 = q11EdgeS003G024082F02LogH0 := by
  have hBridge1 : q11EdgeS003G024082F02LogY = N3.frac (-287648141465) (1911375114087) := rfl
  have hInt2 : (1911375114087 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1911375114087 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3653354826751092265843569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-287648141465 : Int) * (-287648141465 : Int) * (3653354826751092265843569 : Int) = (82741453288268652346225 : Int) * 1911375114087 * 1911375114087 := rfl
  have hBridge6 : (q11EdgeS003G024082F02LogY * q11EdgeS003G024082F02LogY) = N3.frac (82741453288268652346225) (3653354826751092265843569) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G024082F02LogY ^ 2) = (q11EdgeS003G024082F02LogY * q11EdgeS003G024082F02LogY) := pow_two q11EdgeS003G024082F02LogY
  have hBridge8 : (q11EdgeS003G024082F02LogY ^ 2) = N3.frac (82741453288268652346225) (3653354826751092265843569) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G024082F02LogH0 = N3.frac (16832166506119506889762214536503132371977881454548585723605201887869765903670848759574058886749320712792810513151600128841716) (16704317760699011744128020460244994735157129866223754681489794330967746417532632767667281726453857485112852004729648374953791) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G024082F02LogH1 = N3.frac (1545159534182631395842736073818913354150907241875449430191127269040436683696682687970911921856966533) (4572322851967288055878419227088957566054393738340615297879852137289022271294138206625090554848683439) := rfl
  have hInt19 : (3653354826751092265843569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (4572322851967288055878419227088957566054393738340615297879852137289022271294138206625090554848683439 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (16704317760699011744128020460244994735157129866223754681489794330967746417532632767667281726453857485112852004729648374953791 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (82741453288268652346225 : Int) * (1545159534182631395842736073818913354150907241875449430191127269040436683696682687970911921856966533 : Int) * (16704317760699011744128020460244994735157129866223754681489794330967746417532632767667281726453857485112852004729648374953791 : Int) = (127848745420495145634194076258137636820751588324831042115407556902019486138215991906777160295463227679958508421951753887925 : Int) * 3653354826751092265843569 * 4572322851967288055878419227088957566054393738340615297879852137289022271294138206625090554848683439 := rfl
  have hBridge23 : ((q11EdgeS003G024082F02LogY ^ 2) * q11EdgeS003G024082F02LogH1) = N3.frac (127848745420495145634194076258137636820751588324831042115407556902019486138215991906777160295463227679958508421951753887925) (16704317760699011744128020460244994735157129866223754681489794330967746417532632767667281726453857485112852004729648374953791) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (16704317760699011744128020460244994735157129866223754681489794330967746417532632767667281726453857485112852004729648374953791 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (16704317760699011744128020460244994735157129866223754681489794330967746417532632767667281726453857485112852004729648374953791 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 16704317760699011744128020460244994735157129866223754681489794330967746417532632767667281726453857485112852004729648374953791 + (127848745420495145634194076258137636820751588324831042115407556902019486138215991906777160295463227679958508421951753887925 : Int) * 1) * (16704317760699011744128020460244994735157129866223754681489794330967746417532632767667281726453857485112852004729648374953791 : Int) = (16832166506119506889762214536503132371977881454548585723605201887869765903670848759574058886749320712792810513151600128841716 : Int) * 1 * 16704317760699011744128020460244994735157129866223754681489794330967746417532632767667281726453857485112852004729648374953791 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS003G024082F02LogY ^ 2) * q11EdgeS003G024082F02LogH1)) = N3.frac (16832166506119506889762214536503132371977881454548585723605201887869765903670848759574058886749320712792810513151600128841716) (16704317760699011744128020460244994735157129866223754681489794330967746417532632767667281726453857485112852004729648374953791) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (16704317760699011744128020460244994735157129866223754681489794330967746417532632767667281726453857485112852004729648374953791 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (16704317760699011744128020460244994735157129866223754681489794330967746417532632767667281726453857485112852004729648374953791 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (16832166506119506889762214536503132371977881454548585723605201887869765903670848759574058886749320712792810513151600128841716 : Int) * 16704317760699011744128020460244994735157129866223754681489794330967746417532632767667281726453857485112852004729648374953791 = (16832166506119506889762214536503132371977881454548585723605201887869765903670848759574058886749320712792810513151600128841716 : Int) * 16704317760699011744128020460244994735157129866223754681489794330967746417532632767667281726453857485112852004729648374953791 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS003G024082F02LogY ^ 2) * q11EdgeS003G024082F02LogH1)) = q11EdgeS003G024082F02LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G024082F02LogY ^ 2) 0 5 q11EdgeS003G024082F02LogH1 q11EdgeS003G024082F02LogH0 q11EdgeS003G024082F02LogH1_exact hBridge32
theorem q11EdgeS003G024082F02LogP0_exact : (q11EdgeS003G024082F02LogY ^ 2) ^ (0 : Nat) = q11EdgeS003G024082F02LogP0 := by
  have hBridge1 : q11EdgeS003G024082F02LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS003G024082F02LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS003G024082F02LogP1_exact : (q11EdgeS003G024082F02LogY ^ 2) ^ (1 : Nat) = q11EdgeS003G024082F02LogP1 := by
  have hBridge1 : q11EdgeS003G024082F02LogP1 = N3.frac (82741453288268652346225) (3653354826751092265843569) := rfl
  have hBridge2 : q11EdgeS003G024082F02LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS003G024082F02LogY = N3.frac (-287648141465) (1911375114087) := rfl
  have hInt4 : (1911375114087 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1911375114087 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3653354826751092265843569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-287648141465 : Int) * (-287648141465 : Int) * (3653354826751092265843569 : Int) = (82741453288268652346225 : Int) * 1911375114087 * 1911375114087 := rfl
  have hBridge8 : (q11EdgeS003G024082F02LogY * q11EdgeS003G024082F02LogY) = N3.frac (82741453288268652346225) (3653354826751092265843569) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G024082F02LogY ^ 2) = (q11EdgeS003G024082F02LogY * q11EdgeS003G024082F02LogY) := pow_two q11EdgeS003G024082F02LogY
  have hBridge10 : (q11EdgeS003G024082F02LogY ^ 2) = N3.frac (82741453288268652346225) (3653354826751092265843569) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3653354826751092265843569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (3653354826751092265843569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (82741453288268652346225 : Int) * (3653354826751092265843569 : Int) = (82741453288268652346225 : Int) * 1 * 3653354826751092265843569 := rfl
  have hBridge15 : (q11EdgeS003G024082F02LogP0 * (q11EdgeS003G024082F02LogY ^ 2)) = N3.frac (82741453288268652346225) (3653354826751092265843569) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (3653354826751092265843569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (3653354826751092265843569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (82741453288268652346225 : Int) * 3653354826751092265843569 = (82741453288268652346225 : Int) * 3653354826751092265843569 := rfl
  have hBridge19 : (q11EdgeS003G024082F02LogP0 * (q11EdgeS003G024082F02LogY ^ 2)) = q11EdgeS003G024082F02LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G024082F02LogY ^ 2) 0 q11EdgeS003G024082F02LogP0 q11EdgeS003G024082F02LogP1 q11EdgeS003G024082F02LogP0_exact hBridge19
theorem q11EdgeS003G024082F02LogP2_exact : (q11EdgeS003G024082F02LogY ^ 2) ^ (2 : Nat) = q11EdgeS003G024082F02LogP2 := by
  have hBridge1 : q11EdgeS003G024082F02LogP2 = N3.frac (6846148092254743382055847055358732197271750625) (13347001490145503384945895126238014527499178657761) := rfl
  have hBridge2 : q11EdgeS003G024082F02LogP1 = N3.frac (82741453288268652346225) (3653354826751092265843569) := rfl
  have hBridge3 : q11EdgeS003G024082F02LogY = N3.frac (-287648141465) (1911375114087) := rfl
  have hInt4 : (1911375114087 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1911375114087 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3653354826751092265843569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-287648141465 : Int) * (-287648141465 : Int) * (3653354826751092265843569 : Int) = (82741453288268652346225 : Int) * 1911375114087 * 1911375114087 := rfl
  have hBridge8 : (q11EdgeS003G024082F02LogY * q11EdgeS003G024082F02LogY) = N3.frac (82741453288268652346225) (3653354826751092265843569) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G024082F02LogY ^ 2) = (q11EdgeS003G024082F02LogY * q11EdgeS003G024082F02LogY) := pow_two q11EdgeS003G024082F02LogY
  have hBridge10 : (q11EdgeS003G024082F02LogY ^ 2) = N3.frac (82741453288268652346225) (3653354826751092265843569) := hBridge9.trans hBridge8
  have hInt11 : (3653354826751092265843569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3653354826751092265843569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (13347001490145503384945895126238014527499178657761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (82741453288268652346225 : Int) * (82741453288268652346225 : Int) * (13347001490145503384945895126238014527499178657761 : Int) = (6846148092254743382055847055358732197271750625 : Int) * 3653354826751092265843569 * 3653354826751092265843569 := rfl
  have hBridge15 : (q11EdgeS003G024082F02LogP1 * (q11EdgeS003G024082F02LogY ^ 2)) = N3.frac (6846148092254743382055847055358732197271750625) (13347001490145503384945895126238014527499178657761) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (13347001490145503384945895126238014527499178657761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (13347001490145503384945895126238014527499178657761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (6846148092254743382055847055358732197271750625 : Int) * 13347001490145503384945895126238014527499178657761 = (6846148092254743382055847055358732197271750625 : Int) * 13347001490145503384945895126238014527499178657761 := rfl
  have hBridge19 : (q11EdgeS003G024082F02LogP1 * (q11EdgeS003G024082F02LogY ^ 2)) = q11EdgeS003G024082F02LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G024082F02LogY ^ 2) 1 q11EdgeS003G024082F02LogP1 q11EdgeS003G024082F02LogP2 q11EdgeS003G024082F02LogP1_exact hBridge19
theorem q11EdgeS003G024082F02LogP3_exact : (q11EdgeS003G024082F02LogY ^ 2) ^ (3 : Nat) = q11EdgeS003G024082F02LogP3 := by
  have hBridge1 : q11EdgeS003G024082F02LogP3 = N3.frac (566460242579865397890389051098211485058864036244260810349319360140625) (48761332316677095825042299725336261016451229126675090265231323959813789009) := rfl
  have hBridge2 : q11EdgeS003G024082F02LogP2 = N3.frac (6846148092254743382055847055358732197271750625) (13347001490145503384945895126238014527499178657761) := rfl
  have hBridge3 : q11EdgeS003G024082F02LogY = N3.frac (-287648141465) (1911375114087) := rfl
  have hInt4 : (1911375114087 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1911375114087 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3653354826751092265843569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-287648141465 : Int) * (-287648141465 : Int) * (3653354826751092265843569 : Int) = (82741453288268652346225 : Int) * 1911375114087 * 1911375114087 := rfl
  have hBridge8 : (q11EdgeS003G024082F02LogY * q11EdgeS003G024082F02LogY) = N3.frac (82741453288268652346225) (3653354826751092265843569) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G024082F02LogY ^ 2) = (q11EdgeS003G024082F02LogY * q11EdgeS003G024082F02LogY) := pow_two q11EdgeS003G024082F02LogY
  have hBridge10 : (q11EdgeS003G024082F02LogY ^ 2) = N3.frac (82741453288268652346225) (3653354826751092265843569) := hBridge9.trans hBridge8
  have hInt11 : (13347001490145503384945895126238014527499178657761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3653354826751092265843569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (48761332316677095825042299725336261016451229126675090265231323959813789009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (6846148092254743382055847055358732197271750625 : Int) * (82741453288268652346225 : Int) * (48761332316677095825042299725336261016451229126675090265231323959813789009 : Int) = (566460242579865397890389051098211485058864036244260810349319360140625 : Int) * 13347001490145503384945895126238014527499178657761 * 3653354826751092265843569 := rfl
  have hBridge15 : (q11EdgeS003G024082F02LogP2 * (q11EdgeS003G024082F02LogY ^ 2)) = N3.frac (566460242579865397890389051098211485058864036244260810349319360140625) (48761332316677095825042299725336261016451229126675090265231323959813789009) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (48761332316677095825042299725336261016451229126675090265231323959813789009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (48761332316677095825042299725336261016451229126675090265231323959813789009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (566460242579865397890389051098211485058864036244260810349319360140625 : Int) * 48761332316677095825042299725336261016451229126675090265231323959813789009 = (566460242579865397890389051098211485058864036244260810349319360140625 : Int) * 48761332316677095825042299725336261016451229126675090265231323959813789009 := rfl
  have hBridge19 : (q11EdgeS003G024082F02LogP2 * (q11EdgeS003G024082F02LogY ^ 2)) = q11EdgeS003G024082F02LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G024082F02LogY ^ 2) 2 q11EdgeS003G024082F02LogP2 q11EdgeS003G024082F02LogP3 q11EdgeS003G024082F02LogP2_exact hBridge19
theorem q11EdgeS003G024082F02LogP4_exact : (q11EdgeS003G024082F02LogY ^ 2) ^ (4 : Nat) = q11EdgeS003G024082F02LogP4 := by
  have hBridge1 : q11EdgeS003G024082F02LogP4 = N3.frac (46869743701083262302087422901677256875298694513609950153177528903560736956558594652187890625) (178142448777946287891366982873595749326794561234049946670643589764507361219252137920458073565533121) := rfl
  have hBridge2 : q11EdgeS003G024082F02LogP3 = N3.frac (566460242579865397890389051098211485058864036244260810349319360140625) (48761332316677095825042299725336261016451229126675090265231323959813789009) := rfl
  have hBridge3 : q11EdgeS003G024082F02LogY = N3.frac (-287648141465) (1911375114087) := rfl
  have hInt4 : (1911375114087 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1911375114087 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3653354826751092265843569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-287648141465 : Int) * (-287648141465 : Int) * (3653354826751092265843569 : Int) = (82741453288268652346225 : Int) * 1911375114087 * 1911375114087 := rfl
  have hBridge8 : (q11EdgeS003G024082F02LogY * q11EdgeS003G024082F02LogY) = N3.frac (82741453288268652346225) (3653354826751092265843569) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G024082F02LogY ^ 2) = (q11EdgeS003G024082F02LogY * q11EdgeS003G024082F02LogY) := pow_two q11EdgeS003G024082F02LogY
  have hBridge10 : (q11EdgeS003G024082F02LogY ^ 2) = N3.frac (82741453288268652346225) (3653354826751092265843569) := hBridge9.trans hBridge8
  have hInt11 : (48761332316677095825042299725336261016451229126675090265231323959813789009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3653354826751092265843569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (178142448777946287891366982873595749326794561234049946670643589764507361219252137920458073565533121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (566460242579865397890389051098211485058864036244260810349319360140625 : Int) * (82741453288268652346225 : Int) * (178142448777946287891366982873595749326794561234049946670643589764507361219252137920458073565533121 : Int) = (46869743701083262302087422901677256875298694513609950153177528903560736956558594652187890625 : Int) * 48761332316677095825042299725336261016451229126675090265231323959813789009 * 3653354826751092265843569 := rfl
  have hBridge15 : (q11EdgeS003G024082F02LogP3 * (q11EdgeS003G024082F02LogY ^ 2)) = N3.frac (46869743701083262302087422901677256875298694513609950153177528903560736956558594652187890625) (178142448777946287891366982873595749326794561234049946670643589764507361219252137920458073565533121) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (178142448777946287891366982873595749326794561234049946670643589764507361219252137920458073565533121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (178142448777946287891366982873595749326794561234049946670643589764507361219252137920458073565533121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (46869743701083262302087422901677256875298694513609950153177528903560736956558594652187890625 : Int) * 178142448777946287891366982873595749326794561234049946670643589764507361219252137920458073565533121 = (46869743701083262302087422901677256875298694513609950153177528903560736956558594652187890625 : Int) * 178142448777946287891366982873595749326794561234049946670643589764507361219252137920458073565533121 := rfl
  have hBridge19 : (q11EdgeS003G024082F02LogP3 * (q11EdgeS003G024082F02LogY ^ 2)) = q11EdgeS003G024082F02LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G024082F02LogY ^ 2) 3 q11EdgeS003G024082F02LogP3 q11EdgeS003G024082F02LogP4 q11EdgeS003G024082F02LogP3_exact hBridge19
theorem q11EdgeS003G024082F02LogP5_exact : (q11EdgeS003G024082F02LogY ^ 2) ^ (5 : Nat) = q11EdgeS003G024082F02LogP5 := by
  have hBridge1 : q11EdgeS003G024082F02LogP5 = N3.frac (3878070709076304649379078280402963047477103165692510577379907800848397015040837588389100491502689639645939931640625) (650817575092169288732260537412142652019108955826899533045056921985756353929842835103920067264436005913487740444012274348849) := rfl
  have hBridge2 : q11EdgeS003G024082F02LogP4 = N3.frac (46869743701083262302087422901677256875298694513609950153177528903560736956558594652187890625) (178142448777946287891366982873595749326794561234049946670643589764507361219252137920458073565533121) := rfl
  have hBridge3 : q11EdgeS003G024082F02LogY = N3.frac (-287648141465) (1911375114087) := rfl
  have hInt4 : (1911375114087 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1911375114087 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3653354826751092265843569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-287648141465 : Int) * (-287648141465 : Int) * (3653354826751092265843569 : Int) = (82741453288268652346225 : Int) * 1911375114087 * 1911375114087 := rfl
  have hBridge8 : (q11EdgeS003G024082F02LogY * q11EdgeS003G024082F02LogY) = N3.frac (82741453288268652346225) (3653354826751092265843569) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G024082F02LogY ^ 2) = (q11EdgeS003G024082F02LogY * q11EdgeS003G024082F02LogY) := pow_two q11EdgeS003G024082F02LogY
  have hBridge10 : (q11EdgeS003G024082F02LogY ^ 2) = N3.frac (82741453288268652346225) (3653354826751092265843569) := hBridge9.trans hBridge8
  have hInt11 : (178142448777946287891366982873595749326794561234049946670643589764507361219252137920458073565533121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3653354826751092265843569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (650817575092169288732260537412142652019108955826899533045056921985756353929842835103920067264436005913487740444012274348849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (46869743701083262302087422901677256875298694513609950153177528903560736956558594652187890625 : Int) * (82741453288268652346225 : Int) * (650817575092169288732260537412142652019108955826899533045056921985756353929842835103920067264436005913487740444012274348849 : Int) = (3878070709076304649379078280402963047477103165692510577379907800848397015040837588389100491502689639645939931640625 : Int) * 178142448777946287891366982873595749326794561234049946670643589764507361219252137920458073565533121 * 3653354826751092265843569 := rfl
  have hBridge15 : (q11EdgeS003G024082F02LogP4 * (q11EdgeS003G024082F02LogY ^ 2)) = N3.frac (3878070709076304649379078280402963047477103165692510577379907800848397015040837588389100491502689639645939931640625) (650817575092169288732260537412142652019108955826899533045056921985756353929842835103920067264436005913487740444012274348849) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (650817575092169288732260537412142652019108955826899533045056921985756353929842835103920067264436005913487740444012274348849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (650817575092169288732260537412142652019108955826899533045056921985756353929842835103920067264436005913487740444012274348849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (3878070709076304649379078280402963047477103165692510577379907800848397015040837588389100491502689639645939931640625 : Int) * 650817575092169288732260537412142652019108955826899533045056921985756353929842835103920067264436005913487740444012274348849 = (3878070709076304649379078280402963047477103165692510577379907800848397015040837588389100491502689639645939931640625 : Int) * 650817575092169288732260537412142652019108955826899533045056921985756353929842835103920067264436005913487740444012274348849 := rfl
  have hBridge19 : (q11EdgeS003G024082F02LogP4 * (q11EdgeS003G024082F02LogY ^ 2)) = q11EdgeS003G024082F02LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G024082F02LogY ^ 2) 4 q11EdgeS003G024082F02LogP4 q11EdgeS003G024082F02LogP5 q11EdgeS003G024082F02LogP4_exact hBridge19
theorem q11EdgeS003G024082F02LogP6_exact : (q11EdgeS003G024082F02LogY ^ 2) ^ (6 : Nat) = q11EdgeS003G024082F02LogP6 := by
  have hBridge1 : q11EdgeS003G024082F02LogP6 = N3.frac (320877206423639951569076022389065698179075052294850487942155218627168190033552198635712337118317538410385589960285568181555670019775390625) (2377667529297418112925786002084283609096038100282387363402223822341564441669251047282338397099240324638581315894275543387863726242367385813169202081) := rfl
  have hBridge2 : q11EdgeS003G024082F02LogP5 = N3.frac (3878070709076304649379078280402963047477103165692510577379907800848397015040837588389100491502689639645939931640625) (650817575092169288732260537412142652019108955826899533045056921985756353929842835103920067264436005913487740444012274348849) := rfl
  have hBridge3 : q11EdgeS003G024082F02LogY = N3.frac (-287648141465) (1911375114087) := rfl
  have hInt4 : (1911375114087 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1911375114087 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3653354826751092265843569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-287648141465 : Int) * (-287648141465 : Int) * (3653354826751092265843569 : Int) = (82741453288268652346225 : Int) * 1911375114087 * 1911375114087 := rfl
  have hBridge8 : (q11EdgeS003G024082F02LogY * q11EdgeS003G024082F02LogY) = N3.frac (82741453288268652346225) (3653354826751092265843569) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G024082F02LogY ^ 2) = (q11EdgeS003G024082F02LogY * q11EdgeS003G024082F02LogY) := pow_two q11EdgeS003G024082F02LogY
  have hBridge10 : (q11EdgeS003G024082F02LogY ^ 2) = N3.frac (82741453288268652346225) (3653354826751092265843569) := hBridge9.trans hBridge8
  have hInt11 : (650817575092169288732260537412142652019108955826899533045056921985756353929842835103920067264436005913487740444012274348849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3653354826751092265843569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2377667529297418112925786002084283609096038100282387363402223822341564441669251047282338397099240324638581315894275543387863726242367385813169202081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3878070709076304649379078280402963047477103165692510577379907800848397015040837588389100491502689639645939931640625 : Int) * (82741453288268652346225 : Int) * (2377667529297418112925786002084283609096038100282387363402223822341564441669251047282338397099240324638581315894275543387863726242367385813169202081 : Int) = (320877206423639951569076022389065698179075052294850487942155218627168190033552198635712337118317538410385589960285568181555670019775390625 : Int) * 650817575092169288732260537412142652019108955826899533045056921985756353929842835103920067264436005913487740444012274348849 * 3653354826751092265843569 := rfl
  have hBridge15 : (q11EdgeS003G024082F02LogP5 * (q11EdgeS003G024082F02LogY ^ 2)) = N3.frac (320877206423639951569076022389065698179075052294850487942155218627168190033552198635712337118317538410385589960285568181555670019775390625) (2377667529297418112925786002084283609096038100282387363402223822341564441669251047282338397099240324638581315894275543387863726242367385813169202081) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (2377667529297418112925786002084283609096038100282387363402223822341564441669251047282338397099240324638581315894275543387863726242367385813169202081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2377667529297418112925786002084283609096038100282387363402223822341564441669251047282338397099240324638581315894275543387863726242367385813169202081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (320877206423639951569076022389065698179075052294850487942155218627168190033552198635712337118317538410385589960285568181555670019775390625 : Int) * 2377667529297418112925786002084283609096038100282387363402223822341564441669251047282338397099240324638581315894275543387863726242367385813169202081 = (320877206423639951569076022389065698179075052294850487942155218627168190033552198635712337118317538410385589960285568181555670019775390625 : Int) * 2377667529297418112925786002084283609096038100282387363402223822341564441669251047282338397099240324638581315894275543387863726242367385813169202081 := rfl
  have hBridge19 : (q11EdgeS003G024082F02LogP5 * (q11EdgeS003G024082F02LogY ^ 2)) = q11EdgeS003G024082F02LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G024082F02LogY ^ 2) 5 q11EdgeS003G024082F02LogP5 q11EdgeS003G024082F02LogP6 q11EdgeS003G024082F02LogP5_exact hBridge19
def q11EdgeS003G024082F02LogPositive : QI := ⟨((1738573472097 : Rat) / 549755813888), ((108660842009 : Rat) / 34359738368)⟩
theorem q11EdgeS003G024082F02LogPositive_exact : logPos q11EdgeS003G024082F02LogArgument q11EdgeS003G024082F02LogK = q11EdgeS003G024082F02LogPositive := by
  refine q11LogPos082_exact q11EdgeS003G024082F02LogArgument q11EdgeS003G024082F02LogK q11EdgeS003G024082F02LogDown q11EdgeS003G024082F02LogUp q11EdgeS003G024082F02LogY q11EdgeS003G024082F02LogH0 q11EdgeS003G024082F02LogP6 q11EdgeS003G024082F02LogPositive
    q11EdgeS003G024082F02LogDown_exact q11EdgeS003G024082F02LogUp_exact q11EdgeS003G024082F02LogY_exact q11EdgeS003G024082F02LogH0_exact q11EdgeS003G024082F02LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G024082F02LogDown = N3.frac (811863486311) (1099511627776) := rfl
  have hBridge5 : q11EdgeS003G024082F02LogUp = N3.frac (101482935789) (137438953472) := rfl
  have hBridge6 : q11EdgeS003G024082F02LogY = N3.frac (-287648141465) (1911375114087) := rfl
  have hBridge7 : q11EdgeS003G024082F02LogH0 = N3.frac (16832166506119506889762214536503132371977881454548585723605201887869765903670848759574058886749320712792810513151600128841716) (16704317760699011744128020460244994735157129866223754681489794330967746417532632767667281726453857485112852004729648374953791) := rfl
  have hBridge8 : q11EdgeS003G024082F02LogP6 = N3.frac (320877206423639951569076022389065698179075052294850487942155218627168190033552198635712337118317538410385589960285568181555670019775390625) (2377667529297418112925786002084283609096038100282387363402223822341564441669251047282338397099240324638581315894275543387863726242367385813169202081) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt11 : (0 : Int) * 1099511627776 < (811863486311 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 811863486310 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS003G024082F02LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1911375114087 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1911375114086 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-287648141465 : Int) * 1 < (0 : Int) * 1911375114087 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 287648141464 rfl
  have hBridge16 : q11EdgeS003G024082F02LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS003G024082F02LogY) = N3.frac (287648141465) (1911375114087) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-287648141465) (1911375114087))
  have hInt18 : (1911375114087 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (16704317760699011744128020460244994735157129866223754681489794330967746417532632767667281726453857485112852004729648374953791 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (31928217265601573937300847959534247059881673447924904152202055986479642145928721493345525174757912176548816404610078326268696425978153817 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-287648141465 : Int) * (16832166506119506889762214536503132371977881454548585723605201887869765903670848759574058886749320712792810513151600128841716 : Int) * (31928217265601573937300847959534247059881673447924904152202055986479642145928721493345525174757912176548816404610078326268696425978153817 : Int) = (-4841741412314698706022363647207732426950314646488991553939268502451847490155545866790578663799909018386080993721970716852174150561353940 : Int) * 1911375114087 * 16704317760699011744128020460244994735157129866223754681489794330967746417532632767667281726453857485112852004729648374953791 := rfl
  have hBridge22 : (q11EdgeS003G024082F02LogY * q11EdgeS003G024082F02LogH0) = N3.frac (-4841741412314698706022363647207732426950314646488991553939268502451847490155545866790578663799909018386080993721970716852174150561353940) (31928217265601573937300847959534247059881673447924904152202055986479642145928721493345525174757912176548816404610078326268696425978153817) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (31928217265601573937300847959534247059881673447924904152202055986479642145928721493345525174757912176548816404610078326268696425978153817 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (31928217265601573937300847959534247059881673447924904152202055986479642145928721493345525174757912176548816404610078326268696425978153817 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-4841741412314698706022363647207732426950314646488991553939268502451847490155545866790578663799909018386080993721970716852174150561353940 : Int) * (31928217265601573937300847959534247059881673447924904152202055986479642145928721493345525174757912176548816404610078326268696425978153817 : Int) = (-9683482824629397412044727294415464853900629292977983107878537004903694980311091733581157327599818036772161987443941433704348301122707880 : Int) * 1 * 31928217265601573937300847959534247059881673447924904152202055986479642145928721493345525174757912176548816404610078326268696425978153817 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS003G024082F02LogY * q11EdgeS003G024082F02LogH0)) = N3.frac (-9683482824629397412044727294415464853900629292977983107878537004903694980311091733581157327599818036772161987443941433704348301122707880) (31928217265601573937300847959534247059881673447924904152202055986479642145928721493345525174757912176548816404610078326268696425978153817) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (1911375114087 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (2377667529297418112925786002084283609096038100282387363402223822341564441669251047282338397099240324638581315894275543387863726242367385813169202081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (4544614545071807960548064469097995203125603934866946893639652686897616954177627177219123785055701185367099279709247503173191948237713897871614228894606132815047 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (287648141465 : Int) * (320877206423639951569076022389065698179075052294850487942155218627168190033552198635712337118317538410385589960285568181555670019775390625 : Int) * (4544614545071807960548064469097995203125603934866946893639652686897616954177627177219123785055701185367099279709247503173191948237713897871614228894606132815047 : Int) = (92299732066241191509167328407509477218993573545361426046609341064655678619119225929627162348455573731461165406093706848086028173621210910025634765625 : Int) * 1911375114087 * 2377667529297418112925786002084283609096038100282387363402223822341564441669251047282338397099240324638581315894275543387863726242367385813169202081 := rfl
  have hBridge32 : ((-q11EdgeS003G024082F02LogY) * q11EdgeS003G024082F02LogP6) = N3.frac (92299732066241191509167328407509477218993573545361426046609341064655678619119225929627162348455573731461165406093706848086028173621210910025634765625) (4544614545071807960548064469097995203125603934866946893639652686897616954177627177219123785055701185367099279709247503173191948237713897871614228894606132815047) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (1911375114087 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1911375114087 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (3653354826751092265843569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-287648141465 : Int) * (-287648141465 : Int) * (3653354826751092265843569 : Int) = (82741453288268652346225 : Int) * 1911375114087 * 1911375114087 := rfl
  have hBridge37 : (q11EdgeS003G024082F02LogY * q11EdgeS003G024082F02LogY) = N3.frac (82741453288268652346225) (3653354826751092265843569) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS003G024082F02LogY ^ 2) = (q11EdgeS003G024082F02LogY * q11EdgeS003G024082F02LogY) := pow_two q11EdgeS003G024082F02LogY
  have hBridge39 : (q11EdgeS003G024082F02LogY ^ 2) = N3.frac (82741453288268652346225) (3653354826751092265843569) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (3653354826751092265843569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (3653354826751092265843569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 3653354826751092265843569 - (82741453288268652346225 : Int) * 1) * (3653354826751092265843569 : Int) = (3570613373462823613497344 : Int) * 1 * 3653354826751092265843569 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS003G024082F02LogY ^ 2)) = N3.frac (3570613373462823613497344) (3653354826751092265843569) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (4544614545071807960548064469097995203125603934866946893639652686897616954177627177219123785055701185367099279709247503173191948237713897871614228894606132815047 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (3653354826751092265843569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (4441687775040919701731247257316012019962378154280078411415601986822254743904067932353153167434200080634873676416532753576932422194258427607884526166312717647872 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (3570613373462823613497344 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (92299732066241191509167328407509477218993573545361426046609341064655678619119225929627162348455573731461165406093706848086028173621210910025634765625 : Int) * 3653354826751092265843569 * (4441687775040919701731247257316012019962378154280078411415601986822254743904067932353153167434200080634873676416532753576932422194258427607884526166312717647872 : Int) = (92299732066241191509167328407509477218993573545361426046609341064655678619119225929627162348455573731461165406093706848086028173621210910025634765625 : Int) * 4544614545071807960548064469097995203125603934866946893639652686897616954177627177219123785055701185367099279709247503173191948237713897871614228894606132815047 * (3570613373462823613497344 : Int) := rfl
  have hBridge50 : (((-q11EdgeS003G024082F02LogY) * q11EdgeS003G024082F02LogP6) / ((1 : Rat) - (q11EdgeS003G024082F02LogY ^ 2))) = N3.frac (92299732066241191509167328407509477218993573545361426046609341064655678619119225929627162348455573731461165406093706848086028173621210910025634765625) (4441687775040919701731247257316012019962378154280078411415601986822254743904067932353153167434200080634873676416532753576932422194258427607884526166312717647872) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (4441687775040919701731247257316012019962378154280078411415601986822254743904067932353153167434200080634873676416532753576932422194258427607884526166312717647872 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (2220843887520459850865623628658006009981189077140039205707800993411127371952033966176576583717100040317436838208266376788466211097129213803942263083156358823936 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (92299732066241191509167328407509477218993573545361426046609341064655678619119225929627162348455573731461165406093706848086028173621210910025634765625 : Int) * (2220843887520459850865623628658006009981189077140039205707800993411127371952033966176576583717100040317436838208266376788466211097129213803942263083156358823936 : Int) = (92299732066241191509167328407509477218993573545361426046609341064655678619119225929627162348455573731461165406093706848086028173621210910025634765625 : Int) * 1 * 4441687775040919701731247257316012019962378154280078411415601986822254743904067932353153167434200080634873676416532753576932422194258427607884526166312717647872 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS003G024082F02LogY) * q11EdgeS003G024082F02LogP6) / ((1 : Rat) - (q11EdgeS003G024082F02LogY ^ 2)))) = N3.frac (92299732066241191509167328407509477218993573545361426046609341064655678619119225929627162348455573731461165406093706848086028173621210910025634765625) (2220843887520459850865623628658006009981189077140039205707800993411127371952033966176576583717100040317436838208266376788466211097129213803942263083156358823936) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hBridge61 : (q11EdgeS003G024082F02LogK : Rat) = (5 : Rat) := by simp only [q11EdgeS003G024082F02LogK, Int.cast_ofNat]
  have hBridge62 : (q11EdgeS003G024082F02LogK : Rat) = N3.frac (5) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (5 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS003G024082F02LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((101482935789 : Int) * 1099511627776 - (811863486311 : Int) * 137438953472) * (1099511627776 : Int) = (1 : Int) * 137438953472 * 1099511627776 := rfl
  have hBridge71 : (q11EdgeS003G024082F02LogUp - q11EdgeS003G024082F02LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (811863486311 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (811863486311 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 1099511627776 * (811863486311 : Int) = (1 : Int) * 1099511627776 * (811863486311 : Int) := rfl
  have hBridge77 : ((q11EdgeS003G024082F02LogUp - q11EdgeS003G024082F02LogDown) / q11EdgeS003G024082F02LogDown) = N3.frac (1) (811863486311) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (31928217265601573937300847959534247059881673447924904152202055986479642145928721493345525174757912176548816404610078326268696425978153817 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (2220843887520459850865623628658006009981189077140039205707800993411127371952033966176576583717100040317436838208266376788466211097129213803942263083156358823936 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (171004979339075408516653019406666462768551558939783018839500676492656807640306615395596396946216703104442636542036511012711898254478949462903554257403039629443072 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-9683482824629397412044727294415464853900629292977983107878537004903694980311091733581157327599818036772161987443941433704348301122707880 : Int) * 2220843887520459850865623628658006009981189077140039205707800993411127371952033966176576583717100040317436838208266376788466211097129213803942263083156358823936 - (92299732066241191509167328407509477218993573545361426046609341064655678619119225929627162348455573731461165406093706848086028173621210910025634765625 : Int) * 31928217265601573937300847959534247059881673447924904152202055986479642145928721493345525174757912176548816404610078326268696425978153817) * (171004979339075408516653019406666462768551558939783018839500676492656807640306615395596396946216703104442636542036511012711898254478949462903554257403039629443072 : Int) = (-51863959920086006389869981340854644971147426523202444399303729009457902011548825923910680623296026317870049464845796948585243496846630769229970628330087578759205 : Int) * 31928217265601573937300847959534247059881673447924904152202055986479642145928721493345525174757912176548816404610078326268696425978153817 * 2220843887520459850865623628658006009981189077140039205707800993411127371952033966176576583717100040317436838208266376788466211097129213803942263083156358823936 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS003G024082F02LogY * q11EdgeS003G024082F02LogH0)) - ((2 : Rat) * (((-q11EdgeS003G024082F02LogY) * q11EdgeS003G024082F02LogP6) / ((1 : Rat) - (q11EdgeS003G024082F02LogY ^ 2))))) = N3.frac (-51863959920086006389869981340854644971147426523202444399303729009457902011548825923910680623296026317870049464845796948585243496846630769229970628330087578759205) (171004979339075408516653019406666462768551558939783018839500676492656807640306615395596396946216703104442636542036511012711898254478949462903554257403039629443072) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (5 : Int) * (693147180559945309417 : Int) * (200000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS003G024082F02LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (171004979339075408516653019406666462768551558939783018839500676492656807640306615395596396946216703104442636542036511012711898254478949462903554257403039629443072 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (16308305677325764514603902760187765385489612478235532649946277283921890987425481357154502577420873938030494360164309598227681947181601473131518769970230067200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-51863959920086006389869981340854644971147426523202444399303729009457902011548825923910680623296026317870049464845796948585243496846630769229970628330087578759205 : Int) * 200000000000000000000 + (693147180559945309417 : Int) * 171004979339075408516653019406666462768551558939783018839500676492656807640306615395596396946216703104442636542036511012711898254478949462903554257403039629443072) * (16308305677325764514603902760187765385489612478235532649946277283921890987425481357154502577420873938030494360164309598227681947181601473131518769970230067200000000000000000000 : Int) = (51574147847449597363738202549265935336713876107467371734657543025976335087696435019761575811009766821607263004903391009159590155836950265936735478853478516919833190689932810987 : Int) * 171004979339075408516653019406666462768551558939783018839500676492656807640306615395596396946216703104442636542036511012711898254478949462903554257403039629443072 * 200000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS003G024082F02LogY * q11EdgeS003G024082F02LogH0)) - ((2 : Rat) * (((-q11EdgeS003G024082F02LogY) * q11EdgeS003G024082F02LogP6) / ((1 : Rat) - (q11EdgeS003G024082F02LogY ^ 2))))) + ((q11EdgeS003G024082F02LogK : Rat) * L2.lo)) = N3.frac (51574147847449597363738202549265935336713876107467371734657543025976335087696435019761575811009766821607263004903391009159590155836950265936735478853478516919833190689932810987) (16308305677325764514603902760187765385489612478235532649946277283921890987425481357154502577420873938030494360164309598227681947181601473131518769970230067200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (31928217265601573937300847959534247059881673447924904152202055986479642145928721493345525174757912176548816404610078326268696425978153817 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (2220843887520459850865623628658006009981189077140039205707800993411127371952033966176576583717100040317436838208266376788466211097129213803942263083156358823936 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (171004979339075408516653019406666462768551558939783018839500676492656807640306615395596396946216703104442636542036511012711898254478949462903554257403039629443072 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-9683482824629397412044727294415464853900629292977983107878537004903694980311091733581157327599818036772161987443941433704348301122707880 : Int) * 2220843887520459850865623628658006009981189077140039205707800993411127371952033966176576583717100040317436838208266376788466211097129213803942263083156358823936 + (92299732066241191509167328407509477218993573545361426046609341064655678619119225929627162348455573731461165406093706848086028173621210910025634765625 : Int) * 31928217265601573937300847959534247059881673447924904152202055986479642145928721493345525174757912176548816404610078326268696425978153817) * (171004979339075408516653019406666462768551558939783018839500676492656807640306615395596396946216703104442636542036511012711898254478949462903554257403039629443072 : Int) = (-51863959905871847651668837848442876396390967031477434073318069398280063487591851416566319830133443316207891110200777476046812642241382430492304148186139824852955 : Int) * 31928217265601573937300847959534247059881673447924904152202055986479642145928721493345525174757912176548816404610078326268696425978153817 * 2220843887520459850865623628658006009981189077140039205707800993411127371952033966176576583717100040317436838208266376788466211097129213803942263083156358823936 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS003G024082F02LogY * q11EdgeS003G024082F02LogH0)) + ((2 : Rat) * (((-q11EdgeS003G024082F02LogY) * q11EdgeS003G024082F02LogP6) / ((1 : Rat) - (q11EdgeS003G024082F02LogY ^ 2))))) = N3.frac (-51863959905871847651668837848442876396390967031477434073318069398280063487591851416566319830133443316207891110200777476046812642241382430492304148186139824852955) (171004979339075408516653019406666462768551558939783018839500676492656807640306615395596396946216703104442636542036511012711898254478949462903554257403039629443072) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (171004979339075408516653019406666462768551558939783018839500676492656807640306615395596396946216703104442636542036511012711898254478949462903554257403039629443072 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (811863486311 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (171004979339075408516653019406666462768551558939783018839500676492656807640306615395596396946216703104442636542036511012711898254478949462903554257403039629443072 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-51863959905871847651668837848442876396390967031477434073318069398280063487591851416566319830133443316207891110200777476046812642241382430492304148186139824852955 : Int) * 811863486311 + (1 : Int) * 171004979339075408516653019406666462768551558939783018839500676492656807640306615395596396946216703104442636542036511012711898254478949462903554257403039629443072) * (171004979339075408516653019406666462768551558939783018839500676492656807640306615395596396946216703104442636542036511012711898254478949462903554257403039629443072 : Int) = (-51863959905661214974842713602692860760168091502495659827805996659877284704596562715863783456330929940586469156896942834733058647934839118326219147808069959127003 : Int) * 171004979339075408516653019406666462768551558939783018839500676492656807640306615395596396946216703104442636542036511012711898254478949462903554257403039629443072 * 811863486311 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS003G024082F02LogY * q11EdgeS003G024082F02LogH0)) + ((2 : Rat) * (((-q11EdgeS003G024082F02LogY) * q11EdgeS003G024082F02LogP6) / ((1 : Rat) - (q11EdgeS003G024082F02LogY ^ 2))))) + ((q11EdgeS003G024082F02LogUp - q11EdgeS003G024082F02LogDown) / q11EdgeS003G024082F02LogDown)) = N3.frac (-51863959905661214974842713602692860760168091502495659827805996659877284704596562715863783456330929940586469156896942834733058647934839118326219147808069959127003) (171004979339075408516653019406666462768551558939783018839500676492656807640306615395596396946216703104442636542036511012711898254478949462903554257403039629443072) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (5 : Int) * (693147180559945309418 : Int) * (100000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS003G024082F02LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (171004979339075408516653019406666462768551558939783018839500676492656807640306615395596396946216703104442636542036511012711898254478949462903554257403039629443072 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (16308305677325764514603902760187765385489612478235532649946277283921890987425481357154502577420873938030494360164309598227681947181601473131518769970230067200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-51863959905661214974842713602692860760168091502495659827805996659877284704596562715863783456330929940586469156896942834733058647934839118326219147808069959127003 : Int) * 100000000000000000000 + (346573590279972654709 : Int) * 171004979339075408516653019406666462768551558939783018839500676492656807640306615395596396946216703104442636542036511012711898254478949462903554257403039629443072) * (16308305677325764514603902760187765385489612478235532649946277283921890987425481357154502577420873938030494360164309598227681947181601473131518769970230067200000000000000000000 : Int) = (51574147848825252673022631397042077576624249806440084908079449510988344937354425150234729993936577034148992196939060109861341677102168448115930021909433675815966591729725367573 : Int) * 171004979339075408516653019406666462768551558939783018839500676492656807640306615395596396946216703104442636542036511012711898254478949462903554257403039629443072 * 100000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS003G024082F02LogY * q11EdgeS003G024082F02LogH0)) + ((2 : Rat) * (((-q11EdgeS003G024082F02LogY) * q11EdgeS003G024082F02LogP6) / ((1 : Rat) - (q11EdgeS003G024082F02LogY ^ 2))))) + ((q11EdgeS003G024082F02LogUp - q11EdgeS003G024082F02LogDown) / q11EdgeS003G024082F02LogDown)) + ((q11EdgeS003G024082F02LogK : Rat) * L2.hi)) = N3.frac (51574147848825252673022631397042077576624249806440084908079449510988344937354425150234729993936577034148992196939060109861341677102168448115930021909433675815966591729725367573) (16308305677325764514603902760187765385489612478235532649946277283921890987425481357154502577420873938030494360164309598227681947181601473131518769970230067200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (16308305677325764514603902760187765385489612478235532649946277283921890987425481357154502577420873938030494360164309598227681947181601473131518769970230067200000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (3477146944194 : Int) * 16308305677325764514603902760187765385489612478235532649946277283921890987425481357154502577420873938030494360164309598227681947181601473131518769970230067200000000000000000000 ≤ (51574147847449597363738202549265935336713876107467371734657543025976335087696435019761575811009766821607263004903391009159590155836950265936735478853478516919833190689932810987 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 14449851699787272366570984156818116461910918031194730352795469219429198410966391175087344807971167872992154884136137102665421469266824921579899822752879357079833504387707174912 rfl
  have hInt115 : (51574147847449597363738202549265935336713876107467371734657543025976335087696435019761575811009766821607263004903391009159590155836950265936735478853478516919833190689932810987 : Int) * 1099511627776 < ((3477146944194 : Int)+1) * 16308305677325764514603902760187765385489612478235532649946277283921890987425481357154502577420873938030494360164309598227681947181601473131518769970230067200000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1858453977538492148032918603369648923578694447040802297150808064492692576459090182067157769449706065038339476028172495562260477914776551551618947217350710120166495612292825087 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS003G024082F02LogY * q11EdgeS003G024082F02LogH0)) - ((2 : Rat) * (((-q11EdgeS003G024082F02LogY) * q11EdgeS003G024082F02LogP6) / ((1 : Rat) - (q11EdgeS003G024082F02LogY ^ 2))))) + ((q11EdgeS003G024082F02LogK : Rat) * L2.lo))) = N3.frac (3477146944194) 1099511627776 := root129_rdn_cert (3477146944194 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (16308305677325764514603902760187765385489612478235532649946277283921890987425481357154502577420873938030494360164309598227681947181601473131518769970230067200000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((3477146944288 : Int)-1) * 16308305677325764514603902760187765385489612478235532649946277283921890987425481357154502577420873938030494360164309598227681947181601473131518769970230067200000000000000000000 < (51574147848825252673022631397042077576624249806440084908079449510988344937354425150234729993936577034148992196939060109861341677102168448115930021909433675815966591729725367573 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 10326432078510260697206299320921633717323037871569173260597178521495101821477001698598969771007085897072007354744223508095322881015794876378428423873846197185158345629156507647 rfl
  have hInt119 : (51574147848825252673022631397042077576624249806440084908079449510988344937354425150234729993936577034148992196939060109861341677102168448115930021909433675815966591729725367573 : Int) * 1099511627776 ≤ (3477146944288 : Int) * 16308305677325764514603902760187765385489612478235532649946277283921890987425481357154502577420873938030494360164309598227681947181601473131518769970230067200000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5981873598815503817397603439266131668166574606666359389349098762426789165948479658555532806413788040958487005420086090132359066165806596753090346096383870014841654370843492352 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS003G024082F02LogY * q11EdgeS003G024082F02LogH0)) + ((2 : Rat) * (((-q11EdgeS003G024082F02LogY) * q11EdgeS003G024082F02LogP6) / ((1 : Rat) - (q11EdgeS003G024082F02LogY ^ 2))))) + ((q11EdgeS003G024082F02LogUp - q11EdgeS003G024082F02LogDown) / q11EdgeS003G024082F02LogDown)) + ((q11EdgeS003G024082F02LogK : Rat) * L2.hi))) = N3.frac (3477146944288) 1099511627776 := root129_rup_cert (3477146944288 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS003G024082F02LogPositive.lo = N3.frac (1738573472097) (549755813888) := rfl
  have hBridge122 : q11EdgeS003G024082F02LogPositive.hi = N3.frac (108660842009) (34359738368) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (3477146944194 : Int) * 549755813888 = (1738573472097 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS003G024082F02LogY * q11EdgeS003G024082F02LogH0)) - ((2 : Rat) * (((-q11EdgeS003G024082F02LogY) * q11EdgeS003G024082F02LogP6) / ((1 : Rat) - (q11EdgeS003G024082F02LogY ^ 2))))) + ((q11EdgeS003G024082F02LogK : Rat) * L2.lo))) = q11EdgeS003G024082F02LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (3477146944288 : Int) * 34359738368 = (108660842009 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS003G024082F02LogY * q11EdgeS003G024082F02LogH0)) + ((2 : Rat) * (((-q11EdgeS003G024082F02LogY) * q11EdgeS003G024082F02LogP6) / ((1 : Rat) - (q11EdgeS003G024082F02LogY ^ 2))))) + ((q11EdgeS003G024082F02LogUp - q11EdgeS003G024082F02LogDown) / q11EdgeS003G024082F02LogDown)) + ((q11EdgeS003G024082F02LogK : Rat) * L2.hi))) = q11EdgeS003G024082F02LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS003G024082F02LogValue : QI := ⟨((1738573472097 : Rat) / 549755813888), ((108660842009 : Rat) / 34359738368)⟩
theorem q11EdgeS003G024082F02LogValue_exact : logI q11EdgeS003G024082F02LogArgument = q11EdgeS003G024082F02LogValue := by
  refine q11LogI082_exact q11EdgeS003G024082F02LogArgument q11EdgeS003G024082F02LogK q11EdgeS003G024082F02LogPositive q11EdgeS003G024082F02LogValue q11EdgeS003G024082F02LogK_exact q11EdgeS003G024082F02LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G024082F02LogArgument = N3.frac (618125870037469478886125071875236746462162601) (26160362586895886513864876107593090025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (26160362586895886513864876107593090025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 26160362586895886513864876107593090024999999 rfl
  have hInt7 : (0 : Int) * 26160362586895886513864876107593090025000000 < (618125870037469478886125071875236746462162601 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 618125870037469478886125071875236746462162600 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS003G024082F02LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS003G024082F02LogPositive.lo = N3.frac (1738573472097) (549755813888) := rfl
  have hBridge10 : q11EdgeS003G024082F02LogPositive.hi = N3.frac (108660842009) (34359738368) := rfl
  have hBridge11 : q11EdgeS003G024082F02LogValue.lo = N3.frac (1738573472097) (549755813888) := rfl
  have hBridge12 : q11EdgeS003G024082F02LogValue.hi = N3.frac (108660842009) (34359738368) := rfl
  have hInt13 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1738573472097 : Int) * 549755813888 = (1738573472097 : Int) * 549755813888 := rfl
  have hBridge16 : q11EdgeS003G024082F02LogPositive.lo = q11EdgeS003G024082F02LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (108660842009 : Int) * 34359738368 = (108660842009 : Int) * 34359738368 := rfl
  have hBridge20 : q11EdgeS003G024082F02LogPositive.hi = q11EdgeS003G024082F02LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS003G024082F02AtanMagnitude : Rat := ((24801569494399712236301 : Rat) / 1734364624850000000000)
def q11EdgeS003G024082F02AtanReduced : Rat := ((1734364624850000000000 : Rat) / 24801569494399712236301)
def q11EdgeS003G024082F02AtanRatio : Rat := ((1734364624850000000000 : Rat) / 24801569494399712236301)
def q11EdgeS003G024082F02AtanDown : Rat := ((19222110845 : Rat) / 274877906944)
def q11EdgeS003G024082F02AtanUp : Rat := ((76888443381 : Rat) / 1099511627776)
def q11EdgeS003G024082F02AtanIndex : Nat := 0
theorem q11EdgeS003G024082F02AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS003G024082F02AtanArgument = q11EdgeS003G024082F02AtanMagnitude := by
  have hBridge1 : q11EdgeS003G024082F02AtanArgument = N3.frac (24801569494399712236301) (1734364624850000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (1734364624850000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1734364624849999999999 rfl
  have hInt5 : (0 : Int) * 1734364624850000000000 ≤ (24801569494399712236301 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 24801569494399712236301 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS003G024082F02AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS003G024082F02AtanMagnitude = N3.frac (24801569494399712236301) (1734364624850000000000) := rfl
  have hInt8 : (1734364624850000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (1734364624850000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (24801569494399712236301 : Int) * 1734364624850000000000 = (24801569494399712236301 : Int) * 1734364624850000000000 := rfl
  have hBridge11 : q11EdgeS003G024082F02AtanArgument = q11EdgeS003G024082F02AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS003G024082F02AtanReduced_exact : q11AtanPArg082 q11EdgeS003G024082F02AtanMagnitude = q11EdgeS003G024082F02AtanReduced := by
  have hBridge1 : q11EdgeS003G024082F02AtanMagnitude = N3.frac (24801569494399712236301) (1734364624850000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (1734364624850000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1734364624849999999999 rfl
  have hInt5 : (1 : Int) * 1734364624850000000000 < (24801569494399712236301 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 23067204869549712236300 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS003G024082F02AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1734364624850000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (24801569494399712236301 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (24801569494399712236301 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 1734364624850000000000 * (24801569494399712236301 : Int) = (1734364624850000000000 : Int) * 1 * (24801569494399712236301 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS003G024082F02AtanMagnitude) = N3.frac (1734364624850000000000) (24801569494399712236301) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS003G024082F02AtanReduced = N3.frac (1734364624850000000000) (24801569494399712236301) := rfl
  have hInt14 : (24801569494399712236301 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (24801569494399712236301 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1734364624850000000000 : Int) * 24801569494399712236301 = (1734364624850000000000 : Int) * 24801569494399712236301 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS003G024082F02AtanMagnitude) = q11EdgeS003G024082F02AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS003G024082F02AtanIndex_exact : atIdx q11EdgeS003G024082F02AtanReduced = q11EdgeS003G024082F02AtanIndex := by
  have hBridge1 : q11EdgeS003G024082F02AtanReduced = N3.frac (1734364624850000000000) (24801569494399712236301) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (24801569494399712236301 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 24801569494399712236300 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (1734364624850000000000 : Int) * 8 < (1 : Int) * 24801569494399712236301 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 10926652495599712236300 rfl
  have hBridge13 : q11EdgeS003G024082F02AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS003G024082F02AtanIndex]
theorem q11EdgeS003G024082F02AtanRatio_exact : (q11EdgeS003G024082F02AtanReduced - (q11EdgeS003G024082F02AtanIndex : Rat) / 4) / (1 + q11EdgeS003G024082F02AtanReduced * ((q11EdgeS003G024082F02AtanIndex : Rat) / 4)) = q11EdgeS003G024082F02AtanRatio := by
  have hBridge1 : q11EdgeS003G024082F02AtanReduced = N3.frac (1734364624850000000000) (24801569494399712236301) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS003G024082F02AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS003G024082F02AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS003G024082F02AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS003G024082F02AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (24801569494399712236301 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (24801569494399712236301 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((1734364624850000000000 : Int) * 1 - (0 : Int) * 24801569494399712236301) * (24801569494399712236301 : Int) = (1734364624850000000000 : Int) * 24801569494399712236301 * 1 := rfl
  have hBridge16 : (q11EdgeS003G024082F02AtanReduced - ((q11EdgeS003G024082F02AtanIndex : Rat) / (4 : Rat))) = N3.frac (1734364624850000000000) (24801569494399712236301) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (24801569494399712236301 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1734364624850000000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 24801569494399712236301 * 1 := rfl
  have hBridge22 : (q11EdgeS003G024082F02AtanReduced * ((q11EdgeS003G024082F02AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS003G024082F02AtanReduced * ((q11EdgeS003G024082F02AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (24801569494399712236301 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (24801569494399712236301 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1734364624850000000000 : Int) * 1 * (24801569494399712236301 : Int) = (1734364624850000000000 : Int) * 24801569494399712236301 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS003G024082F02AtanReduced - ((q11EdgeS003G024082F02AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS003G024082F02AtanReduced * ((q11EdgeS003G024082F02AtanIndex : Rat) / (4 : Rat))))) = N3.frac (1734364624850000000000) (24801569494399712236301) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS003G024082F02AtanRatio = N3.frac (1734364624850000000000) (24801569494399712236301) := rfl
  have hInt35 : (24801569494399712236301 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (24801569494399712236301 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (1734364624850000000000 : Int) * 24801569494399712236301 = (1734364624850000000000 : Int) * 24801569494399712236301 := rfl
  have hBridge38 : ((q11EdgeS003G024082F02AtanReduced - ((q11EdgeS003G024082F02AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS003G024082F02AtanReduced * ((q11EdgeS003G024082F02AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS003G024082F02AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS003G024082F02AtanDown_exact : rdn q11EdgeS003G024082F02AtanRatio = q11EdgeS003G024082F02AtanDown := by
  have hBridge1 : q11EdgeS003G024082F02AtanRatio = N3.frac (1734364624850000000000) (24801569494399712236301) := rfl
  have hInt2 : 0 < (24801569494399712236301 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (76888443380 : Int) * 24801569494399712236301 ≤ (1734364624850000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 20647578464477380862620 rfl
  have hInt4 : (1734364624850000000000 : Int) * 1099511627776 < ((76888443380 : Int)+1) * 24801569494399712236301 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4153991029922331373680 rfl
  have hBridge5 : (rdn q11EdgeS003G024082F02AtanRatio) = N3.frac (76888443380) 1099511627776 := root129_rdn_cert (76888443380 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS003G024082F02AtanDown = N3.frac (19222110845) (274877906944) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (76888443380 : Int) * 274877906944 = (19222110845 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS003G024082F02AtanRatio) = q11EdgeS003G024082F02AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS003G024082F02AtanUp_exact : rup q11EdgeS003G024082F02AtanRatio = q11EdgeS003G024082F02AtanUp := by
  have hBridge1 : q11EdgeS003G024082F02AtanRatio = N3.frac (1734364624850000000000) (24801569494399712236301) := rfl
  have hInt2 : 0 < (24801569494399712236301 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((76888443381 : Int)-1) * 24801569494399712236301 < (1734364624850000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 20647578464477380862619 rfl
  have hInt4 : (1734364624850000000000 : Int) * 1099511627776 ≤ (76888443381 : Int) * 24801569494399712236301 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4153991029922331373681 rfl
  have hBridge5 : (rup q11EdgeS003G024082F02AtanRatio) = N3.frac (76888443381) 1099511627776 := root129_rup_cert (76888443381 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS003G024082F02AtanUp = N3.frac (76888443381) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (76888443381 : Int) * 1099511627776 = (76888443381 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS003G024082F02AtanRatio) = q11EdgeS003G024082F02AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS003G024082F02AtanH0 : Rat := ((243403668983195033990110308045278886107436384760223408242826587613124837927031877376840618747953557174052718555555599 : Rat) / (99 * 2 ^ 380))
def q11EdgeS003G024082F02AtanH1 : Rat := ((1072410199411470484300140569002375836755362942600269083673814340062785812274160686490285976233 : Rat) / (99 * 2 ^ 304))
def q11EdgeS003G024082F02AtanH2 : Rat := ((42555955003624343975200728411696366164441966499527006974260192325581019 : Rat) / (495 * 2 ^ 228))
def q11EdgeS003G024082F02AtanH3 : Rat := ((563049013495542882703475397510072365217704157679 : Rat) / (693 * 2 ^ 152))
def q11EdgeS003G024082F02AtanH4 : Rat := ((827811095077020358084271 : Rat) / (99 * 2 ^ 76))
def q11EdgeS003G024082F02AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS003G024082F02AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS003G024082F02AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS003G024082F02AtanP1 : Rat := ((369489545337466614025 : Rat) / (1 * 2 ^ 76))
def q11EdgeS003G024082F02AtanP2 : Rat := ((136522524113687796451459452831498326700625 : Rat) / (1 * 2 ^ 152))
def q11EdgeS003G024082F02AtanP3 : Rat := ((50443645363089826133695002637096710217500221644738168601265625 : Rat) / (1 * 2 ^ 228))
def q11EdgeS003G024082F02AtanP4 : Rat := ((18638399590372465852027891030418673081265480586479878658751728420939305798375390625 : Rat) / (1 * 2 ^ 304))
def q11EdgeS003G024082F02AtanP5 : Rat := ((6886693790464746388801765823812765742197588328972858912911122246978236795388332259040308045105478515625 : Rat) / (1 * 2 ^ 380))
def q11EdgeS003G024082F02AtanP6 : Rat := ((2544561357517173717033888344396407068779232982359428152980053687939525118880888343905992778695874685720269449270351806640625 : Rat) / (1 * 2 ^ 456))
theorem q11EdgeS003G024082F02AtanH6_exact : hsum (-q11EdgeS003G024082F02AtanDown ^ 2) 6 0 = q11EdgeS003G024082F02AtanH6 := by
  have hBridge1 : q11EdgeS003G024082F02AtanDown = N3.frac (19222110845) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (19222110845 : Int) * (19222110845 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (369489545337466614025 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS003G024082F02AtanDown * q11EdgeS003G024082F02AtanDown) = N3.frac (369489545337466614025) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G024082F02AtanDown ^ 2) = (q11EdgeS003G024082F02AtanDown * q11EdgeS003G024082F02AtanDown) := pow_two q11EdgeS003G024082F02AtanDown
  have hBridge8 : (q11EdgeS003G024082F02AtanDown ^ 2) = N3.frac (369489545337466614025) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G024082F02AtanDown ^ 2)) = N3.frac (-369489545337466614025) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (369489545337466614025) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G024082F02AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS003G024082F02AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS003G024082F02AtanH5_exact : hsum (-q11EdgeS003G024082F02AtanDown ^ 2) 5 1 = q11EdgeS003G024082F02AtanH5 := by
  have hBridge1 : q11EdgeS003G024082F02AtanDown = N3.frac (19222110845) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (19222110845 : Int) * (19222110845 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (369489545337466614025 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS003G024082F02AtanDown * q11EdgeS003G024082F02AtanDown) = N3.frac (369489545337466614025) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G024082F02AtanDown ^ 2) = (q11EdgeS003G024082F02AtanDown * q11EdgeS003G024082F02AtanDown) := pow_two q11EdgeS003G024082F02AtanDown
  have hBridge8 : (q11EdgeS003G024082F02AtanDown ^ 2) = N3.frac (369489545337466614025) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G024082F02AtanDown ^ 2)) = N3.frac (-369489545337466614025) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (369489545337466614025) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G024082F02AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G024082F02AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-369489545337466614025 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS003G024082F02AtanDown ^ 2)) * q11EdgeS003G024082F02AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS003G024082F02AtanDown ^ 2)) * q11EdgeS003G024082F02AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS003G024082F02AtanDown ^ 2)) * q11EdgeS003G024082F02AtanH6)) = q11EdgeS003G024082F02AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G024082F02AtanDown ^ 2) 5 0 q11EdgeS003G024082F02AtanH6 q11EdgeS003G024082F02AtanH5 q11EdgeS003G024082F02AtanH6_exact hBridge33
private theorem root158SharedFracBridge_ce21f04baf63def6 : q11EdgeS003G024082F02AtanH4 = N3.frac (827811095077020358084271) (((99 * 2 ^ 76 : Nat) : Int)) := by simp only [q11EdgeS003G024082F02AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G024082F02AtanH4_exact : hsum (-q11EdgeS003G024082F02AtanDown ^ 2) 4 2 = q11EdgeS003G024082F02AtanH4 := by
  have hBridge1 : q11EdgeS003G024082F02AtanDown = N3.frac (19222110845) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (19222110845 : Int) * (19222110845 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (369489545337466614025 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS003G024082F02AtanDown * q11EdgeS003G024082F02AtanDown) = N3.frac (369489545337466614025) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G024082F02AtanDown ^ 2) = (q11EdgeS003G024082F02AtanDown * q11EdgeS003G024082F02AtanDown) := pow_two q11EdgeS003G024082F02AtanDown
  have hBridge8 : (q11EdgeS003G024082F02AtanDown ^ 2) = N3.frac (369489545337466614025) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G024082F02AtanDown ^ 2)) = N3.frac (-369489545337466614025) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (369489545337466614025) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G024082F02AtanH4 = N3.frac (827811095077020358084271) (((99 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_ce21f04baf63def6
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G024082F02AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-369489545337466614025 : Int) * (1 : Int) * (((11 * 2 ^ 76 : Nat) : Int) : Int) = (-369489545337466614025 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS003G024082F02AtanDown ^ 2)) * q11EdgeS003G024082F02AtanH5) = N3.frac (-369489545337466614025) (((11 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 76 : Nat) : Int) + (-369489545337466614025 : Int) * 9) * (((99 * 2 ^ 76 : Nat) : Int) : Int) = (827811095077020358084271 : Int) * 9 * ((11 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS003G024082F02AtanDown ^ 2)) * q11EdgeS003G024082F02AtanH5)) = N3.frac (827811095077020358084271) (((99 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (827811095077020358084271 : Int) * ((99 * 2 ^ 76 : Nat) : Int) = (827811095077020358084271 : Int) * ((99 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS003G024082F02AtanDown ^ 2)) * q11EdgeS003G024082F02AtanH5)) = q11EdgeS003G024082F02AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G024082F02AtanDown ^ 2) 4 1 q11EdgeS003G024082F02AtanH5 q11EdgeS003G024082F02AtanH4 q11EdgeS003G024082F02AtanH5_exact hBridge33
private theorem root158SharedFracBridge_be3f48e6369cecf3 : q11EdgeS003G024082F02AtanH3 = N3.frac (563049013495542882703475397510072365217704157679) (((693 * 2 ^ 152 : Nat) : Int)) := by simp only [q11EdgeS003G024082F02AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G024082F02AtanH3_exact : hsum (-q11EdgeS003G024082F02AtanDown ^ 2) 3 3 = q11EdgeS003G024082F02AtanH3 := by
  have hBridge1 : q11EdgeS003G024082F02AtanDown = N3.frac (19222110845) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (19222110845 : Int) * (19222110845 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (369489545337466614025 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS003G024082F02AtanDown * q11EdgeS003G024082F02AtanDown) = N3.frac (369489545337466614025) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G024082F02AtanDown ^ 2) = (q11EdgeS003G024082F02AtanDown * q11EdgeS003G024082F02AtanDown) := pow_two q11EdgeS003G024082F02AtanDown
  have hBridge8 : (q11EdgeS003G024082F02AtanDown ^ 2) = N3.frac (369489545337466614025) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G024082F02AtanDown ^ 2)) = N3.frac (-369489545337466614025) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (369489545337466614025) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G024082F02AtanH3 = N3.frac (563049013495542882703475397510072365217704157679) (((693 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_be3f48e6369cecf3
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G024082F02AtanH4 = N3.frac (827811095077020358084271) (((99 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_ce21f04baf63def6
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-369489545337466614025 : Int) * (827811095077020358084271 : Int) * (((99 * 2 ^ 152 : Nat) : Int) : Int) = (-305867545145318599372263770275386969980500775 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((99 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G024082F02AtanDown ^ 2)) * q11EdgeS003G024082F02AtanH4) = N3.frac (-305867545145318599372263770275386969980500775) (((99 * 2 ^ 152 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 152 : Nat) : Int) + (-305867545145318599372263770275386969980500775 : Int) * 7) * (((693 * 2 ^ 152 : Nat) : Int) : Int) = (563049013495542882703475397510072365217704157679 : Int) * 7 * ((99 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS003G024082F02AtanDown ^ 2)) * q11EdgeS003G024082F02AtanH4)) = N3.frac (563049013495542882703475397510072365217704157679) (((693 * 2 ^ 152 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (563049013495542882703475397510072365217704157679 : Int) * ((693 * 2 ^ 152 : Nat) : Int) = (563049013495542882703475397510072365217704157679 : Int) * ((693 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS003G024082F02AtanDown ^ 2)) * q11EdgeS003G024082F02AtanH4)) = q11EdgeS003G024082F02AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G024082F02AtanDown ^ 2) 3 2 q11EdgeS003G024082F02AtanH4 q11EdgeS003G024082F02AtanH3 q11EdgeS003G024082F02AtanH4_exact hBridge33
private theorem root158SharedFracBridge_5815eea16a9bc5d3 : q11EdgeS003G024082F02AtanH2 = N3.frac (42555955003624343975200728411696366164441966499527006974260192325581019) (((495 * 2 ^ 228 : Nat) : Int)) := by simp only [q11EdgeS003G024082F02AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G024082F02AtanH2_exact : hsum (-q11EdgeS003G024082F02AtanDown ^ 2) 2 4 = q11EdgeS003G024082F02AtanH2 := by
  have hBridge1 : q11EdgeS003G024082F02AtanDown = N3.frac (19222110845) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (19222110845 : Int) * (19222110845 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (369489545337466614025 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS003G024082F02AtanDown * q11EdgeS003G024082F02AtanDown) = N3.frac (369489545337466614025) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G024082F02AtanDown ^ 2) = (q11EdgeS003G024082F02AtanDown * q11EdgeS003G024082F02AtanDown) := pow_two q11EdgeS003G024082F02AtanDown
  have hBridge8 : (q11EdgeS003G024082F02AtanDown ^ 2) = N3.frac (369489545337466614025) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G024082F02AtanDown ^ 2)) = N3.frac (-369489545337466614025) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (369489545337466614025) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G024082F02AtanH2 = N3.frac (42555955003624343975200728411696366164441966499527006974260192325581019) (((495 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_5815eea16a9bc5d3
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G024082F02AtanH3 = N3.frac (563049013495542882703475397510072365217704157679) (((693 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_be3f48e6369cecf3
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((99 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-369489545337466614025 : Int) * (563049013495542882703475397510072365217704157679 : Int) * (((99 * 2 ^ 228 : Nat) : Int) : Int) = (-29720103428453891910364697228545764519854053155451967161585261835425 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((693 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G024082F02AtanDown ^ 2)) * q11EdgeS003G024082F02AtanH3) = N3.frac (-29720103428453891910364697228545764519854053155451967161585261835425) (((99 * 2 ^ 228 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((495 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 228 : Nat) : Int) + (-29720103428453891910364697228545764519854053155451967161585261835425 : Int) * 5) * (((495 * 2 ^ 228 : Nat) : Int) : Int) = (42555955003624343975200728411696366164441966499527006974260192325581019 : Int) * 5 * ((99 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS003G024082F02AtanDown ^ 2)) * q11EdgeS003G024082F02AtanH3)) = N3.frac (42555955003624343975200728411696366164441966499527006974260192325581019) (((495 * 2 ^ 228 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((495 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt31 : (((495 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt32 : (42555955003624343975200728411696366164441966499527006974260192325581019 : Int) * ((495 * 2 ^ 228 : Nat) : Int) = (42555955003624343975200728411696366164441966499527006974260192325581019 : Int) * ((495 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS003G024082F02AtanDown ^ 2)) * q11EdgeS003G024082F02AtanH3)) = q11EdgeS003G024082F02AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G024082F02AtanDown ^ 2) 2 3 q11EdgeS003G024082F02AtanH3 q11EdgeS003G024082F02AtanH2 q11EdgeS003G024082F02AtanH3_exact hBridge33
private theorem root158SharedFracBridge_499f8cbb0b0113ba : q11EdgeS003G024082F02AtanH1 = N3.frac (1072410199411470484300140569002375836755362942600269083673814340062785812274160686490285976233) (((99 * 2 ^ 304 : Nat) : Int)) := by simp only [q11EdgeS003G024082F02AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G024082F02AtanH1_exact : hsum (-q11EdgeS003G024082F02AtanDown ^ 2) 1 5 = q11EdgeS003G024082F02AtanH1 := by
  have hBridge1 : q11EdgeS003G024082F02AtanDown = N3.frac (19222110845) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (19222110845 : Int) * (19222110845 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (369489545337466614025 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS003G024082F02AtanDown * q11EdgeS003G024082F02AtanDown) = N3.frac (369489545337466614025) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G024082F02AtanDown ^ 2) = (q11EdgeS003G024082F02AtanDown * q11EdgeS003G024082F02AtanDown) := pow_two q11EdgeS003G024082F02AtanDown
  have hBridge8 : (q11EdgeS003G024082F02AtanDown ^ 2) = N3.frac (369489545337466614025) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G024082F02AtanDown ^ 2)) = N3.frac (-369489545337466614025) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (369489545337466614025) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G024082F02AtanH1 = N3.frac (1072410199411470484300140569002375836755362942600269083673814340062785812274160686490285976233) (((99 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_499f8cbb0b0113ba
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G024082F02AtanH2 = N3.frac (42555955003624343975200728411696366164441966499527006974260192325581019) (((495 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_5815eea16a9bc5d3
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((495 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt22 : (((99 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-369489545337466614025 : Int) * (42555955003624343975200728411696366164441966499527006974260192325581019 : Int) * (((99 * 2 ^ 304 : Nat) : Int) : Int) = (-3144796093138169249598754477775832279812369255345256662067817196327514000881094374547838295 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((495 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G024082F02AtanDown ^ 2)) * q11EdgeS003G024082F02AtanH2) = N3.frac (-3144796093138169249598754477775832279812369255345256662067817196327514000881094374547838295) (((99 * 2 ^ 304 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((99 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 304 : Nat) : Int) + (-3144796093138169249598754477775832279812369255345256662067817196327514000881094374547838295 : Int) * 3) * (((99 * 2 ^ 304 : Nat) : Int) : Int) = (1072410199411470484300140569002375836755362942600269083673814340062785812274160686490285976233 : Int) * 3 * ((99 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS003G024082F02AtanDown ^ 2)) * q11EdgeS003G024082F02AtanH2)) = N3.frac (1072410199411470484300140569002375836755362942600269083673814340062785812274160686490285976233) (((99 * 2 ^ 304 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (1072410199411470484300140569002375836755362942600269083673814340062785812274160686490285976233 : Int) * ((99 * 2 ^ 304 : Nat) : Int) = (1072410199411470484300140569002375836755362942600269083673814340062785812274160686490285976233 : Int) * ((99 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS003G024082F02AtanDown ^ 2)) * q11EdgeS003G024082F02AtanH2)) = q11EdgeS003G024082F02AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G024082F02AtanDown ^ 2) 1 4 q11EdgeS003G024082F02AtanH2 q11EdgeS003G024082F02AtanH1 q11EdgeS003G024082F02AtanH2_exact hBridge33
private theorem root158SharedFracBridge_405db9a7d97f1289 : q11EdgeS003G024082F02AtanH0 = N3.frac (243403668983195033990110308045278886107436384760223408242826587613124837927031877376840618747953557174052718555555599) (((99 * 2 ^ 380 : Nat) : Int)) := by simp only [q11EdgeS003G024082F02AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G024082F02AtanH0_exact : hsum (-q11EdgeS003G024082F02AtanDown ^ 2) 0 6 = q11EdgeS003G024082F02AtanH0 := by
  have hBridge1 : q11EdgeS003G024082F02AtanDown = N3.frac (19222110845) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (19222110845 : Int) * (19222110845 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (369489545337466614025 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS003G024082F02AtanDown * q11EdgeS003G024082F02AtanDown) = N3.frac (369489545337466614025) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G024082F02AtanDown ^ 2) = (q11EdgeS003G024082F02AtanDown * q11EdgeS003G024082F02AtanDown) := pow_two q11EdgeS003G024082F02AtanDown
  have hBridge8 : (q11EdgeS003G024082F02AtanDown ^ 2) = N3.frac (369489545337466614025) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G024082F02AtanDown ^ 2)) = N3.frac (-369489545337466614025) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (369489545337466614025) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G024082F02AtanH0 = N3.frac (243403668983195033990110308045278886107436384760223408242826587613124837927031877376840618747953557174052718555555599) (((99 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_405db9a7d97f1289
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G024082F02AtanH1 = N3.frac (1072410199411470484300140569002375836755362942600269083673814340062785812274160686490285976233) (((99 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_499f8cbb0b0113ba
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-369489545337466614025 : Int) * (1072410199411470484300140569002375836755362942600269083673814340062785812274160686490285976233 : Int) * (((99 * 2 ^ 380 : Nat) : Int) : Int) = (-396244356995806135866252574359724311494501975781543015103477825645565534107113281285153704146858353438292134467825 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((99 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G024082F02AtanDown ^ 2)) * q11EdgeS003G024082F02AtanH1) = N3.frac (-396244356995806135866252574359724311494501975781543015103477825645565534107113281285153704146858353438292134467825) (((99 * 2 ^ 380 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((99 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 380 : Nat) : Int) + (-396244356995806135866252574359724311494501975781543015103477825645565534107113281285153704146858353438292134467825 : Int) * 1) * (((99 * 2 ^ 380 : Nat) : Int) : Int) = (243403668983195033990110308045278886107436384760223408242826587613124837927031877376840618747953557174052718555555599 : Int) * 1 * ((99 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS003G024082F02AtanDown ^ 2)) * q11EdgeS003G024082F02AtanH1)) = N3.frac (243403668983195033990110308045278886107436384760223408242826587613124837927031877376840618747953557174052718555555599) (((99 * 2 ^ 380 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (243403668983195033990110308045278886107436384760223408242826587613124837927031877376840618747953557174052718555555599 : Int) * ((99 * 2 ^ 380 : Nat) : Int) = (243403668983195033990110308045278886107436384760223408242826587613124837927031877376840618747953557174052718555555599 : Int) * ((99 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS003G024082F02AtanDown ^ 2)) * q11EdgeS003G024082F02AtanH1)) = q11EdgeS003G024082F02AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G024082F02AtanDown ^ 2) 0 5 q11EdgeS003G024082F02AtanH1 q11EdgeS003G024082F02AtanH0 q11EdgeS003G024082F02AtanH1_exact hBridge33
theorem q11EdgeS003G024082F02AtanP0_exact : (q11EdgeS003G024082F02AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS003G024082F02AtanP0 := by
  have hBridge1 : q11EdgeS003G024082F02AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS003G024082F02AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_19f7c36656b2fd69 : q11EdgeS003G024082F02AtanP1 = N3.frac (369489545337466614025) (((1 * 2 ^ 76 : Nat) : Int)) := by simp only [q11EdgeS003G024082F02AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G024082F02AtanP1_exact : (q11EdgeS003G024082F02AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS003G024082F02AtanP1 := by
  have hBridge1 : q11EdgeS003G024082F02AtanP1 = N3.frac (369489545337466614025) (((1 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_19f7c36656b2fd69
  have hBridge2 : q11EdgeS003G024082F02AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS003G024082F02AtanDown = N3.frac (19222110845) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (19222110845 : Int) * (19222110845 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (369489545337466614025 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS003G024082F02AtanDown * q11EdgeS003G024082F02AtanDown) = N3.frac (369489545337466614025) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G024082F02AtanDown ^ 2) = (q11EdgeS003G024082F02AtanDown * q11EdgeS003G024082F02AtanDown) := pow_two q11EdgeS003G024082F02AtanDown
  have hBridge10 : (q11EdgeS003G024082F02AtanDown ^ 2) = N3.frac (369489545337466614025) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (369489545337466614025 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (369489545337466614025 : Int) * 1 * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G024082F02AtanP0 * (q11EdgeS003G024082F02AtanDown ^ 2)) = N3.frac (369489545337466614025) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (369489545337466614025 : Int) * ((1 * 2 ^ 76 : Nat) : Int) = (369489545337466614025 : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G024082F02AtanP0 * (q11EdgeS003G024082F02AtanDown ^ 2)) = q11EdgeS003G024082F02AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G024082F02AtanDown ^ 2) 0 q11EdgeS003G024082F02AtanP0 q11EdgeS003G024082F02AtanP1 q11EdgeS003G024082F02AtanP0_exact hBridge19
private theorem root158SharedFracBridge_a49f35c181863476 : q11EdgeS003G024082F02AtanP2 = N3.frac (136522524113687796451459452831498326700625) (((1 * 2 ^ 152 : Nat) : Int)) := by simp only [q11EdgeS003G024082F02AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G024082F02AtanP2_exact : (q11EdgeS003G024082F02AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS003G024082F02AtanP2 := by
  have hBridge1 : q11EdgeS003G024082F02AtanP2 = N3.frac (136522524113687796451459452831498326700625) (((1 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_a49f35c181863476
  have hBridge2 : q11EdgeS003G024082F02AtanP1 = N3.frac (369489545337466614025) (((1 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_19f7c36656b2fd69
  have hBridge3 : q11EdgeS003G024082F02AtanDown = N3.frac (19222110845) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (19222110845 : Int) * (19222110845 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (369489545337466614025 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS003G024082F02AtanDown * q11EdgeS003G024082F02AtanDown) = N3.frac (369489545337466614025) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G024082F02AtanDown ^ 2) = (q11EdgeS003G024082F02AtanDown * q11EdgeS003G024082F02AtanDown) := pow_two q11EdgeS003G024082F02AtanDown
  have hBridge10 : (q11EdgeS003G024082F02AtanDown ^ 2) = N3.frac (369489545337466614025) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (369489545337466614025 : Int) * (369489545337466614025 : Int) * (((1 * 2 ^ 152 : Nat) : Int) : Int) = (136522524113687796451459452831498326700625 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G024082F02AtanP1 * (q11EdgeS003G024082F02AtanDown ^ 2)) = N3.frac (136522524113687796451459452831498326700625) (((1 * 2 ^ 152 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (136522524113687796451459452831498326700625 : Int) * ((1 * 2 ^ 152 : Nat) : Int) = (136522524113687796451459452831498326700625 : Int) * ((1 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G024082F02AtanP1 * (q11EdgeS003G024082F02AtanDown ^ 2)) = q11EdgeS003G024082F02AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G024082F02AtanDown ^ 2) 1 q11EdgeS003G024082F02AtanP1 q11EdgeS003G024082F02AtanP2 q11EdgeS003G024082F02AtanP1_exact hBridge19
private theorem root158SharedFracBridge_7e4a6f28c2dbf756 : q11EdgeS003G024082F02AtanP3 = N3.frac (50443645363089826133695002637096710217500221644738168601265625) (((1 * 2 ^ 228 : Nat) : Int)) := by simp only [q11EdgeS003G024082F02AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G024082F02AtanP3_exact : (q11EdgeS003G024082F02AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS003G024082F02AtanP3 := by
  have hBridge1 : q11EdgeS003G024082F02AtanP3 = N3.frac (50443645363089826133695002637096710217500221644738168601265625) (((1 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_7e4a6f28c2dbf756
  have hBridge2 : q11EdgeS003G024082F02AtanP2 = N3.frac (136522524113687796451459452831498326700625) (((1 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_a49f35c181863476
  have hBridge3 : q11EdgeS003G024082F02AtanDown = N3.frac (19222110845) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (19222110845 : Int) * (19222110845 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (369489545337466614025 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS003G024082F02AtanDown * q11EdgeS003G024082F02AtanDown) = N3.frac (369489545337466614025) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G024082F02AtanDown ^ 2) = (q11EdgeS003G024082F02AtanDown * q11EdgeS003G024082F02AtanDown) := pow_two q11EdgeS003G024082F02AtanDown
  have hBridge10 : (q11EdgeS003G024082F02AtanDown ^ 2) = N3.frac (369489545337466614025) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (136522524113687796451459452831498326700625 : Int) * (369489545337466614025 : Int) * (((1 * 2 ^ 228 : Nat) : Int) : Int) = (50443645363089826133695002637096710217500221644738168601265625 : Int) * ((1 * 2 ^ 152 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G024082F02AtanP2 * (q11EdgeS003G024082F02AtanDown ^ 2)) = N3.frac (50443645363089826133695002637096710217500221644738168601265625) (((1 * 2 ^ 228 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (50443645363089826133695002637096710217500221644738168601265625 : Int) * ((1 * 2 ^ 228 : Nat) : Int) = (50443645363089826133695002637096710217500221644738168601265625 : Int) * ((1 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G024082F02AtanP2 * (q11EdgeS003G024082F02AtanDown ^ 2)) = q11EdgeS003G024082F02AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G024082F02AtanDown ^ 2) 2 q11EdgeS003G024082F02AtanP2 q11EdgeS003G024082F02AtanP3 q11EdgeS003G024082F02AtanP2_exact hBridge19
private theorem root158SharedFracBridge_d229f4c9126957af : q11EdgeS003G024082F02AtanP4 = N3.frac (18638399590372465852027891030418673081265480586479878658751728420939305798375390625) (((1 * 2 ^ 304 : Nat) : Int)) := by simp only [q11EdgeS003G024082F02AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G024082F02AtanP4_exact : (q11EdgeS003G024082F02AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS003G024082F02AtanP4 := by
  have hBridge1 : q11EdgeS003G024082F02AtanP4 = N3.frac (18638399590372465852027891030418673081265480586479878658751728420939305798375390625) (((1 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_d229f4c9126957af
  have hBridge2 : q11EdgeS003G024082F02AtanP3 = N3.frac (50443645363089826133695002637096710217500221644738168601265625) (((1 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_7e4a6f28c2dbf756
  have hBridge3 : q11EdgeS003G024082F02AtanDown = N3.frac (19222110845) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (19222110845 : Int) * (19222110845 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (369489545337466614025 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS003G024082F02AtanDown * q11EdgeS003G024082F02AtanDown) = N3.frac (369489545337466614025) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G024082F02AtanDown ^ 2) = (q11EdgeS003G024082F02AtanDown * q11EdgeS003G024082F02AtanDown) := pow_two q11EdgeS003G024082F02AtanDown
  have hBridge10 : (q11EdgeS003G024082F02AtanDown ^ 2) = N3.frac (369489545337466614025) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (50443645363089826133695002637096710217500221644738168601265625 : Int) * (369489545337466614025 : Int) * (((1 * 2 ^ 304 : Nat) : Int) : Int) = (18638399590372465852027891030418673081265480586479878658751728420939305798375390625 : Int) * ((1 * 2 ^ 228 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G024082F02AtanP3 * (q11EdgeS003G024082F02AtanDown ^ 2)) = N3.frac (18638399590372465852027891030418673081265480586479878658751728420939305798375390625) (((1 * 2 ^ 304 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (18638399590372465852027891030418673081265480586479878658751728420939305798375390625 : Int) * ((1 * 2 ^ 304 : Nat) : Int) = (18638399590372465852027891030418673081265480586479878658751728420939305798375390625 : Int) * ((1 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G024082F02AtanP3 * (q11EdgeS003G024082F02AtanDown ^ 2)) = q11EdgeS003G024082F02AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G024082F02AtanDown ^ 2) 3 q11EdgeS003G024082F02AtanP3 q11EdgeS003G024082F02AtanP4 q11EdgeS003G024082F02AtanP3_exact hBridge19
private theorem root158SharedFracBridge_548d8e7c8a546ed2 : q11EdgeS003G024082F02AtanP5 = N3.frac (6886693790464746388801765823812765742197588328972858912911122246978236795388332259040308045105478515625) (((1 * 2 ^ 380 : Nat) : Int)) := by simp only [q11EdgeS003G024082F02AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G024082F02AtanP5_exact : (q11EdgeS003G024082F02AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS003G024082F02AtanP5 := by
  have hBridge1 : q11EdgeS003G024082F02AtanP5 = N3.frac (6886693790464746388801765823812765742197588328972858912911122246978236795388332259040308045105478515625) (((1 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_548d8e7c8a546ed2
  have hBridge2 : q11EdgeS003G024082F02AtanP4 = N3.frac (18638399590372465852027891030418673081265480586479878658751728420939305798375390625) (((1 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_d229f4c9126957af
  have hBridge3 : q11EdgeS003G024082F02AtanDown = N3.frac (19222110845) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (19222110845 : Int) * (19222110845 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (369489545337466614025 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS003G024082F02AtanDown * q11EdgeS003G024082F02AtanDown) = N3.frac (369489545337466614025) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G024082F02AtanDown ^ 2) = (q11EdgeS003G024082F02AtanDown * q11EdgeS003G024082F02AtanDown) := pow_two q11EdgeS003G024082F02AtanDown
  have hBridge10 : (q11EdgeS003G024082F02AtanDown ^ 2) = N3.frac (369489545337466614025) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (18638399590372465852027891030418673081265480586479878658751728420939305798375390625 : Int) * (369489545337466614025 : Int) * (((1 * 2 ^ 380 : Nat) : Int) : Int) = (6886693790464746388801765823812765742197588328972858912911122246978236795388332259040308045105478515625 : Int) * ((1 * 2 ^ 304 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G024082F02AtanP4 * (q11EdgeS003G024082F02AtanDown ^ 2)) = N3.frac (6886693790464746388801765823812765742197588328972858912911122246978236795388332259040308045105478515625) (((1 * 2 ^ 380 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (6886693790464746388801765823812765742197588328972858912911122246978236795388332259040308045105478515625 : Int) * ((1 * 2 ^ 380 : Nat) : Int) = (6886693790464746388801765823812765742197588328972858912911122246978236795388332259040308045105478515625 : Int) * ((1 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G024082F02AtanP4 * (q11EdgeS003G024082F02AtanDown ^ 2)) = q11EdgeS003G024082F02AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G024082F02AtanDown ^ 2) 4 q11EdgeS003G024082F02AtanP4 q11EdgeS003G024082F02AtanP5 q11EdgeS003G024082F02AtanP4_exact hBridge19
private theorem root158SharedFracBridge_ddeabf16c974534b : q11EdgeS003G024082F02AtanP6 = N3.frac (2544561357517173717033888344396407068779232982359428152980053687939525118880888343905992778695874685720269449270351806640625) (((1 * 2 ^ 456 : Nat) : Int)) := by simp only [q11EdgeS003G024082F02AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G024082F02AtanP6_exact : (q11EdgeS003G024082F02AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS003G024082F02AtanP6 := by
  have hBridge1 : q11EdgeS003G024082F02AtanP6 = N3.frac (2544561357517173717033888344396407068779232982359428152980053687939525118880888343905992778695874685720269449270351806640625) (((1 * 2 ^ 456 : Nat) : Int)) := root158SharedFracBridge_ddeabf16c974534b
  have hBridge2 : q11EdgeS003G024082F02AtanP5 = N3.frac (6886693790464746388801765823812765742197588328972858912911122246978236795388332259040308045105478515625) (((1 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_548d8e7c8a546ed2
  have hBridge3 : q11EdgeS003G024082F02AtanDown = N3.frac (19222110845) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (19222110845 : Int) * (19222110845 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (369489545337466614025 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS003G024082F02AtanDown * q11EdgeS003G024082F02AtanDown) = N3.frac (369489545337466614025) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G024082F02AtanDown ^ 2) = (q11EdgeS003G024082F02AtanDown * q11EdgeS003G024082F02AtanDown) := pow_two q11EdgeS003G024082F02AtanDown
  have hBridge10 : (q11EdgeS003G024082F02AtanDown ^ 2) = N3.frac (369489545337466614025) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (6886693790464746388801765823812765742197588328972858912911122246978236795388332259040308045105478515625 : Int) * (369489545337466614025 : Int) * (((1 * 2 ^ 456 : Nat) : Int) : Int) = (2544561357517173717033888344396407068779232982359428152980053687939525118880888343905992778695874685720269449270351806640625 : Int) * ((1 * 2 ^ 380 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G024082F02AtanP5 * (q11EdgeS003G024082F02AtanDown ^ 2)) = N3.frac (2544561357517173717033888344396407068779232982359428152980053687939525118880888343905992778695874685720269449270351806640625) (((1 * 2 ^ 456 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (2544561357517173717033888344396407068779232982359428152980053687939525118880888343905992778695874685720269449270351806640625 : Int) * ((1 * 2 ^ 456 : Nat) : Int) = (2544561357517173717033888344396407068779232982359428152980053687939525118880888343905992778695874685720269449270351806640625 : Int) * ((1 * 2 ^ 456 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G024082F02AtanP5 * (q11EdgeS003G024082F02AtanDown ^ 2)) = q11EdgeS003G024082F02AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G024082F02AtanDown ^ 2) 5 q11EdgeS003G024082F02AtanP5 q11EdgeS003G024082F02AtanP6 q11EdgeS003G024082F02AtanP5_exact hBridge19
def q11EdgeS003G024082F02AtanSeries : QI := ⟨((4595695233115683018677939063822869076835396210374951593821974275705398483139349360936031827541518915907183924098497415807982216537966568061419188752665 : Rat) / (1287 * 2 ^ 494)), ((4595695233175560955265131899743497409564658081432308896978201046280466572314854855488471562157194149008118670074841425810134543159742225764329276206823 : Rat) / (1287 * 2 ^ 494))⟩
def q11EdgeS003G024082F02AtanShifted : QI := ⟨((4595695233115683018677939063822869076835396210374951593821974275705398483139349360936031827541518915907183924098497415807982216537966568061419188752665 : Rat) / (1287 * 2 ^ 494)), ((4595695233175560955265131899743497409564658081432308896978201046280466572314854855488471562157194149008118670074841425810134543159742225764329276206823 : Rat) / (1287 * 2 ^ 494))⟩
def q11EdgeS003G024082F02AtanPositive : QI := ⟨((9422616126805191072393135974374351772745570712298618625302257406841768810572868655826018673086454128413906371551364070615069814150652645671322522039194870056205528009 : Rat) / (122737884521484375 * 2 ^ 494)), ((9422616126810901477448784971890882355394395814518731407939306075826973923905672697338410782711893914846789018449698111691079839765382901200503523587572867490789086263 : Rat) / (122737884521484375 * 2 ^ 494))⟩
def q11EdgeS003G024082F02AtanValue : QI := ⟨((412586337109 : Rat) / 274877906944), ((825172674219 : Rat) / 549755813888)⟩
private theorem root158SharedFracBridge_023c5f73add6a769 : q11EdgeS003G024082F02AtanSeries.lo = N3.frac (4595695233115683018677939063822869076835396210374951593821974275705398483139349360936031827541518915907183924098497415807982216537966568061419188752665) (((1287 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS003G024082F02AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_9213b73b0d10b2d8 : q11EdgeS003G024082F02AtanSeries.hi = N3.frac (4595695233175560955265131899743497409564658081432308896978201046280466572314854855488471562157194149008118670074841425810134543159742225764329276206823) (((1287 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS003G024082F02AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G024082F02AtanSeries_exact : atser q11EdgeS003G024082F02AtanRatio = q11EdgeS003G024082F02AtanSeries := by
  refine q11Atser082_exact q11EdgeS003G024082F02AtanRatio q11EdgeS003G024082F02AtanDown q11EdgeS003G024082F02AtanUp q11EdgeS003G024082F02AtanH0 q11EdgeS003G024082F02AtanP6 q11EdgeS003G024082F02AtanSeries
    q11EdgeS003G024082F02AtanDown_exact q11EdgeS003G024082F02AtanUp_exact q11EdgeS003G024082F02AtanH0_exact q11EdgeS003G024082F02AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G024082F02AtanDown = N3.frac (19222110845) (274877906944) := rfl
  have hBridge5 : q11EdgeS003G024082F02AtanUp = N3.frac (76888443381) (1099511627776) := rfl
  have hBridge6 : q11EdgeS003G024082F02AtanH0 = N3.frac (243403668983195033990110308045278886107436384760223408242826587613124837927031877376840618747953557174052718555555599) (((99 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_405db9a7d97f1289
  have hBridge7 : q11EdgeS003G024082F02AtanP6 = N3.frac (2544561357517173717033888344396407068779232982359428152980053687939525118880888343905992778695874685720269449270351806640625) (((1 * 2 ^ 456 : Nat) : Int)) := root158SharedFracBridge_ddeabf16c974534b
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (274877906944 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 274877906943 rfl
  have hInt10 : (0 : Int) * 274877906944 ≤ (19222110845 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 19222110845 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS003G024082F02AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((99 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt14 : (((99 * 2 ^ 418 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 418 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt15 : (19222110845 : Int) * (243403668983195033990110308045278886107436384760223408242826587613124837927031877376840618747953557174052718555555599 : Int) * (((99 * 2 ^ 418 : Nat) : Int) : Int) = (4678732305274663385611442975023446027695272766647083100207299343212589611456066768786078209471548392911686313948478014538371155 : Int) * 274877906944 * ((99 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS003G024082F02AtanDown * q11EdgeS003G024082F02AtanH0) = N3.frac (4678732305274663385611442975023446027695272766647083100207299343212589611456066768786078209471548392911686313948478014538371155) (((99 * 2 ^ 418 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (19222110845 : Int) * (2544561357517173717033888344396407068779232982359428152980053687939525118880888343905992778695874685720269449270351806640625 : Int) * (((1 * 2 ^ 494 : Nat) : Int) : Int) = (48911840466098787179946066377341271295815955220992857587396209063624591491790238098629473451861657753144558017141806799392100830078125 : Int) * 274877906944 * ((1 * 2 ^ 456 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS003G024082F02AtanDown * q11EdgeS003G024082F02AtanP6) = N3.frac (48911840466098787179946066377341271295815955220992857587396209063624591491790238098629473451861657753144558017141806799392100830078125) (((1 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (48911840466098787179946066377341271295815955220992857587396209063624591491790238098629473451861657753144558017141806799392100830078125 : Int) * 1 * (((13 * 2 ^ 494 : Nat) : Int) : Int) = (48911840466098787179946066377341271295815955220992857587396209063624591491790238098629473451861657753144558017141806799392100830078125 : Int) * ((1 * 2 ^ 494 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS003G024082F02AtanDown * q11EdgeS003G024082F02AtanP6) / (13 : Rat)) = N3.frac (48911840466098787179946066377341271295815955220992857587396209063624591491790238098629473451861657753144558017141806799392100830078125) (((13 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((99 * 2 ^ 418 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 418 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt30 : (((13 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((1287 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1287 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1286)
  have hInt32 : ((4678732305274663385611442975023446027695272766647083100207299343212589611456066768786078209471548392911686313948478014538371155 : Int) * ((13 * 2 ^ 494 : Nat) : Int) - (48911840466098787179946066377341271295815955220992857587396209063624591491790238098629473451861657753144558017141806799392100830078125 : Int) * ((99 * 2 ^ 418 : Nat) : Int)) * (((1287 * 2 ^ 494 : Nat) : Int) : Int) = (4595695233115683018677939063822869076835396210374951593821974275705398483139349360936031827541518915907183924098497415807982216537966568061419188752665 : Int) * ((99 * 2 ^ 418 : Nat) : Int) * ((13 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS003G024082F02AtanDown * q11EdgeS003G024082F02AtanH0) - ((q11EdgeS003G024082F02AtanDown * q11EdgeS003G024082F02AtanP6) / (13 : Rat))) = N3.frac (4595695233115683018677939063822869076835396210374951593821974275705398483139349360936031827541518915907183924098497415807982216537966568061419188752665) (((1287 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((99 * 2 ^ 418 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 418 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt35 : (((13 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((1287 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1287 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1286)
  have hInt37 : ((4678732305274663385611442975023446027695272766647083100207299343212589611456066768786078209471548392911686313948478014538371155 : Int) * ((13 * 2 ^ 494 : Nat) : Int) + (48911840466098787179946066377341271295815955220992857587396209063624591491790238098629473451861657753144558017141806799392100830078125 : Int) * ((99 * 2 ^ 418 : Nat) : Int)) * (((1287 * 2 ^ 494 : Nat) : Int) : Int) = (4595695233115692703222351351382730706156538923946668165381108032291200787588743958605147202008662444542927392706732538430469610615712847697383544221415 : Int) * ((99 * 2 ^ 418 : Nat) : Int) * ((13 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS003G024082F02AtanDown * q11EdgeS003G024082F02AtanH0) + ((q11EdgeS003G024082F02AtanDown * q11EdgeS003G024082F02AtanP6) / (13 : Rat))) = N3.frac (4595695233115692703222351351382730706156538923946668165381108032291200787588743958605147202008662444542927392706732538430469610615712847697383544221415) (((1287 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((76888443381 : Int) * 274877906944 - (19222110845 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 274877906944 := rfl
  have hBridge43 : (q11EdgeS003G024082F02AtanUp - q11EdgeS003G024082F02AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((1287 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1287 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1286)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((1287 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1287 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1286)
  have hInt47 : ((4595695233115692703222351351382730706156538923946668165381108032291200787588743958605147202008662444542927392706732538430469610615712847697383544221415 : Int) * 1099511627776 + (1 : Int) * ((1287 * 2 ^ 494 : Nat) : Int)) * (((1287 * 2 ^ 494 : Nat) : Int) : Int) = (4595695233175560955265131899743497409564658081432308896978201046280466572314854855488471562157194149008118670074841425810134543159742225764329276206823 : Int) * ((1287 * 2 ^ 494 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS003G024082F02AtanDown * q11EdgeS003G024082F02AtanH0) + ((q11EdgeS003G024082F02AtanDown * q11EdgeS003G024082F02AtanP6) / (13 : Rat))) + (q11EdgeS003G024082F02AtanUp - q11EdgeS003G024082F02AtanDown)) = N3.frac (4595695233175560955265131899743497409564658081432308896978201046280466572314854855488471562157194149008118670074841425810134543159742225764329276206823) (((1287 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS003G024082F02AtanSeries.lo = N3.frac (4595695233115683018677939063822869076835396210374951593821974275705398483139349360936031827541518915907183924098497415807982216537966568061419188752665) (((1287 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_023c5f73add6a769
  have hBridge52 : q11EdgeS003G024082F02AtanSeries.hi = N3.frac (4595695233175560955265131899743497409564658081432308896978201046280466572314854855488471562157194149008118670074841425810134543159742225764329276206823) (((1287 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_9213b73b0d10b2d8
  have hInt53 : (((1287 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1287 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1286)
  have hInt54 : (((1287 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1287 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1286)
  have hInt55 : (4595695233115683018677939063822869076835396210374951593821974275705398483139349360936031827541518915907183924098497415807982216537966568061419188752665 : Int) * ((1287 * 2 ^ 494 : Nat) : Int) = (4595695233115683018677939063822869076835396210374951593821974275705398483139349360936031827541518915907183924098497415807982216537966568061419188752665 : Int) * ((1287 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS003G024082F02AtanDown * q11EdgeS003G024082F02AtanH0) - ((q11EdgeS003G024082F02AtanDown * q11EdgeS003G024082F02AtanP6) / (13 : Rat))) = q11EdgeS003G024082F02AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((1287 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1287 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1286)
  have hInt58 : (((1287 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1287 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1286)
  have hInt59 : (4595695233175560955265131899743497409564658081432308896978201046280466572314854855488471562157194149008118670074841425810134543159742225764329276206823 : Int) * ((1287 * 2 ^ 494 : Nat) : Int) = (4595695233175560955265131899743497409564658081432308896978201046280466572314854855488471562157194149008118670074841425810134543159742225764329276206823 : Int) * ((1287 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS003G024082F02AtanDown * q11EdgeS003G024082F02AtanH0) + ((q11EdgeS003G024082F02AtanDown * q11EdgeS003G024082F02AtanP6) / (13 : Rat))) + (q11EdgeS003G024082F02AtanUp - q11EdgeS003G024082F02AtanDown)) = q11EdgeS003G024082F02AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_45154142f8c44eec : q11EdgeS003G024082F02AtanShifted.lo = N3.frac (4595695233115683018677939063822869076835396210374951593821974275705398483139349360936031827541518915907183924098497415807982216537966568061419188752665) (((1287 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS003G024082F02AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_8df89028666ab8ca : q11EdgeS003G024082F02AtanShifted.hi = N3.frac (4595695233175560955265131899743497409564658081432308896978201046280466572314854855488471562157194149008118670074841425810134543159742225764329276206823) (((1287 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS003G024082F02AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G024082F02AtanShifted_exact : atanS q11EdgeS003G024082F02AtanReduced = q11EdgeS003G024082F02AtanShifted := by
  refine q11AtanS082_exact q11EdgeS003G024082F02AtanReduced q11EdgeS003G024082F02AtanRatio q11EdgeS003G024082F02AtanIndex q11EdgeS003G024082F02AtanSeries q11EdgeS003G024082F02AtanShifted
    q11EdgeS003G024082F02AtanIndex_exact q11EdgeS003G024082F02AtanRatio_exact q11EdgeS003G024082F02AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G024082F02AtanSeries.lo = N3.frac (4595695233115683018677939063822869076835396210374951593821974275705398483139349360936031827541518915907183924098497415807982216537966568061419188752665) (((1287 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_023c5f73add6a769
  have hBridge5 : q11EdgeS003G024082F02AtanSeries.hi = N3.frac (4595695233175560955265131899743497409564658081432308896978201046280466572314854855488471562157194149008118670074841425810134543159742225764329276206823) (((1287 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_9213b73b0d10b2d8
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((1287 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1287 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1286)
  have hInt8 : (((1287 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1287 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1286)
  have hInt9 : ((0 : Int) * ((1287 * 2 ^ 494 : Nat) : Int) + (4595695233115683018677939063822869076835396210374951593821974275705398483139349360936031827541518915907183924098497415807982216537966568061419188752665 : Int) * 1) * (((1287 * 2 ^ 494 : Nat) : Int) : Int) = (4595695233115683018677939063822869076835396210374951593821974275705398483139349360936031827541518915907183924098497415807982216537966568061419188752665 : Int) * 1 * ((1287 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS003G024082F02AtanSeries.lo) = N3.frac (4595695233115683018677939063822869076835396210374951593821974275705398483139349360936031827541518915907183924098497415807982216537966568061419188752665) (((1287 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1287 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1287 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1286)
  have hInt13 : (((1287 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1287 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1286)
  have hInt14 : ((0 : Int) * ((1287 * 2 ^ 494 : Nat) : Int) + (4595695233175560955265131899743497409564658081432308896978201046280466572314854855488471562157194149008118670074841425810134543159742225764329276206823 : Int) * 1) * (((1287 * 2 ^ 494 : Nat) : Int) : Int) = (4595695233175560955265131899743497409564658081432308896978201046280466572314854855488471562157194149008118670074841425810134543159742225764329276206823 : Int) * 1 * ((1287 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS003G024082F02AtanSeries.hi) = N3.frac (4595695233175560955265131899743497409564658081432308896978201046280466572314854855488471562157194149008118670074841425810134543159742225764329276206823) (((1287 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS003G024082F02AtanShifted.lo = N3.frac (4595695233115683018677939063822869076835396210374951593821974275705398483139349360936031827541518915907183924098497415807982216537966568061419188752665) (((1287 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_45154142f8c44eec
  have hBridge17 : q11EdgeS003G024082F02AtanShifted.hi = N3.frac (4595695233175560955265131899743497409564658081432308896978201046280466572314854855488471562157194149008118670074841425810134543159742225764329276206823) (((1287 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_8df89028666ab8ca
  have hInt18 : (((1287 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1287 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1286)
  have hInt19 : (((1287 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1287 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1286)
  have hInt20 : (4595695233115683018677939063822869076835396210374951593821974275705398483139349360936031827541518915907183924098497415807982216537966568061419188752665 : Int) * ((1287 * 2 ^ 494 : Nat) : Int) = (4595695233115683018677939063822869076835396210374951593821974275705398483139349360936031827541518915907183924098497415807982216537966568061419188752665 : Int) * ((1287 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS003G024082F02AtanSeries.lo) = q11EdgeS003G024082F02AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((1287 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1287 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1286)
  have hInt23 : (((1287 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1287 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1286)
  have hInt24 : (4595695233175560955265131899743497409564658081432308896978201046280466572314854855488471562157194149008118670074841425810134543159742225764329276206823 : Int) * ((1287 * 2 ^ 494 : Nat) : Int) = (4595695233175560955265131899743497409564658081432308896978201046280466572314854855488471562157194149008118670074841425810134543159742225764329276206823 : Int) * ((1287 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS003G024082F02AtanSeries.hi) = q11EdgeS003G024082F02AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS003G024082F02AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_341430aa29dea8de : q11EdgeS003G024082F02AtanPositive.lo = N3.frac (9422616126805191072393135974374351772745570712298618625302257406841768810572868655826018673086454128413906371551364070615069814150652645671322522039194870056205528009) (((122737884521484375 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS003G024082F02AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_4bc773cfb2da46ce : q11EdgeS003G024082F02AtanPositive.hi = N3.frac (9422616126810901477448784971890882355394395814518731407939306075826973923905672697338410782711893914846789018449698111691079839765382901200503523587572867490789086263) (((122737884521484375 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS003G024082F02AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G024082F02AtanPositive_exact : atanP q11EdgeS003G024082F02AtanMagnitude = q11EdgeS003G024082F02AtanPositive := by
  refine q11AtanP082_exact q11EdgeS003G024082F02AtanMagnitude q11EdgeS003G024082F02AtanReduced q11EdgeS003G024082F02AtanShifted q11EdgeS003G024082F02AtanPositive
    q11EdgeS003G024082F02AtanReduced_exact q11EdgeS003G024082F02AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G024082F02AtanMagnitude = N3.frac (24801569494399712236301) (1734364624850000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (1734364624850000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1734364624849999999999 rfl
  have hInt7 : (1 : Int) * 1734364624850000000000 < (24801569494399712236301 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 23067204869549712236300 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS003G024082F02AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS003G024082F02AtanShifted.lo = N3.frac (4595695233115683018677939063822869076835396210374951593821974275705398483139349360936031827541518915907183924098497415807982216537966568061419188752665) (((1287 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_45154142f8c44eec
  have hBridge24 : q11EdgeS003G024082F02AtanShifted.hi = N3.frac (4595695233175560955265131899743497409564658081432308896978201046280466572314854855488471562157194149008118670074841425810134543159742225764329276206823) (((1287 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_8df89028666ab8ca
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((1287 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1287 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1286)
  have hInt32 : (((122737884521484375 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 122737884521484375 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 122737884521484374)
  have hInt33 : ((157079632679489661923 : Int) * ((1287 * 2 ^ 494 : Nat) : Int) - (4595695233175560955265131899743497409564658081432308896978201046280466572314854855488471562157194149008118670074841425810134543159742225764329276206823 : Int) * 100000000000000000000) * (((122737884521484375 * 2 ^ 494 : Nat) : Int) : Int) = (9422616126805191072393135974374351772745570712298618625302257406841768810572868655826018673086454128413906371551364070615069814150652645671322522039194870056205528009 : Int) * 100000000000000000000 * ((1287 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS003G024082F02AtanShifted.hi) = N3.frac (9422616126805191072393135974374351772745570712298618625302257406841768810572868655826018673086454128413906371551364070615069814150652645671322522039194870056205528009) (((122737884521484375 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((1287 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1287 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1286)
  have hInt42 : (((122737884521484375 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 122737884521484375 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 122737884521484374)
  have hInt43 : ((314159265358979323847 : Int) * ((1287 * 2 ^ 494 : Nat) : Int) - (4595695233115683018677939063822869076835396210374951593821974275705398483139349360936031827541518915907183924098497415807982216537966568061419188752665 : Int) * 200000000000000000000) * (((122737884521484375 * 2 ^ 494 : Nat) : Int) : Int) = (9422616126810901477448784971890882355394395814518731407939306075826973923905672697338410782711893914846789018449698111691079839765382901200503523587572867490789086263 : Int) * 200000000000000000000 * ((1287 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS003G024082F02AtanShifted.lo) = N3.frac (9422616126810901477448784971890882355394395814518731407939306075826973923905672697338410782711893914846789018449698111691079839765382901200503523587572867490789086263) (((122737884521484375 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS003G024082F02AtanPositive.lo = N3.frac (9422616126805191072393135974374351772745570712298618625302257406841768810572868655826018673086454128413906371551364070615069814150652645671322522039194870056205528009) (((122737884521484375 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_341430aa29dea8de
  have hBridge46 : q11EdgeS003G024082F02AtanPositive.hi = N3.frac (9422616126810901477448784971890882355394395814518731407939306075826973923905672697338410782711893914846789018449698111691079839765382901200503523587572867490789086263) (((122737884521484375 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_4bc773cfb2da46ce
  have hInt47 : (((122737884521484375 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 122737884521484375 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 122737884521484374)
  have hInt48 : (((122737884521484375 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 122737884521484375 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 122737884521484374)
  have hInt49 : (9422616126805191072393135974374351772745570712298618625302257406841768810572868655826018673086454128413906371551364070615069814150652645671322522039194870056205528009 : Int) * ((122737884521484375 * 2 ^ 494 : Nat) : Int) = (9422616126805191072393135974374351772745570712298618625302257406841768810572868655826018673086454128413906371551364070615069814150652645671322522039194870056205528009 : Int) * ((122737884521484375 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS003G024082F02AtanShifted.hi) = q11EdgeS003G024082F02AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((122737884521484375 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 122737884521484375 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 122737884521484374)
  have hInt52 : (((122737884521484375 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 122737884521484375 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 122737884521484374)
  have hInt53 : (9422616126810901477448784971890882355394395814518731407939306075826973923905672697338410782711893914846789018449698111691079839765382901200503523587572867490789086263 : Int) * ((122737884521484375 * 2 ^ 494 : Nat) : Int) = (9422616126810901477448784971890882355394395814518731407939306075826973923905672697338410782711893914846789018449698111691079839765382901200503523587572867490789086263 : Int) * ((122737884521484375 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS003G024082F02AtanShifted.lo) = q11EdgeS003G024082F02AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS003G024082F02AtanValue_exact : atanI q11EdgeS003G024082F02AtanArgument = q11EdgeS003G024082F02AtanValue := by
  refine q11AtanI082_exact q11EdgeS003G024082F02AtanArgument q11EdgeS003G024082F02AtanMagnitude q11EdgeS003G024082F02AtanPositive q11EdgeS003G024082F02AtanValue
    q11EdgeS003G024082F02AtanMagnitude_exact q11EdgeS003G024082F02AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G024082F02AtanArgument = N3.frac (24801569494399712236301) (1734364624850000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (1734364624850000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1734364624849999999999 rfl
  have hInt7 : (0 : Int) * 1734364624850000000000 ≤ (24801569494399712236301 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 24801569494399712236301 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS003G024082F02AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS003G024082F02AtanPositive.lo = N3.frac (9422616126805191072393135974374351772745570712298618625302257406841768810572868655826018673086454128413906371551364070615069814150652645671322522039194870056205528009) (((122737884521484375 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_341430aa29dea8de
  have hBridge10 : q11EdgeS003G024082F02AtanPositive.hi = N3.frac (9422616126810901477448784971890882355394395814518731407939306075826973923905672697338410782711893914846789018449698111691079839765382901200503523587572867490789086263) (((122737884521484375 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_4bc773cfb2da46ce
  have hInt11 : 0 < ((122737884521484375 * 2 ^ 494) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 122737884521484375 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 122737884521484374)
  have hInt12 : (1650345348436 : Int) * ((122737884521484375 * 2 ^ 494 : Nat) : Int) ≤ (9422616126805191072393135974374351772745570712298618625302257406841768810572868655826018673086454128413906371551364070615069814150652645671322522039194870056205528009 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 1244395106402378079390733176729470015786272647611392326494142235007322599344050494918262532113180663692677274515495674384723278644224571559903299167340711185150377984 rfl
  have hInt13 : (9422616126805191072393135974374351772745570712298618625302257406841768810572868655826018673086454128413906371551364070615069814150652645671322522039194870056205528009 : Int) * 1099511627776 < ((1650345348436 : Int)+1) * ((122737884521484375 * 2 ^ 494 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 5033246118998687548403197502557725352180048929903948097186693713489323381688821931792415522016060222061537194786457956344091634948344214673214601632659288814849622015 rfl
  have hBridge14 : (rdn q11EdgeS003G024082F02AtanPositive.lo) = N3.frac (1650345348436) 1099511627776 := root129_rdn_cert (1650345348436 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((122737884521484375 * 2 ^ 494) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 122737884521484375 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 122737884521484374)
  have hInt16 : ((1650345348438 : Int)-1) * ((122737884521484375 * 2 ^ 494 : Nat) : Int) < (9422616126810901477448784971890882355394395814518731407939306075826973923905672697338410782711893914846789018449698111691079839765382901200503523587572867490789086263 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 1245410638998241575099924893737664563785748153662303743270386508300608720032903398053521718676539441109161891289371850603426665097883065917853770209460923726810841087 rfl
  have hInt17 : (9422616126810901477448784971890882355394395814518731407939306075826973923905672697338410782711893914846789018449698111691079839765382901200503523587572867490789086263 : Int) * 1099511627776 ≤ (1650345348438 : Int) * ((122737884521484375 * 2 ^ 494 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 5032230586402824052694005785549530804180573423853036680410449440196037260999969028657156335452701444645052578012581780125388248494685720315264130590539076273189158912 rfl
  have hBridge18 : (rup q11EdgeS003G024082F02AtanPositive.hi) = N3.frac (1650345348438) 1099511627776 := root129_rup_cert (1650345348438 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS003G024082F02AtanValue.lo = N3.frac (412586337109) (274877906944) := rfl
  have hBridge20 : q11EdgeS003G024082F02AtanValue.hi = N3.frac (825172674219) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1650345348436 : Int) * 274877906944 = (412586337109 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS003G024082F02AtanPositive.lo) = q11EdgeS003G024082F02AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1650345348438 : Int) * 549755813888 = (825172674219 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS003G024082F02AtanPositive.hi) = q11EdgeS003G024082F02AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS003G024082F02 : EV := ⟨⟨((457308431637 : Rat) / 137438953472), ((1829233726663 : Rat) / 549755813888)⟩, ⟨((1738573472097 : Rat) / 1099511627776), ((108660842009 : Rat) / 68719476736)⟩, ⟨((412586337109 : Rat) / 274877906944), ((825172674219 : Rat) / 549755813888)⟩⟩
theorem q11EdgeS003G024082F02AtU_exact : edge q11EdgeS003G024082F02U q11EdgeS003G024082Y = q11EdgeS003G024082F02 := by
  refine q11Edge082_exact q11EdgeS003G024082F02U q11EdgeS003G024082Y q11EdgeS003G024082F02LogArgument q11EdgeS003G024082F02AtanArgument q11EdgeS003G024082F02LogValue q11EdgeS003G024082F02AtanValue q11EdgeS003G024082F02
    q11EdgeS003G024082F02LogArgument_exact q11EdgeS003G024082F02AtanArgument_exact q11EdgeS003G024082F02LogValue_exact q11EdgeS003G024082F02AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G024082F02U = N3.frac (24801569494399712236301) (5114720186568947245000) := rfl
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
  have hInt18 : (0 : Int) * 5114720186568947245000 ≤ (24801569494399712236301 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 24801569494399712236301 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS003G024082F02U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (1022944037313789449 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1022944037313789448 rfl
  have hInt22 : (0 : Int) * 1022944037313789449 ≤ (346872924970000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 346872924970000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS003G024082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS003G024082F02LogValue.lo = N3.frac (1738573472097) (549755813888) := rfl
  have hBridge25 : q11EdgeS003G024082F02LogValue.hi = N3.frac (108660842009) (34359738368) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (1738573472097 : Int) * (1099511627776 : Int) = (1738573472097 : Int) * 2 * 549755813888 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G024082F02LogValue.lo) = N3.frac (1738573472097) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (108660842009 : Int) * (68719476736 : Int) = (108660842009 : Int) * 2 * 34359738368 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G024082F02LogValue.hi) = N3.frac (108660842009) (68719476736) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS003G024082F02AtanValue.lo = N3.frac (412586337109) (274877906944) := rfl
  have hBridge37 : q11EdgeS003G024082F02AtanValue.hi = N3.frac (825172674219) (549755813888) := rfl
  have hInt38 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((1738573472097 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (639061844321 : Int) * 1099511627776 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G024082F02LogValue.lo) - (1 : Rat)) = N3.frac (639061844321) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (5114720186568947245000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (5623694317953189597804620677120000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (24801569494399712236301 : Int) * (639061844321 : Int) * (5623694317953189597804620677120000 : Int) = (15849736743146531582502188426896621 : Int) * 5114720186568947245000 * 1099511627776 := rfl
  have hBridge47 : (q11EdgeS003G024082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G024082F02LogValue.lo) - (1 : Rat))) = N3.frac (15849736743146531582502188426896621) (5623694317953189597804620677120000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (1022944037313789449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (2196755592950464686642429952 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (346872924970000000 : Int) * (412586337109 : Int) * (2196755592950464686642429952 : Int) = (1118086168403572528997890625 : Int) * 1022944037313789449 * 274877906944 := rfl
  have hBridge52 : (q11EdgeS003G024082Y * q11EdgeS003G024082F02AtanValue.lo) = N3.frac (1118086168403572528997890625) (2196755592950464686642429952) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (5623694317953189597804620677120000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2196755592950464686642429952 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (5623694317953189597804620677120000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((15849736743146531582502188426896621 : Int) * 2196755592950464686642429952 + (1118086168403572528997890625 : Int) * 5623694317953189597804620677120000) * (5623694317953189597804620677120000 : Int) = (18712037334259677256736788426896621 : Int) * 5623694317953189597804620677120000 * 2196755592950464686642429952 := rfl
  have hBridge57 : ((q11EdgeS003G024082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G024082F02LogValue.lo) - (1 : Rat))) + (q11EdgeS003G024082Y * q11EdgeS003G024082F02AtanValue.lo)) = N3.frac (18712037334259677256736788426896621) (5623694317953189597804620677120000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((108660842009 : Int) * 1 - (1 : Int) * 68719476736) * (68719476736 : Int) = (39941365273 : Int) * 68719476736 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G024082F02LogValue.hi) - (1 : Rat)) = N3.frac (39941365273) (68719476736) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (5114720186568947245000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (351480894872074349862788792320000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (24801569494399712236301 : Int) * (39941365273 : Int) * (351480894872074349862788792320000 : Int) = (990608546519512834296185931375173 : Int) * 5114720186568947245000 * 68719476736 := rfl
  have hBridge67 : (q11EdgeS003G024082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G024082F02LogValue.hi) - (1 : Rat))) = N3.frac (990608546519512834296185931375173) (351480894872074349862788792320000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (1022944037313789449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (4393511185900929373284859904 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (346872924970000000 : Int) * (825172674219 : Int) * (4393511185900929373284859904 : Int) = (2236172336809855002722109375 : Int) * 1022944037313789449 * 549755813888 := rfl
  have hBridge72 : (q11EdgeS003G024082Y * q11EdgeS003G024082F02AtanValue.hi) = N3.frac (2236172336809855002722109375) (4393511185900929373284859904) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (351480894872074349862788792320000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (4393511185900929373284859904 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (351480894872074349862788792320000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((990608546519512834296185931375173 : Int) * 4393511185900929373284859904 + (2236172336809855002722109375 : Int) * 351480894872074349862788792320000) * (351480894872074349862788792320000 : Int) = (1169502333464301234513954681375173 : Int) * 351480894872074349862788792320000 * 4393511185900929373284859904 := rfl
  have hBridge77 : ((q11EdgeS003G024082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G024082F02LogValue.hi) - (1 : Rat))) + (q11EdgeS003G024082Y * q11EdgeS003G024082F02AtanValue.hi)) = N3.frac (1169502333464301234513954681375173) (351480894872074349862788792320000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (5623694317953189597804620677120000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (3658467453096 : Int) * 5623694317953189597804620677120000 ≤ (18712037334259677256736788426896621 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4489176805201303596036775420624896 rfl
  have hInt80 : (18712037334259677256736788426896621 : Int) * 1099511627776 < ((3658467453096 : Int)+1) * 5623694317953189597804620677120000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1134517512751886001767845256495103 rfl
  have hBridge81 : (rdn ((q11EdgeS003G024082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G024082F02LogValue.lo) - (1 : Rat))) + (q11EdgeS003G024082Y * q11EdgeS003G024082F02AtanValue.lo))) = N3.frac (3658467453096) 1099511627776 := root129_rdn_cert (3658467453096 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (351480894872074349862788792320000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((3658467453326 : Int)-1) * 351480894872074349862788792320000 < (1169502333464301234513954681375173 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 134309144272647684609176919605247 rfl
  have hInt84 : (1169502333464301234513954681375173 : Int) * 1099511627776 ≤ (3658467453326 : Int) * 351480894872074349862788792320000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 217171750599426665253611872714752 rfl
  have hBridge85 : (rup ((q11EdgeS003G024082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G024082F02LogValue.hi) - (1 : Rat))) + (q11EdgeS003G024082Y * q11EdgeS003G024082F02AtanValue.hi))) = N3.frac (3658467453326) 1099511627776 := root129_rup_cert (3658467453326 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS003G024082F02.g.lo = N3.frac (457308431637) (137438953472) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (3658467453096 : Int) * 137438953472 = (457308431637 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS003G024082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G024082F02LogValue.lo) - (1 : Rat))) + (q11EdgeS003G024082Y * q11EdgeS003G024082F02AtanValue.lo))) = q11EdgeS003G024082F02.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS003G024082F02.g.hi = N3.frac (1829233726663) (549755813888) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (3658467453326 : Int) * 549755813888 = (1829233726663 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS003G024082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G024082F02LogValue.hi) - (1 : Rat))) + (q11EdgeS003G024082Y * q11EdgeS003G024082F02AtanValue.hi))) = q11EdgeS003G024082F02.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS003G024082F02.l.lo = N3.frac (1738573472097) (1099511627776) := rfl
  have hInt97 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (1738573472097 : Int) * 1099511627776 = (1738573472097 : Int) * 1099511627776 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G024082F02LogValue.lo) = q11EdgeS003G024082F02.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS003G024082F02.l.hi = N3.frac (108660842009) (68719476736) := rfl
  have hInt102 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (108660842009 : Int) * 68719476736 = (108660842009 : Int) * 68719476736 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G024082F02LogValue.hi) = q11EdgeS003G024082F02.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS003G024082F02.a.lo = N3.frac (412586337109) (274877906944) := rfl
  have hInt107 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (412586337109 : Int) * 274877906944 = (412586337109 : Int) * 274877906944 := rfl
  have hBridge110 : q11EdgeS003G024082F02AtanValue.lo = q11EdgeS003G024082F02.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS003G024082F02.a.hi = N3.frac (825172674219) (549755813888) := rfl
  have hInt112 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (825172674219 : Int) * 549755813888 = (825172674219 : Int) * 549755813888 := rfl
  have hBridge115 : q11EdgeS003G024082F02AtanValue.hi = q11EdgeS003G024082F02.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS003G024082F02_exact : edge (q11EdgeS003G024082X + frequencyEdge 2) q11EdgeS003G024082Y = q11EdgeS003G024082F02 := by
  rw [q11EdgeS003G024082F02U_exact]
  exact q11EdgeS003G024082F02AtU_exact

end Li2Lean.P0.Q11Data
end
