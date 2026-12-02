/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S002G002.Coordinates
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
def q11EdgeS002G002082E0U : Rat := ((481159399802729526169 : Rat) / 200802930740815405000)
def q11EdgeS002G002082E0LogArgument : Rat := ((232356497838104927458536317045507255816561 : Rat) / 40321816994100708375080764285314025000000)
def q11EdgeS002G002082E0AtanArgument : Rat := ((481159399802729526169 : Rat) / 29019473110000000000)
theorem q11EdgeS002G002082E0U_exact : q11EdgeS002G002082X = q11EdgeS002G002082E0U := by
  have hBridge1 : q11EdgeS002G002082X = N3.frac (481159399802729526169) (200802930740815405000) := rfl
  have hBridge2 : q11EdgeS002G002082E0U = N3.frac (481159399802729526169) (200802930740815405000) := rfl
  have hInt3 : (200802930740815405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (200802930740815405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (481159399802729526169 : Int) * 200802930740815405000 = (481159399802729526169 : Int) * 200802930740815405000 := rfl
  have hBridge6 : q11EdgeS002G002082X = q11EdgeS002G002082E0U := by simpa only [hBridge1, hBridge2] using N3.eq hInt3 hInt4 hInt5
  exact hBridge6
theorem q11EdgeS002G002082E0LogArgument_exact : q11EdgeS002G002082E0U ^ 2 + q11EdgeS002G002082Y ^ 2 = q11EdgeS002G002082E0LogArgument := by
  have hBridge1 : q11EdgeS002G002082E0U = N3.frac (481159399802729526169) (200802930740815405000) := rfl
  have hInt2 : (200802930740815405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (200802930740815405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (40321816994100708375080764285314025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (481159399802729526169 : Int) * (481159399802729526169 : Int) * (40321816994100708375080764285314025000000 : Int) = (231514368018522914386436317045507255816561 : Int) * 200802930740815405000 * 200802930740815405000 := rfl
  have hBridge6 : (q11EdgeS002G002082E0U * q11EdgeS002G002082E0U) = N3.frac (231514368018522914386436317045507255816561) (40321816994100708375080764285314025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G002082E0U ^ 2) = (q11EdgeS002G002082E0U * q11EdgeS002G002082E0U) := pow_two q11EdgeS002G002082E0U
  have hBridge8 : (q11EdgeS002G002082E0U ^ 2) = N3.frac (231514368018522914386436317045507255816561) (40321816994100708375080764285314025000000) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G002082Y = N3.frac (5803894622000000) (40160586148163081) := rfl
  have hInt10 : (40160586148163081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (40160586148163081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1612872679764028335003230571412561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (5803894622000000 : Int) * (5803894622000000 : Int) * (1612872679764028335003230571412561 : Int) = (33685192783280522884000000000000 : Int) * 40160586148163081 * 40160586148163081 := rfl
  have hBridge14 : (q11EdgeS002G002082Y * q11EdgeS002G002082Y) = N3.frac (33685192783280522884000000000000) (1612872679764028335003230571412561) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS002G002082Y ^ 2) = (q11EdgeS002G002082Y * q11EdgeS002G002082Y) := pow_two q11EdgeS002G002082Y
  have hBridge16 : (q11EdgeS002G002082Y ^ 2) = N3.frac (33685192783280522884000000000000) (1612872679764028335003230571412561) := hBridge15.trans hBridge14
  have hInt17 : (40321816994100708375080764285314025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1612872679764028335003230571412561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (40321816994100708375080764285314025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((231514368018522914386436317045507255816561 : Int) * 1612872679764028335003230571412561 + (33685192783280522884000000000000 : Int) * 40321816994100708375080764285314025000000) * (40321816994100708375080764285314025000000 : Int) = (232356497838104927458536317045507255816561 : Int) * 40321816994100708375080764285314025000000 * 1612872679764028335003230571412561 := rfl
  have hBridge21 : ((q11EdgeS002G002082E0U ^ 2) + (q11EdgeS002G002082Y ^ 2)) = N3.frac (232356497838104927458536317045507255816561) (40321816994100708375080764285314025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS002G002082E0LogArgument = N3.frac (232356497838104927458536317045507255816561) (40321816994100708375080764285314025000000) := rfl
  have hInt23 : (40321816994100708375080764285314025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (40321816994100708375080764285314025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (232356497838104927458536317045507255816561 : Int) * 40321816994100708375080764285314025000000 = (232356497838104927458536317045507255816561 : Int) * 40321816994100708375080764285314025000000 := rfl
  have hBridge26 : ((q11EdgeS002G002082E0U ^ 2) + (q11EdgeS002G002082Y ^ 2)) = q11EdgeS002G002082E0LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS002G002082E0AtanArgument_exact : q11EdgeS002G002082E0U / q11EdgeS002G002082Y = q11EdgeS002G002082E0AtanArgument := by
  have hBridge1 : q11EdgeS002G002082E0U = N3.frac (481159399802729526169) (200802930740815405000) := rfl
  have hBridge2 : q11EdgeS002G002082Y = N3.frac (5803894622000000) (40160586148163081) := rfl
  have hInt3 : (200802930740815405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (40160586148163081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (29019473110000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5803894622000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (481159399802729526169 : Int) * 40160586148163081 * (29019473110000000000 : Int) = (481159399802729526169 : Int) * 200802930740815405000 * (5803894622000000 : Int) := rfl
  have hBridge8 : (q11EdgeS002G002082E0U / q11EdgeS002G002082Y) = N3.frac (481159399802729526169) (29019473110000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS002G002082E0AtanArgument = N3.frac (481159399802729526169) (29019473110000000000) := rfl
  have hInt10 : (29019473110000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (29019473110000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (481159399802729526169 : Int) * 29019473110000000000 = (481159399802729526169 : Int) * 29019473110000000000 := rfl
  have hBridge13 : (q11EdgeS002G002082E0U / q11EdgeS002G002082Y) = q11EdgeS002G002082E0AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS002G002082E0LogK : Int := 3
def q11EdgeS002G002082E0LogDown : Rat := ((395999439955 : Rat) / 549755813888)
def q11EdgeS002G002082E0LogUp : Rat := ((791998879911 : Rat) / 1099511627776)
def q11EdgeS002G002082E0LogY : Rat := ((-153756373933 : Rat) / 945755253843)
theorem q11EdgeS002G002082E0LogK_exact : logRed q11EdgeS002G002082E0LogArgument = q11EdgeS002G002082E0LogK := by
  have hBridge1 : q11EdgeS002G002082E0LogArgument = N3.frac (232356497838104927458536317045507255816561) (40321816994100708375080764285314025000000) := rfl
  have hInt2 : (40321816994100708375080764285314025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (-19778687586210615064302587632049571638959 : Int) * 232356497838104927458536317045507255816561 + (113975681701999573326071738812909168604985 : Int) * 40321816994100708375080764285314025000000 = 1 := rfl
  have hBridge4 : q11EdgeS002G002082E0LogArgument.num = (232356497838104927458536317045507255816561 : Int) ∧ q11EdgeS002G002082E0LogArgument.den = (40321816994100708375080764285314025000000 : Nat) := N3.canonical hInt2 (-19778687586210615064302587632049571638959) (113975681701999573326071738812909168604985) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 137 ≤ 232356497838104927458536317045507255816561 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (232356497838104927458536317045507255816561 : Nat) < 2 ^ (137 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 232356497838104927458536317045507255816561 = 137 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 134 ≤ 40321816994100708375080764285314025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (40321816994100708375080764285314025000000 : Nat) < 2 ^ (134 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 40321816994100708375080764285314025000000 = 134 := N3.log2 hInt8 hInt9
  have hBridge11 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt12 : 0 ≤ (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3 rfl
  have hInt13 : ((2 : Int) ^ 3) = 8 := rfl
  have hBridge14 : pow2z (3 : Int) = (8 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (3 : Int) = (8 : Rat) := hBridge14
  have hBridge16 : pow2z (3 : Int) = N3.frac (8) (1) := hBridge15.trans hBridge11
  have hInt17 : (40321816994100708375080764285314025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (322574535952805667000646114282512200000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (232356497838104927458536317045507255816561 : Int) * 1 * (322574535952805667000646114282512200000000 : Int) = (232356497838104927458536317045507255816561 : Int) * 40321816994100708375080764285314025000000 * (8 : Int) := rfl
  have hBridge22 : (q11EdgeS002G002082E0LogArgument / pow2z (3 : Int)) = N3.frac (232356497838104927458536317045507255816561) (322574535952805667000646114282512200000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (322574535952805667000646114282512200000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 322574535952805667000646114282512199999999 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (232356497838104927458536317045507255816561 : Int) * 3 ≤ (4 : Int) * 322574535952805667000646114282512200000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 593228650296907885626975505993527032550317 rfl
  have hBridge42 : (q11EdgeS002G002082E0LogArgument / pow2z (3 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (322574535952805667000646114282512200000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 322574535952805667000646114282512199999999 rfl
  have hInt45 : (2 : Int) * 322574535952805667000646114282512200000000 ≤ (232356497838104927458536317045507255816561 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 51920421608703448374316722571497367449683 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS002G002082E0LogArgument / pow2z (3 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (137 : Int) - 134 = 3 := rfl
  have he : (Nat.log2 q11EdgeS002G002082E0LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS002G002082E0LogArgument.den : Int) = 3 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 232356497838104927458536317045507255816561 : Int) - (Nat.log2 40321816994100708375080764285314025000000 : Int)) = 3
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS002G002082E0LogArgument (3) he hBridge42 hBridge46
theorem q11EdgeS002G002082E0LogDown_exact : rdn (q11EdgeS002G002082E0LogArgument / pow2z q11EdgeS002G002082E0LogK) = q11EdgeS002G002082E0LogDown := by
  have hBridge1 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt2 : 0 ≤ (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3 rfl
  have hInt3 : ((2 : Int) ^ 3) = 8 := rfl
  have hBridge4 : pow2z (3 : Int) = (8 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (3 : Int) = (8 : Rat) := hBridge4
  have hBridge6 : pow2z (3 : Int) = N3.frac (8) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS002G002082E0LogK = pow2z (3 : Int) := by simp only [q11EdgeS002G002082E0LogK]
  have hBridge8 : pow2z q11EdgeS002G002082E0LogK = N3.frac (8) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G002082E0LogArgument = N3.frac (232356497838104927458536317045507255816561) (40321816994100708375080764285314025000000) := rfl
  have hInt10 : (40321816994100708375080764285314025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (322574535952805667000646114282512200000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (232356497838104927458536317045507255816561 : Int) * 1 * (322574535952805667000646114282512200000000 : Int) = (232356497838104927458536317045507255816561 : Int) * 40321816994100708375080764285314025000000 * (8 : Int) := rfl
  have hBridge15 : (q11EdgeS002G002082E0LogArgument / pow2z q11EdgeS002G002082E0LogK) = N3.frac (232356497838104927458536317045507255816561) (322574535952805667000646114282512200000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (322574535952805667000646114282512200000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (791998879910 : Int) * 322574535952805667000646114282512200000000 ≤ (232356497838104927458536317045507255816561 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 195260822609492943074182209575927168398336 rfl
  have hInt18 : (232356497838104927458536317045507255816561 : Int) * 1099511627776 < ((791998879910 : Int)+1) * 322574535952805667000646114282512200000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 127313713343312723926463904706585031601663 rfl
  have hBridge19 : (rdn (q11EdgeS002G002082E0LogArgument / pow2z q11EdgeS002G002082E0LogK)) = N3.frac (791998879910) 1099511627776 := root129_rdn_cert (791998879910 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS002G002082E0LogDown = N3.frac (395999439955) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (791998879910 : Int) * 549755813888 = (395999439955 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS002G002082E0LogArgument / pow2z q11EdgeS002G002082E0LogK)) = q11EdgeS002G002082E0LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS002G002082E0LogUp_exact : rup (q11EdgeS002G002082E0LogArgument / pow2z q11EdgeS002G002082E0LogK) = q11EdgeS002G002082E0LogUp := by
  have hBridge1 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt2 : 0 ≤ (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3 rfl
  have hInt3 : ((2 : Int) ^ 3) = 8 := rfl
  have hBridge4 : pow2z (3 : Int) = (8 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (3 : Int) = (8 : Rat) := hBridge4
  have hBridge6 : pow2z (3 : Int) = N3.frac (8) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS002G002082E0LogK = pow2z (3 : Int) := by simp only [q11EdgeS002G002082E0LogK]
  have hBridge8 : pow2z q11EdgeS002G002082E0LogK = N3.frac (8) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G002082E0LogArgument = N3.frac (232356497838104927458536317045507255816561) (40321816994100708375080764285314025000000) := rfl
  have hInt10 : (40321816994100708375080764285314025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (322574535952805667000646114282512200000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (232356497838104927458536317045507255816561 : Int) * 1 * (322574535952805667000646114282512200000000 : Int) = (232356497838104927458536317045507255816561 : Int) * 40321816994100708375080764285314025000000 * (8 : Int) := rfl
  have hBridge15 : (q11EdgeS002G002082E0LogArgument / pow2z q11EdgeS002G002082E0LogK) = N3.frac (232356497838104927458536317045507255816561) (322574535952805667000646114282512200000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (322574535952805667000646114282512200000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((791998879911 : Int)-1) * 322574535952805667000646114282512200000000 < (232356497838104927458536317045507255816561 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 195260822609492943074182209575927168398335 rfl
  have hInt18 : (232356497838104927458536317045507255816561 : Int) * 1099511627776 ≤ (791998879911 : Int) * 322574535952805667000646114282512200000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 127313713343312723926463904706585031601664 rfl
  have hBridge19 : (rup (q11EdgeS002G002082E0LogArgument / pow2z q11EdgeS002G002082E0LogK)) = N3.frac (791998879911) 1099511627776 := root129_rup_cert (791998879911 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS002G002082E0LogUp = N3.frac (791998879911) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (791998879911 : Int) * 1099511627776 = (791998879911 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS002G002082E0LogArgument / pow2z q11EdgeS002G002082E0LogK)) = q11EdgeS002G002082E0LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS002G002082E0LogY_exact : logCoordinate q11EdgeS002G002082E0LogDown = q11EdgeS002G002082E0LogY := by
  have hBridge1 : q11EdgeS002G002082E0LogDown = N3.frac (395999439955) (549755813888) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((395999439955 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (-153756373933 : Int) * 549755813888 * 1 := rfl
  have hBridge7 : (q11EdgeS002G002082E0LogDown - (1 : Rat)) = N3.frac (-153756373933) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((395999439955 : Int) * 1 + (1 : Int) * 549755813888) * (549755813888 : Int) = (945755253843 : Int) * 549755813888 * 1 := rfl
  have hBridge13 : (q11EdgeS002G002082E0LogDown + (1 : Rat)) = N3.frac (945755253843) (549755813888) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (945755253843 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (945755253843 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-153756373933 : Int) * 549755813888 * (945755253843 : Int) = (-153756373933 : Int) * 549755813888 * (945755253843 : Int) := rfl
  have hBridge19 : ((q11EdgeS002G002082E0LogDown - (1 : Rat)) / (q11EdgeS002G002082E0LogDown + (1 : Rat))) = N3.frac (-153756373933) (945755253843) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS002G002082E0LogDown = ((q11EdgeS002G002082E0LogDown - (1 : Rat)) / (q11EdgeS002G002082E0LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS002G002082E0LogDown = N3.frac (-153756373933) (945755253843) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS002G002082E0LogY = N3.frac (-153756373933) (945755253843) := rfl
  have hInt23 : (945755253843 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (945755253843 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-153756373933 : Int) * 945755253843 = (-153756373933 : Int) * 945755253843 := rfl
  have hBridge26 : logCoordinate q11EdgeS002G002082E0LogDown = q11EdgeS002G002082E0LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS002G002082E0LogH0 : Rat := ((74130662808713643870099743343061388681684266030056420982309476534331495059608069168222546869691332202482945016062282766116 : Rat) / 73472886199008650671588670118932118330525689456238279780645625092973653526374705515000703693949548743432796161972679341955)
def q11EdgeS002G002082E0LogH1 : Rat := ((27823526203603196858936950614232858110799192498771515157156905631503270110064396798199206903673849 : Rat) / 82142813747519293313419804964573901507195553601219953253680002918492921145017556803961730183334795)
def q11EdgeS002G002082E0LogH2 : Rat := ((18721199021528927796474939109985812713482443925119464952871379676221741856 : Rat) / 91835807730262894915041310480141517485172429645428518706566191822936975955)
def q11EdgeS002G002082E0LogH3 : Rat := ((2995111358669809351090492412752502666299032333197 : Rat) / 20534518350911773268872175299670051485097167320159)
def q11EdgeS002G002082E0LogH4 : Rat := ((372287118689378952813020 : Rat) / 3279661000629337009651713)
def q11EdgeS002G002082E0LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS002G002082E0LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS002G002082E0LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS002G002082E0LogP1 : Rat := ((23641022525024521888489 : Rat) / 894453000171637366268649)
def q11EdgeS002G002082E0LogP2 : Rat := ((558897946028716820661248575752465066950703121 : Rat) / 800046169516043114371643193493638369549240285201)
def q11EdgeS002G002082E0LogP3 : Rat := ((13212918931254833887208210308256209220875317565787433586193306274169 : Rat) / 715603696599451129208114107637466370014330620613728717194022273944963449)
def q11EdgeS002G002082E0LogP4 : Rat := ((312366914075118460167269037355846573798530401867865044881458184999731280283178396279140641 : Rat) / 640073873357293194650024454269407024731393924165350285093610412351892892039097845225675819610401)
def q11EdgeS002G002082E0LogP5 : Rat := ((7384673251722274885492325679314322451236834487550379871369369050367348413957988587978609386499989464315349981449 : Rat) / 572515996355911563674716910017652870107992385373285296992043831893301196309413289727278210602204275922852957106280618249)
def q11EdgeS002G002082E0LogP6 : Rat := ((174581226683912381746172301751245271678976635219005181406782916188747653210487228554388937531707827863434914058337756995701100596640561 : Rat) / 512088650586799303624741673539108639527442088361299528225594243048848782956872239009933268449285882500922775755991295120104308446755073945975601)
theorem q11EdgeS002G002082E0LogH6_exact : hsum (q11EdgeS002G002082E0LogY ^ 2) 6 0 = q11EdgeS002G002082E0LogH6 := by
  have hBridge1 : q11EdgeS002G002082E0LogY = N3.frac (-153756373933) (945755253843) := rfl
  have hInt2 : (945755253843 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (945755253843 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (894453000171637366268649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-153756373933 : Int) * (-153756373933 : Int) * (894453000171637366268649 : Int) = (23641022525024521888489 : Int) * 945755253843 * 945755253843 := rfl
  have hBridge6 : (q11EdgeS002G002082E0LogY * q11EdgeS002G002082E0LogY) = N3.frac (23641022525024521888489) (894453000171637366268649) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G002082E0LogY ^ 2) = (q11EdgeS002G002082E0LogY * q11EdgeS002G002082E0LogY) := pow_two q11EdgeS002G002082E0LogY
  have hBridge8 : (q11EdgeS002G002082E0LogY ^ 2) = N3.frac (23641022525024521888489) (894453000171637366268649) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G002082E0LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS002G002082E0LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS002G002082E0LogH5_exact : hsum (q11EdgeS002G002082E0LogY ^ 2) 5 1 = q11EdgeS002G002082E0LogH5 := by
  have hBridge1 : q11EdgeS002G002082E0LogY = N3.frac (-153756373933) (945755253843) := rfl
  have hInt2 : (945755253843 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (945755253843 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (894453000171637366268649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-153756373933 : Int) * (-153756373933 : Int) * (894453000171637366268649 : Int) = (23641022525024521888489 : Int) * 945755253843 * 945755253843 := rfl
  have hBridge6 : (q11EdgeS002G002082E0LogY * q11EdgeS002G002082E0LogY) = N3.frac (23641022525024521888489) (894453000171637366268649) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G002082E0LogY ^ 2) = (q11EdgeS002G002082E0LogY * q11EdgeS002G002082E0LogY) := pow_two q11EdgeS002G002082E0LogY
  have hBridge8 : (q11EdgeS002G002082E0LogY ^ 2) = N3.frac (23641022525024521888489) (894453000171637366268649) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G002082E0LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G002082E0LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (894453000171637366268649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (23641022525024521888489 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 894453000171637366268649 * 1 := rfl
  have hBridge23 : ((q11EdgeS002G002082E0LogY ^ 2) * q11EdgeS002G002082E0LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS002G002082E0LogY ^ 2) * q11EdgeS002G002082E0LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS002G002082E0LogY ^ 2) * q11EdgeS002G002082E0LogH6)) = q11EdgeS002G002082E0LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G002082E0LogY ^ 2) 5 0 q11EdgeS002G002082E0LogH6 q11EdgeS002G002082E0LogH5 q11EdgeS002G002082E0LogH6_exact hBridge32
theorem q11EdgeS002G002082E0LogH4_exact : hsum (q11EdgeS002G002082E0LogY ^ 2) 4 2 = q11EdgeS002G002082E0LogH4 := by
  have hBridge1 : q11EdgeS002G002082E0LogY = N3.frac (-153756373933) (945755253843) := rfl
  have hInt2 : (945755253843 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (945755253843 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (894453000171637366268649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-153756373933 : Int) * (-153756373933 : Int) * (894453000171637366268649 : Int) = (23641022525024521888489 : Int) * 945755253843 * 945755253843 := rfl
  have hBridge6 : (q11EdgeS002G002082E0LogY * q11EdgeS002G002082E0LogY) = N3.frac (23641022525024521888489) (894453000171637366268649) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G002082E0LogY ^ 2) = (q11EdgeS002G002082E0LogY * q11EdgeS002G002082E0LogY) := pow_two q11EdgeS002G002082E0LogY
  have hBridge8 : (q11EdgeS002G002082E0LogY ^ 2) = N3.frac (23641022525024521888489) (894453000171637366268649) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G002082E0LogH4 = N3.frac (372287118689378952813020) (3279661000629337009651713) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G002082E0LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (894453000171637366268649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (9838983001888011028955139 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (23641022525024521888489 : Int) * (1 : Int) * (9838983001888011028955139 : Int) = (23641022525024521888489 : Int) * 894453000171637366268649 * 11 := rfl
  have hBridge23 : ((q11EdgeS002G002082E0LogY ^ 2) * q11EdgeS002G002082E0LogH5) = N3.frac (23641022525024521888489) (9838983001888011028955139) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (9838983001888011028955139 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (3279661000629337009651713 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 9838983001888011028955139 + (23641022525024521888489 : Int) * 9) * (3279661000629337009651713 : Int) = (372287118689378952813020 : Int) * 9 * 9838983001888011028955139 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS002G002082E0LogY ^ 2) * q11EdgeS002G002082E0LogH5)) = N3.frac (372287118689378952813020) (3279661000629337009651713) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (3279661000629337009651713 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (3279661000629337009651713 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (372287118689378952813020 : Int) * 3279661000629337009651713 = (372287118689378952813020 : Int) * 3279661000629337009651713 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS002G002082E0LogY ^ 2) * q11EdgeS002G002082E0LogH5)) = q11EdgeS002G002082E0LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G002082E0LogY ^ 2) 4 1 q11EdgeS002G002082E0LogH5 q11EdgeS002G002082E0LogH4 q11EdgeS002G002082E0LogH5_exact hBridge32
theorem q11EdgeS002G002082E0LogH3_exact : hsum (q11EdgeS002G002082E0LogY ^ 2) 3 3 = q11EdgeS002G002082E0LogH3 := by
  have hBridge1 : q11EdgeS002G002082E0LogY = N3.frac (-153756373933) (945755253843) := rfl
  have hInt2 : (945755253843 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (945755253843 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (894453000171637366268649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-153756373933 : Int) * (-153756373933 : Int) * (894453000171637366268649 : Int) = (23641022525024521888489 : Int) * 945755253843 * 945755253843 := rfl
  have hBridge6 : (q11EdgeS002G002082E0LogY * q11EdgeS002G002082E0LogY) = N3.frac (23641022525024521888489) (894453000171637366268649) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G002082E0LogY ^ 2) = (q11EdgeS002G002082E0LogY * q11EdgeS002G002082E0LogY) := pow_two q11EdgeS002G002082E0LogY
  have hBridge8 : (q11EdgeS002G002082E0LogY ^ 2) = N3.frac (23641022525024521888489) (894453000171637366268649) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G002082E0LogH3 = N3.frac (2995111358669809351090492412752502666299032333197) (20534518350911773268872175299670051485097167320159) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G002082E0LogH4 = N3.frac (372287118689378952813020) (3279661000629337009651713) := rfl
  have hInt19 : (894453000171637366268649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3279661000629337009651713 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (2933502621558824752696025042810007355013881045737 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (23641022525024521888489 : Int) * (372287118689378952813020 : Int) * (2933502621558824752696025042810007355013881045737 : Int) = (8801248158712085484923909991785044469307326780 : Int) * 894453000171637366268649 * 3279661000629337009651713 := rfl
  have hBridge23 : ((q11EdgeS002G002082E0LogY ^ 2) * q11EdgeS002G002082E0LogH4) = N3.frac (8801248158712085484923909991785044469307326780) (2933502621558824752696025042810007355013881045737) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2933502621558824752696025042810007355013881045737 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (20534518350911773268872175299670051485097167320159 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 2933502621558824752696025042810007355013881045737 + (8801248158712085484923909991785044469307326780 : Int) * 7) * (20534518350911773268872175299670051485097167320159 : Int) = (2995111358669809351090492412752502666299032333197 : Int) * 7 * 2933502621558824752696025042810007355013881045737 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS002G002082E0LogY ^ 2) * q11EdgeS002G002082E0LogH4)) = N3.frac (2995111358669809351090492412752502666299032333197) (20534518350911773268872175299670051485097167320159) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (20534518350911773268872175299670051485097167320159 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (20534518350911773268872175299670051485097167320159 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (2995111358669809351090492412752502666299032333197 : Int) * 20534518350911773268872175299670051485097167320159 = (2995111358669809351090492412752502666299032333197 : Int) * 20534518350911773268872175299670051485097167320159 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS002G002082E0LogY ^ 2) * q11EdgeS002G002082E0LogH4)) = q11EdgeS002G002082E0LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G002082E0LogY ^ 2) 3 2 q11EdgeS002G002082E0LogH4 q11EdgeS002G002082E0LogH3 q11EdgeS002G002082E0LogH4_exact hBridge32
theorem q11EdgeS002G002082E0LogH2_exact : hsum (q11EdgeS002G002082E0LogY ^ 2) 2 4 = q11EdgeS002G002082E0LogH2 := by
  have hBridge1 : q11EdgeS002G002082E0LogY = N3.frac (-153756373933) (945755253843) := rfl
  have hInt2 : (945755253843 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (945755253843 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (894453000171637366268649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-153756373933 : Int) * (-153756373933 : Int) * (894453000171637366268649 : Int) = (23641022525024521888489 : Int) * 945755253843 * 945755253843 := rfl
  have hBridge6 : (q11EdgeS002G002082E0LogY * q11EdgeS002G002082E0LogY) = N3.frac (23641022525024521888489) (894453000171637366268649) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G002082E0LogY ^ 2) = (q11EdgeS002G002082E0LogY * q11EdgeS002G002082E0LogY) := pow_two q11EdgeS002G002082E0LogY
  have hBridge8 : (q11EdgeS002G002082E0LogY ^ 2) = N3.frac (23641022525024521888489) (894453000171637366268649) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G002082E0LogH2 = N3.frac (18721199021528927796474939109985812713482443925119464952871379676221741856) (91835807730262894915041310480141517485172429645428518706566191822936975955) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G002082E0LogH3 = N3.frac (2995111358669809351090492412752502666299032333197) (20534518350911773268872175299670051485097167320159) := rfl
  have hInt19 : (894453000171637366268649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (20534518350911773268872175299670051485097167320159 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (18367161546052578983008262096028303497034485929085703741313238364587395191 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (23641022525024521888489 : Int) * (2995111358669809351090492412752502666299032333197 : Int) * (18367161546052578983008262096028303497034485929085703741313238364587395191 : Int) = (70807495095269762693335402791501843289591599206752242311628262326869333 : Int) * 894453000171637366268649 * 20534518350911773268872175299670051485097167320159 := rfl
  have hBridge23 : ((q11EdgeS002G002082E0LogY ^ 2) * q11EdgeS002G002082E0LogH3) = N3.frac (70807495095269762693335402791501843289591599206752242311628262326869333) (18367161546052578983008262096028303497034485929085703741313238364587395191) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (18367161546052578983008262096028303497034485929085703741313238364587395191 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (91835807730262894915041310480141517485172429645428518706566191822936975955 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 18367161546052578983008262096028303497034485929085703741313238364587395191 + (70807495095269762693335402791501843289591599206752242311628262326869333 : Int) * 5) * (91835807730262894915041310480141517485172429645428518706566191822936975955 : Int) = (18721199021528927796474939109985812713482443925119464952871379676221741856 : Int) * 5 * 18367161546052578983008262096028303497034485929085703741313238364587395191 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS002G002082E0LogY ^ 2) * q11EdgeS002G002082E0LogH3)) = N3.frac (18721199021528927796474939109985812713482443925119464952871379676221741856) (91835807730262894915041310480141517485172429645428518706566191822936975955) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (91835807730262894915041310480141517485172429645428518706566191822936975955 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (91835807730262894915041310480141517485172429645428518706566191822936975955 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (18721199021528927796474939109985812713482443925119464952871379676221741856 : Int) * 91835807730262894915041310480141517485172429645428518706566191822936975955 = (18721199021528927796474939109985812713482443925119464952871379676221741856 : Int) * 91835807730262894915041310480141517485172429645428518706566191822936975955 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS002G002082E0LogY ^ 2) * q11EdgeS002G002082E0LogH3)) = q11EdgeS002G002082E0LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G002082E0LogY ^ 2) 2 3 q11EdgeS002G002082E0LogH3 q11EdgeS002G002082E0LogH2 q11EdgeS002G002082E0LogH3_exact hBridge32
theorem q11EdgeS002G002082E0LogH1_exact : hsum (q11EdgeS002G002082E0LogY ^ 2) 1 5 = q11EdgeS002G002082E0LogH1 := by
  have hBridge1 : q11EdgeS002G002082E0LogY = N3.frac (-153756373933) (945755253843) := rfl
  have hInt2 : (945755253843 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (945755253843 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (894453000171637366268649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-153756373933 : Int) * (-153756373933 : Int) * (894453000171637366268649 : Int) = (23641022525024521888489 : Int) * 945755253843 * 945755253843 := rfl
  have hBridge6 : (q11EdgeS002G002082E0LogY * q11EdgeS002G002082E0LogY) = N3.frac (23641022525024521888489) (894453000171637366268649) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G002082E0LogY ^ 2) = (q11EdgeS002G002082E0LogY * q11EdgeS002G002082E0LogY) := pow_two q11EdgeS002G002082E0LogY
  have hBridge8 : (q11EdgeS002G002082E0LogY ^ 2) = N3.frac (23641022525024521888489) (894453000171637366268649) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G002082E0LogH1 = N3.frac (27823526203603196858936950614232858110799192498771515157156905631503270110064396798199206903673849) (82142813747519293313419804964573901507195553601219953253680002918492921145017556803961730183334795) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G002082E0LogH2 = N3.frac (18721199021528927796474939109985812713482443925119464952871379676221741856) (91835807730262894915041310480141517485172429645428518706566191822936975955) := rfl
  have hInt19 : (894453000171637366268649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (91835807730262894915041310480141517485172429645428518706566191822936975955 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (82142813747519293313419804964573901507195553601219953253680002918492921145017556803961730183334795 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (23641022525024521888489 : Int) * (18721199021528927796474939109985812713482443925119464952871379676221741856 : Int) * (82142813747519293313419804964573901507195553601219953253680002918492921145017556803961730183334795 : Int) = (442588287763432421130348959374890941734007965031530739263571325338963061725211196878630175895584 : Int) * 894453000171637366268649 * 91835807730262894915041310480141517485172429645428518706566191822936975955 := rfl
  have hBridge23 : ((q11EdgeS002G002082E0LogY ^ 2) * q11EdgeS002G002082E0LogH2) = N3.frac (442588287763432421130348959374890941734007965031530739263571325338963061725211196878630175895584) (82142813747519293313419804964573901507195553601219953253680002918492921145017556803961730183334795) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (82142813747519293313419804964573901507195553601219953253680002918492921145017556803961730183334795 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (82142813747519293313419804964573901507195553601219953253680002918492921145017556803961730183334795 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 82142813747519293313419804964573901507195553601219953253680002918492921145017556803961730183334795 + (442588287763432421130348959374890941734007965031530739263571325338963061725211196878630175895584 : Int) * 3) * (82142813747519293313419804964573901507195553601219953253680002918492921145017556803961730183334795 : Int) = (27823526203603196858936950614232858110799192498771515157156905631503270110064396798199206903673849 : Int) * 3 * 82142813747519293313419804964573901507195553601219953253680002918492921145017556803961730183334795 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS002G002082E0LogY ^ 2) * q11EdgeS002G002082E0LogH2)) = N3.frac (27823526203603196858936950614232858110799192498771515157156905631503270110064396798199206903673849) (82142813747519293313419804964573901507195553601219953253680002918492921145017556803961730183334795) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (82142813747519293313419804964573901507195553601219953253680002918492921145017556803961730183334795 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (82142813747519293313419804964573901507195553601219953253680002918492921145017556803961730183334795 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (27823526203603196858936950614232858110799192498771515157156905631503270110064396798199206903673849 : Int) * 82142813747519293313419804964573901507195553601219953253680002918492921145017556803961730183334795 = (27823526203603196858936950614232858110799192498771515157156905631503270110064396798199206903673849 : Int) * 82142813747519293313419804964573901507195553601219953253680002918492921145017556803961730183334795 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS002G002082E0LogY ^ 2) * q11EdgeS002G002082E0LogH2)) = q11EdgeS002G002082E0LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G002082E0LogY ^ 2) 1 4 q11EdgeS002G002082E0LogH2 q11EdgeS002G002082E0LogH1 q11EdgeS002G002082E0LogH2_exact hBridge32
theorem q11EdgeS002G002082E0LogH0_exact : hsum (q11EdgeS002G002082E0LogY ^ 2) 0 6 = q11EdgeS002G002082E0LogH0 := by
  have hBridge1 : q11EdgeS002G002082E0LogY = N3.frac (-153756373933) (945755253843) := rfl
  have hInt2 : (945755253843 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (945755253843 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (894453000171637366268649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-153756373933 : Int) * (-153756373933 : Int) * (894453000171637366268649 : Int) = (23641022525024521888489 : Int) * 945755253843 * 945755253843 := rfl
  have hBridge6 : (q11EdgeS002G002082E0LogY * q11EdgeS002G002082E0LogY) = N3.frac (23641022525024521888489) (894453000171637366268649) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G002082E0LogY ^ 2) = (q11EdgeS002G002082E0LogY * q11EdgeS002G002082E0LogY) := pow_two q11EdgeS002G002082E0LogY
  have hBridge8 : (q11EdgeS002G002082E0LogY ^ 2) = N3.frac (23641022525024521888489) (894453000171637366268649) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G002082E0LogH0 = N3.frac (74130662808713643870099743343061388681684266030056420982309476534331495059608069168222546869691332202482945016062282766116) (73472886199008650671588670118932118330525689456238279780645625092973653526374705515000703693949548743432796161972679341955) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G002082E0LogH1 = N3.frac (27823526203603196858936950614232858110799192498771515157156905631503270110064396798199206903673849) (82142813747519293313419804964573901507195553601219953253680002918492921145017556803961730183334795) := rfl
  have hInt19 : (894453000171637366268649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (82142813747519293313419804964573901507195553601219953253680002918492921145017556803961730183334795 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (73472886199008650671588670118932118330525689456238279780645625092973653526374705515000703693949548743432796161972679341955 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (23641022525024521888489 : Int) * (27823526203603196858936950614232858110799192498771515157156905631503270110064396798199206903673849 : Int) * (73472886199008650671588670118932118330525689456238279780645625092973653526374705515000703693949548743432796161972679341955 : Int) = (657776609704993198511073224129270351158576573818141201663851441357841533233363653221843175741783459050148854089603424161 : Int) * 894453000171637366268649 * 82142813747519293313419804964573901507195553601219953253680002918492921145017556803961730183334795 := rfl
  have hBridge23 : ((q11EdgeS002G002082E0LogY ^ 2) * q11EdgeS002G002082E0LogH1) = N3.frac (657776609704993198511073224129270351158576573818141201663851441357841533233363653221843175741783459050148854089603424161) (73472886199008650671588670118932118330525689456238279780645625092973653526374705515000703693949548743432796161972679341955) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (73472886199008650671588670118932118330525689456238279780645625092973653526374705515000703693949548743432796161972679341955 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (73472886199008650671588670118932118330525689456238279780645625092973653526374705515000703693949548743432796161972679341955 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 73472886199008650671588670118932118330525689456238279780645625092973653526374705515000703693949548743432796161972679341955 + (657776609704993198511073224129270351158576573818141201663851441357841533233363653221843175741783459050148854089603424161 : Int) * 1) * (73472886199008650671588670118932118330525689456238279780645625092973653526374705515000703693949548743432796161972679341955 : Int) = (74130662808713643870099743343061388681684266030056420982309476534331495059608069168222546869691332202482945016062282766116 : Int) * 1 * 73472886199008650671588670118932118330525689456238279780645625092973653526374705515000703693949548743432796161972679341955 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS002G002082E0LogY ^ 2) * q11EdgeS002G002082E0LogH1)) = N3.frac (74130662808713643870099743343061388681684266030056420982309476534331495059608069168222546869691332202482945016062282766116) (73472886199008650671588670118932118330525689456238279780645625092973653526374705515000703693949548743432796161972679341955) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (73472886199008650671588670118932118330525689456238279780645625092973653526374705515000703693949548743432796161972679341955 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (73472886199008650671588670118932118330525689456238279780645625092973653526374705515000703693949548743432796161972679341955 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (74130662808713643870099743343061388681684266030056420982309476534331495059608069168222546869691332202482945016062282766116 : Int) * 73472886199008650671588670118932118330525689456238279780645625092973653526374705515000703693949548743432796161972679341955 = (74130662808713643870099743343061388681684266030056420982309476534331495059608069168222546869691332202482945016062282766116 : Int) * 73472886199008650671588670118932118330525689456238279780645625092973653526374705515000703693949548743432796161972679341955 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS002G002082E0LogY ^ 2) * q11EdgeS002G002082E0LogH1)) = q11EdgeS002G002082E0LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G002082E0LogY ^ 2) 0 5 q11EdgeS002G002082E0LogH1 q11EdgeS002G002082E0LogH0 q11EdgeS002G002082E0LogH1_exact hBridge32
theorem q11EdgeS002G002082E0LogP0_exact : (q11EdgeS002G002082E0LogY ^ 2) ^ (0 : Nat) = q11EdgeS002G002082E0LogP0 := by
  have hBridge1 : q11EdgeS002G002082E0LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS002G002082E0LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS002G002082E0LogP1_exact : (q11EdgeS002G002082E0LogY ^ 2) ^ (1 : Nat) = q11EdgeS002G002082E0LogP1 := by
  have hBridge1 : q11EdgeS002G002082E0LogP1 = N3.frac (23641022525024521888489) (894453000171637366268649) := rfl
  have hBridge2 : q11EdgeS002G002082E0LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS002G002082E0LogY = N3.frac (-153756373933) (945755253843) := rfl
  have hInt4 : (945755253843 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (945755253843 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (894453000171637366268649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-153756373933 : Int) * (-153756373933 : Int) * (894453000171637366268649 : Int) = (23641022525024521888489 : Int) * 945755253843 * 945755253843 := rfl
  have hBridge8 : (q11EdgeS002G002082E0LogY * q11EdgeS002G002082E0LogY) = N3.frac (23641022525024521888489) (894453000171637366268649) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G002082E0LogY ^ 2) = (q11EdgeS002G002082E0LogY * q11EdgeS002G002082E0LogY) := pow_two q11EdgeS002G002082E0LogY
  have hBridge10 : (q11EdgeS002G002082E0LogY ^ 2) = N3.frac (23641022525024521888489) (894453000171637366268649) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (894453000171637366268649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (894453000171637366268649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (23641022525024521888489 : Int) * (894453000171637366268649 : Int) = (23641022525024521888489 : Int) * 1 * 894453000171637366268649 := rfl
  have hBridge15 : (q11EdgeS002G002082E0LogP0 * (q11EdgeS002G002082E0LogY ^ 2)) = N3.frac (23641022525024521888489) (894453000171637366268649) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (894453000171637366268649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (894453000171637366268649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (23641022525024521888489 : Int) * 894453000171637366268649 = (23641022525024521888489 : Int) * 894453000171637366268649 := rfl
  have hBridge19 : (q11EdgeS002G002082E0LogP0 * (q11EdgeS002G002082E0LogY ^ 2)) = q11EdgeS002G002082E0LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G002082E0LogY ^ 2) 0 q11EdgeS002G002082E0LogP0 q11EdgeS002G002082E0LogP1 q11EdgeS002G002082E0LogP0_exact hBridge19
theorem q11EdgeS002G002082E0LogP2_exact : (q11EdgeS002G002082E0LogY ^ 2) ^ (2 : Nat) = q11EdgeS002G002082E0LogP2 := by
  have hBridge1 : q11EdgeS002G002082E0LogP2 = N3.frac (558897946028716820661248575752465066950703121) (800046169516043114371643193493638369549240285201) := rfl
  have hBridge2 : q11EdgeS002G002082E0LogP1 = N3.frac (23641022525024521888489) (894453000171637366268649) := rfl
  have hBridge3 : q11EdgeS002G002082E0LogY = N3.frac (-153756373933) (945755253843) := rfl
  have hInt4 : (945755253843 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (945755253843 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (894453000171637366268649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-153756373933 : Int) * (-153756373933 : Int) * (894453000171637366268649 : Int) = (23641022525024521888489 : Int) * 945755253843 * 945755253843 := rfl
  have hBridge8 : (q11EdgeS002G002082E0LogY * q11EdgeS002G002082E0LogY) = N3.frac (23641022525024521888489) (894453000171637366268649) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G002082E0LogY ^ 2) = (q11EdgeS002G002082E0LogY * q11EdgeS002G002082E0LogY) := pow_two q11EdgeS002G002082E0LogY
  have hBridge10 : (q11EdgeS002G002082E0LogY ^ 2) = N3.frac (23641022525024521888489) (894453000171637366268649) := hBridge9.trans hBridge8
  have hInt11 : (894453000171637366268649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (894453000171637366268649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (800046169516043114371643193493638369549240285201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (23641022525024521888489 : Int) * (23641022525024521888489 : Int) * (800046169516043114371643193493638369549240285201 : Int) = (558897946028716820661248575752465066950703121 : Int) * 894453000171637366268649 * 894453000171637366268649 := rfl
  have hBridge15 : (q11EdgeS002G002082E0LogP1 * (q11EdgeS002G002082E0LogY ^ 2)) = N3.frac (558897946028716820661248575752465066950703121) (800046169516043114371643193493638369549240285201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (800046169516043114371643193493638369549240285201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (800046169516043114371643193493638369549240285201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (558897946028716820661248575752465066950703121 : Int) * 800046169516043114371643193493638369549240285201 = (558897946028716820661248575752465066950703121 : Int) * 800046169516043114371643193493638369549240285201 := rfl
  have hBridge19 : (q11EdgeS002G002082E0LogP1 * (q11EdgeS002G002082E0LogY ^ 2)) = q11EdgeS002G002082E0LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G002082E0LogY ^ 2) 1 q11EdgeS002G002082E0LogP1 q11EdgeS002G002082E0LogP2 q11EdgeS002G002082E0LogP1_exact hBridge19
theorem q11EdgeS002G002082E0LogP3_exact : (q11EdgeS002G002082E0LogY ^ 2) ^ (3 : Nat) = q11EdgeS002G002082E0LogP3 := by
  have hBridge1 : q11EdgeS002G002082E0LogP3 = N3.frac (13212918931254833887208210308256209220875317565787433586193306274169) (715603696599451129208114107637466370014330620613728717194022273944963449) := rfl
  have hBridge2 : q11EdgeS002G002082E0LogP2 = N3.frac (558897946028716820661248575752465066950703121) (800046169516043114371643193493638369549240285201) := rfl
  have hBridge3 : q11EdgeS002G002082E0LogY = N3.frac (-153756373933) (945755253843) := rfl
  have hInt4 : (945755253843 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (945755253843 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (894453000171637366268649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-153756373933 : Int) * (-153756373933 : Int) * (894453000171637366268649 : Int) = (23641022525024521888489 : Int) * 945755253843 * 945755253843 := rfl
  have hBridge8 : (q11EdgeS002G002082E0LogY * q11EdgeS002G002082E0LogY) = N3.frac (23641022525024521888489) (894453000171637366268649) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G002082E0LogY ^ 2) = (q11EdgeS002G002082E0LogY * q11EdgeS002G002082E0LogY) := pow_two q11EdgeS002G002082E0LogY
  have hBridge10 : (q11EdgeS002G002082E0LogY ^ 2) = N3.frac (23641022525024521888489) (894453000171637366268649) := hBridge9.trans hBridge8
  have hInt11 : (800046169516043114371643193493638369549240285201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (894453000171637366268649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (715603696599451129208114107637466370014330620613728717194022273944963449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (558897946028716820661248575752465066950703121 : Int) * (23641022525024521888489 : Int) * (715603696599451129208114107637466370014330620613728717194022273944963449 : Int) = (13212918931254833887208210308256209220875317565787433586193306274169 : Int) * 800046169516043114371643193493638369549240285201 * 894453000171637366268649 := rfl
  have hBridge15 : (q11EdgeS002G002082E0LogP2 * (q11EdgeS002G002082E0LogY ^ 2)) = N3.frac (13212918931254833887208210308256209220875317565787433586193306274169) (715603696599451129208114107637466370014330620613728717194022273944963449) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (715603696599451129208114107637466370014330620613728717194022273944963449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (715603696599451129208114107637466370014330620613728717194022273944963449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (13212918931254833887208210308256209220875317565787433586193306274169 : Int) * 715603696599451129208114107637466370014330620613728717194022273944963449 = (13212918931254833887208210308256209220875317565787433586193306274169 : Int) * 715603696599451129208114107637466370014330620613728717194022273944963449 := rfl
  have hBridge19 : (q11EdgeS002G002082E0LogP2 * (q11EdgeS002G002082E0LogY ^ 2)) = q11EdgeS002G002082E0LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G002082E0LogY ^ 2) 2 q11EdgeS002G002082E0LogP2 q11EdgeS002G002082E0LogP3 q11EdgeS002G002082E0LogP2_exact hBridge19
theorem q11EdgeS002G002082E0LogP4_exact : (q11EdgeS002G002082E0LogY ^ 2) ^ (4 : Nat) = q11EdgeS002G002082E0LogP4 := by
  have hBridge1 : q11EdgeS002G002082E0LogP4 = N3.frac (312366914075118460167269037355846573798530401867865044881458184999731280283178396279140641) (640073873357293194650024454269407024731393924165350285093610412351892892039097845225675819610401) := rfl
  have hBridge2 : q11EdgeS002G002082E0LogP3 = N3.frac (13212918931254833887208210308256209220875317565787433586193306274169) (715603696599451129208114107637466370014330620613728717194022273944963449) := rfl
  have hBridge3 : q11EdgeS002G002082E0LogY = N3.frac (-153756373933) (945755253843) := rfl
  have hInt4 : (945755253843 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (945755253843 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (894453000171637366268649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-153756373933 : Int) * (-153756373933 : Int) * (894453000171637366268649 : Int) = (23641022525024521888489 : Int) * 945755253843 * 945755253843 := rfl
  have hBridge8 : (q11EdgeS002G002082E0LogY * q11EdgeS002G002082E0LogY) = N3.frac (23641022525024521888489) (894453000171637366268649) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G002082E0LogY ^ 2) = (q11EdgeS002G002082E0LogY * q11EdgeS002G002082E0LogY) := pow_two q11EdgeS002G002082E0LogY
  have hBridge10 : (q11EdgeS002G002082E0LogY ^ 2) = N3.frac (23641022525024521888489) (894453000171637366268649) := hBridge9.trans hBridge8
  have hInt11 : (715603696599451129208114107637466370014330620613728717194022273944963449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (894453000171637366268649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (640073873357293194650024454269407024731393924165350285093610412351892892039097845225675819610401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (13212918931254833887208210308256209220875317565787433586193306274169 : Int) * (23641022525024521888489 : Int) * (640073873357293194650024454269407024731393924165350285093610412351892892039097845225675819610401 : Int) = (312366914075118460167269037355846573798530401867865044881458184999731280283178396279140641 : Int) * 715603696599451129208114107637466370014330620613728717194022273944963449 * 894453000171637366268649 := rfl
  have hBridge15 : (q11EdgeS002G002082E0LogP3 * (q11EdgeS002G002082E0LogY ^ 2)) = N3.frac (312366914075118460167269037355846573798530401867865044881458184999731280283178396279140641) (640073873357293194650024454269407024731393924165350285093610412351892892039097845225675819610401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (640073873357293194650024454269407024731393924165350285093610412351892892039097845225675819610401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (640073873357293194650024454269407024731393924165350285093610412351892892039097845225675819610401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (312366914075118460167269037355846573798530401867865044881458184999731280283178396279140641 : Int) * 640073873357293194650024454269407024731393924165350285093610412351892892039097845225675819610401 = (312366914075118460167269037355846573798530401867865044881458184999731280283178396279140641 : Int) * 640073873357293194650024454269407024731393924165350285093610412351892892039097845225675819610401 := rfl
  have hBridge19 : (q11EdgeS002G002082E0LogP3 * (q11EdgeS002G002082E0LogY ^ 2)) = q11EdgeS002G002082E0LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G002082E0LogY ^ 2) 3 q11EdgeS002G002082E0LogP3 q11EdgeS002G002082E0LogP4 q11EdgeS002G002082E0LogP3_exact hBridge19
theorem q11EdgeS002G002082E0LogP5_exact : (q11EdgeS002G002082E0LogY ^ 2) ^ (5 : Nat) = q11EdgeS002G002082E0LogP5 := by
  have hBridge1 : q11EdgeS002G002082E0LogP5 = N3.frac (7384673251722274885492325679314322451236834487550379871369369050367348413957988587978609386499989464315349981449) (572515996355911563674716910017652870107992385373285296992043831893301196309413289727278210602204275922852957106280618249) := rfl
  have hBridge2 : q11EdgeS002G002082E0LogP4 = N3.frac (312366914075118460167269037355846573798530401867865044881458184999731280283178396279140641) (640073873357293194650024454269407024731393924165350285093610412351892892039097845225675819610401) := rfl
  have hBridge3 : q11EdgeS002G002082E0LogY = N3.frac (-153756373933) (945755253843) := rfl
  have hInt4 : (945755253843 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (945755253843 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (894453000171637366268649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-153756373933 : Int) * (-153756373933 : Int) * (894453000171637366268649 : Int) = (23641022525024521888489 : Int) * 945755253843 * 945755253843 := rfl
  have hBridge8 : (q11EdgeS002G002082E0LogY * q11EdgeS002G002082E0LogY) = N3.frac (23641022525024521888489) (894453000171637366268649) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G002082E0LogY ^ 2) = (q11EdgeS002G002082E0LogY * q11EdgeS002G002082E0LogY) := pow_two q11EdgeS002G002082E0LogY
  have hBridge10 : (q11EdgeS002G002082E0LogY ^ 2) = N3.frac (23641022525024521888489) (894453000171637366268649) := hBridge9.trans hBridge8
  have hInt11 : (640073873357293194650024454269407024731393924165350285093610412351892892039097845225675819610401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (894453000171637366268649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (572515996355911563674716910017652870107992385373285296992043831893301196309413289727278210602204275922852957106280618249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (312366914075118460167269037355846573798530401867865044881458184999731280283178396279140641 : Int) * (23641022525024521888489 : Int) * (572515996355911563674716910017652870107992385373285296992043831893301196309413289727278210602204275922852957106280618249 : Int) = (7384673251722274885492325679314322451236834487550379871369369050367348413957988587978609386499989464315349981449 : Int) * 640073873357293194650024454269407024731393924165350285093610412351892892039097845225675819610401 * 894453000171637366268649 := rfl
  have hBridge15 : (q11EdgeS002G002082E0LogP4 * (q11EdgeS002G002082E0LogY ^ 2)) = N3.frac (7384673251722274885492325679314322451236834487550379871369369050367348413957988587978609386499989464315349981449) (572515996355911563674716910017652870107992385373285296992043831893301196309413289727278210602204275922852957106280618249) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (572515996355911563674716910017652870107992385373285296992043831893301196309413289727278210602204275922852957106280618249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (572515996355911563674716910017652870107992385373285296992043831893301196309413289727278210602204275922852957106280618249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (7384673251722274885492325679314322451236834487550379871369369050367348413957988587978609386499989464315349981449 : Int) * 572515996355911563674716910017652870107992385373285296992043831893301196309413289727278210602204275922852957106280618249 = (7384673251722274885492325679314322451236834487550379871369369050367348413957988587978609386499989464315349981449 : Int) * 572515996355911563674716910017652870107992385373285296992043831893301196309413289727278210602204275922852957106280618249 := rfl
  have hBridge19 : (q11EdgeS002G002082E0LogP4 * (q11EdgeS002G002082E0LogY ^ 2)) = q11EdgeS002G002082E0LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G002082E0LogY ^ 2) 4 q11EdgeS002G002082E0LogP4 q11EdgeS002G002082E0LogP5 q11EdgeS002G002082E0LogP4_exact hBridge19
theorem q11EdgeS002G002082E0LogP6_exact : (q11EdgeS002G002082E0LogY ^ 2) ^ (6 : Nat) = q11EdgeS002G002082E0LogP6 := by
  have hBridge1 : q11EdgeS002G002082E0LogP6 = N3.frac (174581226683912381746172301751245271678976635219005181406782916188747653210487228554388937531707827863434914058337756995701100596640561) (512088650586799303624741673539108639527442088361299528225594243048848782956872239009933268449285882500922775755991295120104308446755073945975601) := rfl
  have hBridge2 : q11EdgeS002G002082E0LogP5 = N3.frac (7384673251722274885492325679314322451236834487550379871369369050367348413957988587978609386499989464315349981449) (572515996355911563674716910017652870107992385373285296992043831893301196309413289727278210602204275922852957106280618249) := rfl
  have hBridge3 : q11EdgeS002G002082E0LogY = N3.frac (-153756373933) (945755253843) := rfl
  have hInt4 : (945755253843 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (945755253843 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (894453000171637366268649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-153756373933 : Int) * (-153756373933 : Int) * (894453000171637366268649 : Int) = (23641022525024521888489 : Int) * 945755253843 * 945755253843 := rfl
  have hBridge8 : (q11EdgeS002G002082E0LogY * q11EdgeS002G002082E0LogY) = N3.frac (23641022525024521888489) (894453000171637366268649) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G002082E0LogY ^ 2) = (q11EdgeS002G002082E0LogY * q11EdgeS002G002082E0LogY) := pow_two q11EdgeS002G002082E0LogY
  have hBridge10 : (q11EdgeS002G002082E0LogY ^ 2) = N3.frac (23641022525024521888489) (894453000171637366268649) := hBridge9.trans hBridge8
  have hInt11 : (572515996355911563674716910017652870107992385373285296992043831893301196309413289727278210602204275922852957106280618249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (894453000171637366268649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (512088650586799303624741673539108639527442088361299528225594243048848782956872239009933268449285882500922775755991295120104308446755073945975601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7384673251722274885492325679314322451236834487550379871369369050367348413957988587978609386499989464315349981449 : Int) * (23641022525024521888489 : Int) * (512088650586799303624741673539108639527442088361299528225594243048848782956872239009933268449285882500922775755991295120104308446755073945975601 : Int) = (174581226683912381746172301751245271678976635219005181406782916188747653210487228554388937531707827863434914058337756995701100596640561 : Int) * 572515996355911563674716910017652870107992385373285296992043831893301196309413289727278210602204275922852957106280618249 * 894453000171637366268649 := rfl
  have hBridge15 : (q11EdgeS002G002082E0LogP5 * (q11EdgeS002G002082E0LogY ^ 2)) = N3.frac (174581226683912381746172301751245271678976635219005181406782916188747653210487228554388937531707827863434914058337756995701100596640561) (512088650586799303624741673539108639527442088361299528225594243048848782956872239009933268449285882500922775755991295120104308446755073945975601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (512088650586799303624741673539108639527442088361299528225594243048848782956872239009933268449285882500922775755991295120104308446755073945975601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (512088650586799303624741673539108639527442088361299528225594243048848782956872239009933268449285882500922775755991295120104308446755073945975601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (174581226683912381746172301751245271678976635219005181406782916188747653210487228554388937531707827863434914058337756995701100596640561 : Int) * 512088650586799303624741673539108639527442088361299528225594243048848782956872239009933268449285882500922775755991295120104308446755073945975601 = (174581226683912381746172301751245271678976635219005181406782916188747653210487228554388937531707827863434914058337756995701100596640561 : Int) * 512088650586799303624741673539108639527442088361299528225594243048848782956872239009933268449285882500922775755991295120104308446755073945975601 := rfl
  have hBridge19 : (q11EdgeS002G002082E0LogP5 * (q11EdgeS002G002082E0LogY ^ 2)) = q11EdgeS002G002082E0LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G002082E0LogY ^ 2) 5 q11EdgeS002G002082E0LogP5 q11EdgeS002G002082E0LogP6 q11EdgeS002G002082E0LogP5_exact hBridge19
def q11EdgeS002G002082E0LogPositive : QI := ⟨((962831410819 : Rat) / 549755813888), ((1925662821891 : Rat) / 1099511627776)⟩
theorem q11EdgeS002G002082E0LogPositive_exact : logPos q11EdgeS002G002082E0LogArgument q11EdgeS002G002082E0LogK = q11EdgeS002G002082E0LogPositive := by
  refine q11LogPos082_exact q11EdgeS002G002082E0LogArgument q11EdgeS002G002082E0LogK q11EdgeS002G002082E0LogDown q11EdgeS002G002082E0LogUp q11EdgeS002G002082E0LogY q11EdgeS002G002082E0LogH0 q11EdgeS002G002082E0LogP6 q11EdgeS002G002082E0LogPositive
    q11EdgeS002G002082E0LogDown_exact q11EdgeS002G002082E0LogUp_exact q11EdgeS002G002082E0LogY_exact q11EdgeS002G002082E0LogH0_exact q11EdgeS002G002082E0LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G002082E0LogDown = N3.frac (395999439955) (549755813888) := rfl
  have hBridge5 : q11EdgeS002G002082E0LogUp = N3.frac (791998879911) (1099511627776) := rfl
  have hBridge6 : q11EdgeS002G002082E0LogY = N3.frac (-153756373933) (945755253843) := rfl
  have hBridge7 : q11EdgeS002G002082E0LogH0 = N3.frac (74130662808713643870099743343061388681684266030056420982309476534331495059608069168222546869691332202482945016062282766116) (73472886199008650671588670118932118330525689456238279780645625092973653526374705515000703693949548743432796161972679341955) := rfl
  have hBridge8 : q11EdgeS002G002082E0LogP6 = N3.frac (174581226683912381746172301751245271678976635219005181406782916188747653210487228554388937531707827863434914058337756995701100596640561) (512088650586799303624741673539108639527442088361299528225594243048848782956872239009933268449285882500922775755991295120104308446755073945975601) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (549755813888 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 549755813887 rfl
  have hInt11 : (0 : Int) * 549755813888 < (395999439955 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 395999439954 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS002G002082E0LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (945755253843 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 945755253842 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-153756373933 : Int) * 1 < (0 : Int) * 945755253843 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 153756373932 rfl
  have hBridge16 : q11EdgeS002G002082E0LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS002G002082E0LogY) = N3.frac (153756373933) (945755253843) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-153756373933) (945755253843))
  have hInt18 : (945755253843 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (73472886199008650671588670118932118330525689456238279780645625092973653526374705515000703693949548743432796161972679341955 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (69487368137721277830861255136413434571772036807317222933838157518232708166547641709873862566394883255080585813377747494681493224883065 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-153756373933 : Int) * (74130662808713643870099743343061388681684266030056420982309476534331495059608069168222546869691332202482945016062282766116 : Int) * (69487368137721277830861255136413434571772036807317222933838157518232708166547641709873862566394883255080585813377747494681493224883065 : Int) = (-11398061910717711077610049415463074379115299915960004481643643051942162266564040407453354197457879098413892164944751040204513278054228 : Int) * 945755253843 * 73472886199008650671588670118932118330525689456238279780645625092973653526374705515000703693949548743432796161972679341955 := rfl
  have hBridge22 : (q11EdgeS002G002082E0LogY * q11EdgeS002G002082E0LogH0) = N3.frac (-11398061910717711077610049415463074379115299915960004481643643051942162266564040407453354197457879098413892164944751040204513278054228) (69487368137721277830861255136413434571772036807317222933838157518232708166547641709873862566394883255080585813377747494681493224883065) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (69487368137721277830861255136413434571772036807317222933838157518232708166547641709873862566394883255080585813377747494681493224883065 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (69487368137721277830861255136413434571772036807317222933838157518232708166547641709873862566394883255080585813377747494681493224883065 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-11398061910717711077610049415463074379115299915960004481643643051942162266564040407453354197457879098413892164944751040204513278054228 : Int) * (69487368137721277830861255136413434571772036807317222933838157518232708166547641709873862566394883255080585813377747494681493224883065 : Int) = (-22796123821435422155220098830926148758230599831920008963287286103884324533128080814906708394915758196827784329889502080409026556108456 : Int) * 1 * 69487368137721277830861255136413434571772036807317222933838157518232708166547641709873862566394883255080585813377747494681493224883065 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS002G002082E0LogY * q11EdgeS002G002082E0LogH0)) = N3.frac (-22796123821435422155220098830926148758230599831920008963287286103884324533128080814906708394915758196827784329889502080409026556108456) (69487368137721277830861255136413434571772036807317222933838157518232708166547641709873862566394883255080585813377747494681493224883065) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (945755253843 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (512088650586799303624741673539108639527442088361299528225594243048848782956872239009933268449285882500922775755991295120104308446755073945975601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (484310531725837706304513191473280327564230375842622871214353026704183418974298316526159205300745032776736491466847713544412577407698814009424390192039484643 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (153756373933 : Int) * (174581226683912381746172301751245271678976635219005181406782916188747653210487228554388937531707827863434914058337756995701100596640561 : Int) * (484310531725837706304513191473280327564230375842622871214353026704183418974298316526159205300745032776736491466847713544412577407698814009424390192039484643 : Int) = (26842976371693469763173111919511778740670906259503498020645813044073283374007882270729460507443846825073495103761498741043505096836715500710896413 : Int) * 945755253843 * 512088650586799303624741673539108639527442088361299528225594243048848782956872239009933268449285882500922775755991295120104308446755073945975601 := rfl
  have hBridge32 : ((-q11EdgeS002G002082E0LogY) * q11EdgeS002G002082E0LogP6) = N3.frac (26842976371693469763173111919511778740670906259503498020645813044073283374007882270729460507443846825073495103761498741043505096836715500710896413) (484310531725837706304513191473280327564230375842622871214353026704183418974298316526159205300745032776736491466847713544412577407698814009424390192039484643) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (945755253843 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (945755253843 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (894453000171637366268649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-153756373933 : Int) * (-153756373933 : Int) * (894453000171637366268649 : Int) = (23641022525024521888489 : Int) * 945755253843 * 945755253843 := rfl
  have hBridge37 : (q11EdgeS002G002082E0LogY * q11EdgeS002G002082E0LogY) = N3.frac (23641022525024521888489) (894453000171637366268649) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS002G002082E0LogY ^ 2) = (q11EdgeS002G002082E0LogY * q11EdgeS002G002082E0LogY) := pow_two q11EdgeS002G002082E0LogY
  have hBridge39 : (q11EdgeS002G002082E0LogY ^ 2) = N3.frac (23641022525024521888489) (894453000171637366268649) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (894453000171637366268649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (894453000171637366268649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 894453000171637366268649 - (23641022525024521888489 : Int) * 1) * (894453000171637366268649 : Int) = (870811977646612844380160 : Int) * 1 * 894453000171637366268649 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS002G002082E0LogY ^ 2)) = N3.frac (870811977646612844380160) (894453000171637366268649) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (484310531725837706304513191473280327564230375842622871214353026704183418974298316526159205300745032776736491466847713544412577407698814009424390192039484643 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (894453000171637366268649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (471509863398446485580897284728351084016761579790262720225628102783821832340423982225358399632555335151597159285625531458774510315346133420955779413961605120 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (870811977646612844380160 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (26842976371693469763173111919511778740670906259503498020645813044073283374007882270729460507443846825073495103761498741043505096836715500710896413 : Int) * 894453000171637366268649 * (471509863398446485580897284728351084016761579790262720225628102783821832340423982225358399632555335151597159285625531458774510315346133420955779413961605120 : Int) = (26842976371693469763173111919511778740670906259503498020645813044073283374007882270729460507443846825073495103761498741043505096836715500710896413 : Int) * 484310531725837706304513191473280327564230375842622871214353026704183418974298316526159205300745032776736491466847713544412577407698814009424390192039484643 * (870811977646612844380160 : Int) := rfl
  have hBridge50 : (((-q11EdgeS002G002082E0LogY) * q11EdgeS002G002082E0LogP6) / ((1 : Rat) - (q11EdgeS002G002082E0LogY ^ 2))) = N3.frac (26842976371693469763173111919511778740670906259503498020645813044073283374007882270729460507443846825073495103761498741043505096836715500710896413) (471509863398446485580897284728351084016761579790262720225628102783821832340423982225358399632555335151597159285625531458774510315346133420955779413961605120) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (471509863398446485580897284728351084016761579790262720225628102783821832340423982225358399632555335151597159285625531458774510315346133420955779413961605120 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (235754931699223242790448642364175542008380789895131360112814051391910916170211991112679199816277667575798579642812765729387255157673066710477889706980802560 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (26842976371693469763173111919511778740670906259503498020645813044073283374007882270729460507443846825073495103761498741043505096836715500710896413 : Int) * (235754931699223242790448642364175542008380789895131360112814051391910916170211991112679199816277667575798579642812765729387255157673066710477889706980802560 : Int) = (26842976371693469763173111919511778740670906259503498020645813044073283374007882270729460507443846825073495103761498741043505096836715500710896413 : Int) * 1 * 471509863398446485580897284728351084016761579790262720225628102783821832340423982225358399632555335151597159285625531458774510315346133420955779413961605120 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS002G002082E0LogY) * q11EdgeS002G002082E0LogP6) / ((1 : Rat) - (q11EdgeS002G002082E0LogY ^ 2)))) = N3.frac (26842976371693469763173111919511778740670906259503498020645813044073283374007882270729460507443846825073495103761498741043505096836715500710896413) (235754931699223242790448642364175542008380789895131360112814051391910916170211991112679199816277667575798579642812765729387255157673066710477889706980802560) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge61 : (q11EdgeS002G002082E0LogK : Rat) = (3 : Rat) := by simp only [q11EdgeS002G002082E0LogK, Int.cast_ofNat]
  have hBridge62 : (q11EdgeS002G002082E0LogK : Rat) = N3.frac (3) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (3 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS002G002082E0LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((791998879911 : Int) * 549755813888 - (395999439955 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := rfl
  have hBridge71 : (q11EdgeS002G002082E0LogUp - q11EdgeS002G002082E0LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (791998879910 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (395999439955 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 549755813888 * (791998879910 : Int) = (1 : Int) * 1099511627776 * (395999439955 : Int) := rfl
  have hBridge77 : ((q11EdgeS002G002082E0LogUp - q11EdgeS002G002082E0LogDown) / q11EdgeS002G002082E0LogDown) = N3.frac (1) (791998879910) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (69487368137721277830861255136413434571772036807317222933838157518232708166547641709873862566394883255080585813377747494681493224883065 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (235754931699223242790448642364175542008380789895131360112814051391910916170211991112679199816277667575798579642812765729387255157673066710477889706980802560 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (2593304248691455670694935066005930962092188688846444961240954565311020077872331902239471197979054343333784376070940423023259806734403733815256786776788828160 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-22796123821435422155220098830926148758230599831920008963287286103884324533128080814906708394915758196827784329889502080409026556108456 : Int) * 235754931699223242790448642364175542008380789895131360112814051391910916170211991112679199816277667575798579642812765729387255157673066710477889706980802560 - (26842976371693469763173111919511778740670906259503498020645813044073283374007882270729460507443846825073495103761498741043505096836715500710896413 : Int) * 69487368137721277830861255136413434571772036807317222933838157518232708166547641709873862566394883255080585813377747494681493224883065) * (2593304248691455670694935066005930962092188688846444961240954565311020077872331902239471197979054343333784376070940423023259806734403733815256786776788828160 : Int) = (-850763043193325943367377997988270915916297650531161625493849299917712384491683971426183869596955079425181421318051197772567901327691261124459092315493630527 : Int) * 69487368137721277830861255136413434571772036807317222933838157518232708166547641709873862566394883255080585813377747494681493224883065 * 235754931699223242790448642364175542008380789895131360112814051391910916170211991112679199816277667575798579642812765729387255157673066710477889706980802560 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS002G002082E0LogY * q11EdgeS002G002082E0LogH0)) - ((2 : Rat) * (((-q11EdgeS002G002082E0LogY) * q11EdgeS002G002082E0LogP6) / ((1 : Rat) - (q11EdgeS002G002082E0LogY ^ 2))))) = N3.frac (-850763043193325943367377997988270915916297650531161625493849299917712384491683971426183869596955079425181421318051197772567901327691261124459092315493630527) (2593304248691455670694935066005930962092188688846444961240954565311020077872331902239471197979054343333784376070940423023259806734403733815256786776788828160) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (3 : Int) * (693147180559945309417 : Int) * (1000000000000000000000 : Int) = (2079441541679835928251 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS002G002082E0LogK : Rat) * L2.lo) = N3.frac (2079441541679835928251) (1000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (2593304248691455670694935066005930962092188688846444961240954565311020077872331902239471197979054343333784376070940423023259806734403733815256786776788828160 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (247316765660424773282521730995743843278139943012852188228698212176420219218476476882884139821916040738466680152029077818227749513092397099996260335616000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-850763043193325943367377997988270915916297650531161625493849299917712384491683971426183869596955079425181421318051197772567901327691261124459092315493630527 : Int) * 1000000000000000000000 + (2079441541679835928251 : Int) * 2593304248691455670694935066005930962092188688846444961240954565311020077872331902239471197979054343333784376070940423023259806734403733815256786776788828160) * (247316765660424773282521730995743843278139943012852188228698212176420219218476476882884139821916040738466680152029077818227749513092397099996260335616000000000000000000000 : Int) = (433145670104074790113649772123465331828938275466139219989670949393295899801886693934455731695428586728004040124523662188814163660430513316317988689960095283311882962528241 : Int) * 2593304248691455670694935066005930962092188688846444961240954565311020077872331902239471197979054343333784376070940423023259806734403733815256786776788828160 * 1000000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS002G002082E0LogY * q11EdgeS002G002082E0LogH0)) - ((2 : Rat) * (((-q11EdgeS002G002082E0LogY) * q11EdgeS002G002082E0LogP6) / ((1 : Rat) - (q11EdgeS002G002082E0LogY ^ 2))))) + ((q11EdgeS002G002082E0LogK : Rat) * L2.lo)) = N3.frac (433145670104074790113649772123465331828938275466139219989670949393295899801886693934455731695428586728004040124523662188814163660430513316317988689960095283311882962528241) (247316765660424773282521730995743843278139943012852188228698212176420219218476476882884139821916040738466680152029077818227749513092397099996260335616000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (69487368137721277830861255136413434571772036807317222933838157518232708166547641709873862566394883255080585813377747494681493224883065 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (235754931699223242790448642364175542008380789895131360112814051391910916170211991112679199816277667575798579642812765729387255157673066710477889706980802560 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (2593304248691455670694935066005930962092188688846444961240954565311020077872331902239471197979054343333784376070940423023259806734403733815256786776788828160 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-22796123821435422155220098830926148758230599831920008963287286103884324533128080814906708394915758196827784329889502080409026556108456 : Int) * 235754931699223242790448642364175542008380789895131360112814051391910916170211991112679199816277667575798579642812765729387255157673066710477889706980802560 + (26842976371693469763173111919511778740670906259503498020645813044073283374007882270729460507443846825073495103761498741043505096836715500710896413 : Int) * 69487368137721277830861255136413434571772036807317222933838157518232708166547641709873862566394883255080585813377747494681493224883065) * (2593304248691455670694935066005930962092188688846444961240954565311020077872331902239471197979054343333784376070940423023259806734403733815256786776788828160 : Int) = (-850763042602780463190121663198462453687038518236401687784772343463504497522071737198010459640906948261416791166434305489814929024734148994051351299853909441 : Int) * 69487368137721277830861255136413434571772036807317222933838157518232708166547641709873862566394883255080585813377747494681493224883065 * 235754931699223242790448642364175542008380789895131360112814051391910916170211991112679199816277667575798579642812765729387255157673066710477889706980802560 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS002G002082E0LogY * q11EdgeS002G002082E0LogH0)) + ((2 : Rat) * (((-q11EdgeS002G002082E0LogY) * q11EdgeS002G002082E0LogP6) / ((1 : Rat) - (q11EdgeS002G002082E0LogY ^ 2))))) = N3.frac (-850763042602780463190121663198462453687038518236401687784772343463504497522071737198010459640906948261416791166434305489814929024734148994051351299853909441) (2593304248691455670694935066005930962092188688846444961240954565311020077872331902239471197979054343333784376070940423023259806734403733815256786776788828160) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (2593304248691455670694935066005930962092188688846444961240954565311020077872331902239471197979054343333784376070940423023259806734403733815256786776788828160 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (791998879910 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (74094407105470162019855287600169456059776819681326998892598701866029145082066625778270605656544409809536696459169726372093137335268678109007336765051109376 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-850763042602780463190121663198462453687038518236401687784772343463504497522071737198010459640906948261416791166434305489814929024734148994051351299853909441 : Int) * 791998879910 + (1 : Int) * 2593304248691455670694935066005930962092188688846444961240954565311020077872331902239471197979054343333784376070940423023259806734403733815256786776788828160) * (74094407105470162019855287600169456059776819681326998892598701866029145082066625778270605656544409809536696459169726372093137335268678109007336765051109376 : Int) = (-24307515502843030985941056401668068879576959652007569921576174287705535515825462608896259378254471041066585848473072638080766192415277455521850656209614539 : Int) * 2593304248691455670694935066005930962092188688846444961240954565311020077872331902239471197979054343333784376070940423023259806734403733815256786776788828160 * 791998879910 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS002G002082E0LogY * q11EdgeS002G002082E0LogH0)) + ((2 : Rat) * (((-q11EdgeS002G002082E0LogY) * q11EdgeS002G002082E0LogP6) / ((1 : Rat) - (q11EdgeS002G002082E0LogY ^ 2))))) + ((q11EdgeS002G002082E0LogUp - q11EdgeS002G002082E0LogDown) / q11EdgeS002G002082E0LogDown)) = N3.frac (-24307515502843030985941056401668068879576959652007569921576174287705535515825462608896259378254471041066585848473072638080766192415277455521850656209614539) (74094407105470162019855287600169456059776819681326998892598701866029145082066625778270605656544409809536696459169726372093137335268678109007336765051109376) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (3 : Int) * (693147180559945309418 : Int) * (500000000000000000000 : Int) = (1039720770839917964127 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS002G002082E0LogK : Rat) * L2.hi) = N3.frac (1039720770839917964127) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (74094407105470162019855287600169456059776819681326998892598701866029145082066625778270605656544409809536696459169726372093137335268678109007336765051109376 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (35330966522917824754645961570820549039734277573264598318385458882345745602639496697554877117416577248352382878861296831175392787584628157142322905088000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-24307515502843030985941056401668068879576959652007569921576174287705535515825462608896259378254471041066585848473072638080766192415277455521850656209614539 : Int) * 500000000000000000000 + (1039720770839917964127 : Int) * 74094407105470162019855287600169456059776819681326998892598701866029145082066625778270605656544409809536696459169726372093137335268678109007336765051109376) * (35330966522917824754645961570820549039734277573264598318385458882345745602639496697554877117416577248352382878861296831175392787584628157142322905088000000000000000000000 : Int) = (61877952880100837844430721435782714707807768130448729086247196473050858506177453498852680543822191051259789793716921867680174179967679034123810520907760369183488304321977 : Int) * 74094407105470162019855287600169456059776819681326998892598701866029145082066625778270605656544409809536696459169726372093137335268678109007336765051109376 * 500000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS002G002082E0LogY * q11EdgeS002G002082E0LogH0)) + ((2 : Rat) * (((-q11EdgeS002G002082E0LogY) * q11EdgeS002G002082E0LogP6) / ((1 : Rat) - (q11EdgeS002G002082E0LogY ^ 2))))) + ((q11EdgeS002G002082E0LogUp - q11EdgeS002G002082E0LogDown) / q11EdgeS002G002082E0LogDown)) + ((q11EdgeS002G002082E0LogK : Rat) * L2.hi)) = N3.frac (61877952880100837844430721435782714707807768130448729086247196473050858506177453498852680543822191051259789793716921867680174179967679034123810520907760369183488304321977) (35330966522917824754645961570820549039734277573264598318385458882345745602639496697554877117416577248352382878861296831175392787584628157142322905088000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (247316765660424773282521730995743843278139943012852188228698212176420219218476476882884139821916040738466680152029077818227749513092397099996260335616000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (1925662821638 : Int) * 247316765660424773282521730995743843278139943012852188228698212176420219218476476882884139821916040738466680152029077818227749513092397099996260335616000000000000000000000 ≤ (433145670104074790113649772123465331828938275466139219989670949393295899801886693934455731695428586728004040124523662188814163660430513316317988689960095283311882962528241 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 219978339447381126526742429490484133243551258380374966830726022553107105964575852144439811301807413616664747380279149551834194780068610198054726579300324413027474280022016 rfl
  have hInt115 : (433145670104074790113649772123465331828938275466139219989670949393295899801886693934455731695428586728004040124523662188814163660430513316317988689960095283311882962528241 : Int) * 1099511627776 < ((1925662821638 : Int)+1) * 247316765660424773282521730995743843278139943012852188228698212176420219218476476882884139821916040738466680152029077818227749513092397099996260335616000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 27338426213043646755779301505259710034588684632477221397972189623313113253900624738444328520108627121801932771749928266393554733023786901941533756315675586972525719977983 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS002G002082E0LogY * q11EdgeS002G002082E0LogH0)) - ((2 : Rat) * (((-q11EdgeS002G002082E0LogY) * q11EdgeS002G002082E0LogP6) / ((1 : Rat) - (q11EdgeS002G002082E0LogY ^ 2))))) + ((q11EdgeS002G002082E0LogK : Rat) * L2.lo))) = N3.frac (1925662821638) 1099511627776 := root129_rdn_cert (1925662821638 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (35330966522917824754645961570820549039734277573264598318385458882345745602639496697554877117416577248352382878861296831175392787584628157142322905088000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((1925662821891 : Int)-1) * 35330966522917824754645961570820549039734277573264598318385458882345745602639496697554877117416577248352382878861296831175392787584628157142322905088000000000000000000000 < (61877952880100837844430721435782714707807768130448729086247196473050858506177453498852680543822191051259789793716921867680174179967679034123810520907760369183488304321977 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 23239803739406335560672954372096666114010809510600669080161573146595805051196800102267172754091163931517134263116596710100331609142472001745365895159933506914987280433151 rfl
  have hInt119 : (61877952880100837844430721435782714707807768130448729086247196473050858506177453498852680543822191051259789793716921867680174179967679034123810520907760369183488304321977 : Int) * 1099511627776 ≤ (1925662821891 : Int) * 35330966522917824754645961570820549039734277573264598318385458882345745602639496697554877117416577248352382878861296831175392787584628157142322905088000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 12091162783511489193973007198723882925723468062663929238223885735749940551442696595287704363325413316835248615744700121075061178442156155396957009928066493085012719566848 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS002G002082E0LogY * q11EdgeS002G002082E0LogH0)) + ((2 : Rat) * (((-q11EdgeS002G002082E0LogY) * q11EdgeS002G002082E0LogP6) / ((1 : Rat) - (q11EdgeS002G002082E0LogY ^ 2))))) + ((q11EdgeS002G002082E0LogUp - q11EdgeS002G002082E0LogDown) / q11EdgeS002G002082E0LogDown)) + ((q11EdgeS002G002082E0LogK : Rat) * L2.hi))) = N3.frac (1925662821891) 1099511627776 := root129_rup_cert (1925662821891 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS002G002082E0LogPositive.lo = N3.frac (962831410819) (549755813888) := rfl
  have hBridge122 : q11EdgeS002G002082E0LogPositive.hi = N3.frac (1925662821891) (1099511627776) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (1925662821638 : Int) * 549755813888 = (962831410819 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS002G002082E0LogY * q11EdgeS002G002082E0LogH0)) - ((2 : Rat) * (((-q11EdgeS002G002082E0LogY) * q11EdgeS002G002082E0LogP6) / ((1 : Rat) - (q11EdgeS002G002082E0LogY ^ 2))))) + ((q11EdgeS002G002082E0LogK : Rat) * L2.lo))) = q11EdgeS002G002082E0LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (1925662821891 : Int) * 1099511627776 = (1925662821891 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS002G002082E0LogY * q11EdgeS002G002082E0LogH0)) + ((2 : Rat) * (((-q11EdgeS002G002082E0LogY) * q11EdgeS002G002082E0LogP6) / ((1 : Rat) - (q11EdgeS002G002082E0LogY ^ 2))))) + ((q11EdgeS002G002082E0LogUp - q11EdgeS002G002082E0LogDown) / q11EdgeS002G002082E0LogDown)) + ((q11EdgeS002G002082E0LogK : Rat) * L2.hi))) = q11EdgeS002G002082E0LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS002G002082E0LogValue : QI := ⟨((962831410819 : Rat) / 549755813888), ((1925662821891 : Rat) / 1099511627776)⟩
theorem q11EdgeS002G002082E0LogValue_exact : logI q11EdgeS002G002082E0LogArgument = q11EdgeS002G002082E0LogValue := by
  refine q11LogI082_exact q11EdgeS002G002082E0LogArgument q11EdgeS002G002082E0LogK q11EdgeS002G002082E0LogPositive q11EdgeS002G002082E0LogValue q11EdgeS002G002082E0LogK_exact q11EdgeS002G002082E0LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G002082E0LogArgument = N3.frac (232356497838104927458536317045507255816561) (40321816994100708375080764285314025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (40321816994100708375080764285314025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 40321816994100708375080764285314024999999 rfl
  have hInt7 : (0 : Int) * 40321816994100708375080764285314025000000 < (232356497838104927458536317045507255816561 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 232356497838104927458536317045507255816560 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS002G002082E0LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS002G002082E0LogPositive.lo = N3.frac (962831410819) (549755813888) := rfl
  have hBridge10 : q11EdgeS002G002082E0LogPositive.hi = N3.frac (1925662821891) (1099511627776) := rfl
  have hBridge11 : q11EdgeS002G002082E0LogValue.lo = N3.frac (962831410819) (549755813888) := rfl
  have hBridge12 : q11EdgeS002G002082E0LogValue.hi = N3.frac (1925662821891) (1099511627776) := rfl
  have hInt13 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (962831410819 : Int) * 549755813888 = (962831410819 : Int) * 549755813888 := rfl
  have hBridge16 : q11EdgeS002G002082E0LogPositive.lo = q11EdgeS002G002082E0LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1925662821891 : Int) * 1099511627776 = (1925662821891 : Int) * 1099511627776 := rfl
  have hBridge20 : q11EdgeS002G002082E0LogPositive.hi = q11EdgeS002G002082E0LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS002G002082E0AtanMagnitude : Rat := ((481159399802729526169 : Rat) / 29019473110000000000)
def q11EdgeS002G002082E0AtanReduced : Rat := ((29019473110000000000 : Rat) / 481159399802729526169)
def q11EdgeS002G002082E0AtanRatio : Rat := ((29019473110000000000 : Rat) / 481159399802729526169)
def q11EdgeS002G002082E0AtanDown : Rat := ((33156629725 : Rat) / 549755813888)
def q11EdgeS002G002082E0AtanUp : Rat := ((66313259451 : Rat) / 1099511627776)
def q11EdgeS002G002082E0AtanIndex : Nat := 0
theorem q11EdgeS002G002082E0AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS002G002082E0AtanArgument = q11EdgeS002G002082E0AtanMagnitude := by
  have hBridge1 : q11EdgeS002G002082E0AtanArgument = N3.frac (481159399802729526169) (29019473110000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (29019473110000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 29019473109999999999 rfl
  have hInt5 : (0 : Int) * 29019473110000000000 ≤ (481159399802729526169 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 481159399802729526169 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS002G002082E0AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS002G002082E0AtanMagnitude = N3.frac (481159399802729526169) (29019473110000000000) := rfl
  have hInt8 : (29019473110000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (29019473110000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (481159399802729526169 : Int) * 29019473110000000000 = (481159399802729526169 : Int) * 29019473110000000000 := rfl
  have hBridge11 : q11EdgeS002G002082E0AtanArgument = q11EdgeS002G002082E0AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS002G002082E0AtanReduced_exact : q11AtanPArg082 q11EdgeS002G002082E0AtanMagnitude = q11EdgeS002G002082E0AtanReduced := by
  have hBridge1 : q11EdgeS002G002082E0AtanMagnitude = N3.frac (481159399802729526169) (29019473110000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (29019473110000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 29019473109999999999 rfl
  have hInt5 : (1 : Int) * 29019473110000000000 < (481159399802729526169 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 452139926692729526168 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS002G002082E0AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (29019473110000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (481159399802729526169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (481159399802729526169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 29019473110000000000 * (481159399802729526169 : Int) = (29019473110000000000 : Int) * 1 * (481159399802729526169 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS002G002082E0AtanMagnitude) = N3.frac (29019473110000000000) (481159399802729526169) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS002G002082E0AtanReduced = N3.frac (29019473110000000000) (481159399802729526169) := rfl
  have hInt14 : (481159399802729526169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (481159399802729526169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (29019473110000000000 : Int) * 481159399802729526169 = (29019473110000000000 : Int) * 481159399802729526169 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS002G002082E0AtanMagnitude) = q11EdgeS002G002082E0AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS002G002082E0AtanIndex_exact : atIdx q11EdgeS002G002082E0AtanReduced = q11EdgeS002G002082E0AtanIndex := by
  have hBridge1 : q11EdgeS002G002082E0AtanReduced = N3.frac (29019473110000000000) (481159399802729526169) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (481159399802729526169 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 481159399802729526168 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (29019473110000000000 : Int) * 8 < (1 : Int) * 481159399802729526169 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 249003614922729526168 rfl
  have hBridge13 : q11EdgeS002G002082E0AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS002G002082E0AtanIndex]
theorem q11EdgeS002G002082E0AtanRatio_exact : (q11EdgeS002G002082E0AtanReduced - (q11EdgeS002G002082E0AtanIndex : Rat) / 4) / (1 + q11EdgeS002G002082E0AtanReduced * ((q11EdgeS002G002082E0AtanIndex : Rat) / 4)) = q11EdgeS002G002082E0AtanRatio := by
  have hBridge1 : q11EdgeS002G002082E0AtanReduced = N3.frac (29019473110000000000) (481159399802729526169) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS002G002082E0AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS002G002082E0AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS002G002082E0AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS002G002082E0AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (481159399802729526169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (481159399802729526169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((29019473110000000000 : Int) * 1 - (0 : Int) * 481159399802729526169) * (481159399802729526169 : Int) = (29019473110000000000 : Int) * 481159399802729526169 * 1 := rfl
  have hBridge16 : (q11EdgeS002G002082E0AtanReduced - ((q11EdgeS002G002082E0AtanIndex : Rat) / (4 : Rat))) = N3.frac (29019473110000000000) (481159399802729526169) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (481159399802729526169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (29019473110000000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 481159399802729526169 * 1 := rfl
  have hBridge22 : (q11EdgeS002G002082E0AtanReduced * ((q11EdgeS002G002082E0AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS002G002082E0AtanReduced * ((q11EdgeS002G002082E0AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (481159399802729526169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (481159399802729526169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (29019473110000000000 : Int) * 1 * (481159399802729526169 : Int) = (29019473110000000000 : Int) * 481159399802729526169 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS002G002082E0AtanReduced - ((q11EdgeS002G002082E0AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS002G002082E0AtanReduced * ((q11EdgeS002G002082E0AtanIndex : Rat) / (4 : Rat))))) = N3.frac (29019473110000000000) (481159399802729526169) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS002G002082E0AtanRatio = N3.frac (29019473110000000000) (481159399802729526169) := rfl
  have hInt35 : (481159399802729526169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (481159399802729526169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (29019473110000000000 : Int) * 481159399802729526169 = (29019473110000000000 : Int) * 481159399802729526169 := rfl
  have hBridge38 : ((q11EdgeS002G002082E0AtanReduced - ((q11EdgeS002G002082E0AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS002G002082E0AtanReduced * ((q11EdgeS002G002082E0AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS002G002082E0AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS002G002082E0AtanDown_exact : rdn q11EdgeS002G002082E0AtanRatio = q11EdgeS002G002082E0AtanDown := by
  have hBridge1 : q11EdgeS002G002082E0AtanRatio = N3.frac (29019473110000000000) (481159399802729526169) := rfl
  have hInt2 : 0 < (481159399802729526169 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (66313259450 : Int) * 481159399802729526169 ≤ (29019473110000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 453279216339538452950 rfl
  have hInt4 : (29019473110000000000 : Int) * 1099511627776 < ((66313259450 : Int)+1) * 481159399802729526169 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 27880183463191073218 rfl
  have hBridge5 : (rdn q11EdgeS002G002082E0AtanRatio) = N3.frac (66313259450) 1099511627776 := root129_rdn_cert (66313259450 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS002G002082E0AtanDown = N3.frac (33156629725) (549755813888) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (66313259450 : Int) * 549755813888 = (33156629725 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS002G002082E0AtanRatio) = q11EdgeS002G002082E0AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS002G002082E0AtanUp_exact : rup q11EdgeS002G002082E0AtanRatio = q11EdgeS002G002082E0AtanUp := by
  have hBridge1 : q11EdgeS002G002082E0AtanRatio = N3.frac (29019473110000000000) (481159399802729526169) := rfl
  have hInt2 : 0 < (481159399802729526169 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((66313259451 : Int)-1) * 481159399802729526169 < (29019473110000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 453279216339538452949 rfl
  have hInt4 : (29019473110000000000 : Int) * 1099511627776 ≤ (66313259451 : Int) * 481159399802729526169 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 27880183463191073219 rfl
  have hBridge5 : (rup q11EdgeS002G002082E0AtanRatio) = N3.frac (66313259451) 1099511627776 := root129_rup_cert (66313259451 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS002G002082E0AtanUp = N3.frac (66313259451) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (66313259451 : Int) * 1099511627776 = (66313259451 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS002G002082E0AtanRatio) = q11EdgeS002G002082E0AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS002G002082E0AtanH0 : Rat := ((1745443486817852572283424355071018904264584264738953044425189362261351948106002387535899808869579424089709198160005858857 : Rat) / (693 * 2 ^ 390))
def q11EdgeS002G002082E0AtanH1 : Rat := ((1923198930350983371168503149742072186415277712744908620676057511846636988877563660277376003099551 : Rat) / (693 * 2 ^ 312))
def q11EdgeS002G002082E0AtanH2 : Rat := ((19082073201464418940439762637716604450909607547678914792164467972458776637 : Rat) / (3465 * 2 ^ 234))
def q11EdgeS002G002082E0AtanH3 : Rat := ((9017533363584715565747626724567441670299680189039 : Rat) / (693 * 2 ^ 156))
def q11EdgeS002G002082E0AtanH4 : Rat := ((3314651745087743448261359 : Rat) / (99 * 2 ^ 78))
def q11EdgeS002G002082E0AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS002G002082E0AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS002G002082E0AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS002G002082E0AtanP1 : Rat := ((1099362094720753575625 : Rat) / (1 * 2 ^ 78))
def q11EdgeS002G002082E0AtanP2 : Rat := ((1208597015308803156833660434276222594140625 : Rat) / (1 * 2 ^ 156))
def q11EdgeS002G002082E0AtanP3 : Rat := ((1328685746423136515403986083538005856866227374114018642822265625 : Rat) / (1 * 2 ^ 234))
def q11EdgeS002G002082E0AtanP4 : Rat := ((1460706745413347372238837094450126908476477675804634267125057510576276440582275390625 : Rat) / (1 * 2 ^ 312))
def q11EdgeS002G002082E0AtanP5 : Rat := ((1605845627410352072390112103420906993985261659936284268852438281673349004223009351570290813541412353515625 : Rat) / (1 * 2 ^ 390))
def q11EdgeS002G002082E0AtanP6 : Rat := ((1765405812748007429437815992226855014722091173900917090335175222798008492291119606786164312005950453059468884527683258056640625 : Rat) / (1 * 2 ^ 468))
theorem q11EdgeS002G002082E0AtanH6_exact : hsum (-q11EdgeS002G002082E0AtanDown ^ 2) 6 0 = q11EdgeS002G002082E0AtanH6 := by
  have hBridge1 : q11EdgeS002G002082E0AtanDown = N3.frac (33156629725) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (33156629725 : Int) * (33156629725 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1099362094720753575625 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS002G002082E0AtanDown * q11EdgeS002G002082E0AtanDown) = N3.frac (1099362094720753575625) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G002082E0AtanDown ^ 2) = (q11EdgeS002G002082E0AtanDown * q11EdgeS002G002082E0AtanDown) := pow_two q11EdgeS002G002082E0AtanDown
  have hBridge8 : (q11EdgeS002G002082E0AtanDown ^ 2) = N3.frac (1099362094720753575625) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G002082E0AtanDown ^ 2)) = N3.frac (-1099362094720753575625) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1099362094720753575625) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G002082E0AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS002G002082E0AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS002G002082E0AtanH5_exact : hsum (-q11EdgeS002G002082E0AtanDown ^ 2) 5 1 = q11EdgeS002G002082E0AtanH5 := by
  have hBridge1 : q11EdgeS002G002082E0AtanDown = N3.frac (33156629725) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (33156629725 : Int) * (33156629725 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1099362094720753575625 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS002G002082E0AtanDown * q11EdgeS002G002082E0AtanDown) = N3.frac (1099362094720753575625) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G002082E0AtanDown ^ 2) = (q11EdgeS002G002082E0AtanDown * q11EdgeS002G002082E0AtanDown) := pow_two q11EdgeS002G002082E0AtanDown
  have hBridge8 : (q11EdgeS002G002082E0AtanDown ^ 2) = N3.frac (1099362094720753575625) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G002082E0AtanDown ^ 2)) = N3.frac (-1099362094720753575625) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1099362094720753575625) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G002082E0AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G002082E0AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-1099362094720753575625 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS002G002082E0AtanDown ^ 2)) * q11EdgeS002G002082E0AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS002G002082E0AtanDown ^ 2)) * q11EdgeS002G002082E0AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS002G002082E0AtanDown ^ 2)) * q11EdgeS002G002082E0AtanH6)) = q11EdgeS002G002082E0AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G002082E0AtanDown ^ 2) 5 0 q11EdgeS002G002082E0AtanH6 q11EdgeS002G002082E0AtanH5 q11EdgeS002G002082E0AtanH6_exact hBridge33
private theorem root158SharedFracBridge_19d1b53103474f3e : q11EdgeS002G002082E0AtanH4 = N3.frac (3314651745087743448261359) (((99 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS002G002082E0AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G002082E0AtanH4_exact : hsum (-q11EdgeS002G002082E0AtanDown ^ 2) 4 2 = q11EdgeS002G002082E0AtanH4 := by
  have hBridge1 : q11EdgeS002G002082E0AtanDown = N3.frac (33156629725) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (33156629725 : Int) * (33156629725 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1099362094720753575625 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS002G002082E0AtanDown * q11EdgeS002G002082E0AtanDown) = N3.frac (1099362094720753575625) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G002082E0AtanDown ^ 2) = (q11EdgeS002G002082E0AtanDown * q11EdgeS002G002082E0AtanDown) := pow_two q11EdgeS002G002082E0AtanDown
  have hBridge8 : (q11EdgeS002G002082E0AtanDown ^ 2) = N3.frac (1099362094720753575625) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G002082E0AtanDown ^ 2)) = N3.frac (-1099362094720753575625) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1099362094720753575625) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G002082E0AtanH4 = N3.frac (3314651745087743448261359) (((99 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_19d1b53103474f3e
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G002082E0AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-1099362094720753575625 : Int) * (1 : Int) * (((11 * 2 ^ 78 : Nat) : Int) : Int) = (-1099362094720753575625 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS002G002082E0AtanDown ^ 2)) * q11EdgeS002G002082E0AtanH5) = N3.frac (-1099362094720753575625) (((11 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 78 : Nat) : Int) + (-1099362094720753575625 : Int) * 9) * (((99 * 2 ^ 78 : Nat) : Int) : Int) = (3314651745087743448261359 : Int) * 9 * ((11 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS002G002082E0AtanDown ^ 2)) * q11EdgeS002G002082E0AtanH5)) = N3.frac (3314651745087743448261359) (((99 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (3314651745087743448261359 : Int) * ((99 * 2 ^ 78 : Nat) : Int) = (3314651745087743448261359 : Int) * ((99 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS002G002082E0AtanDown ^ 2)) * q11EdgeS002G002082E0AtanH5)) = q11EdgeS002G002082E0AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G002082E0AtanDown ^ 2) 4 1 q11EdgeS002G002082E0AtanH5 q11EdgeS002G002082E0AtanH4 q11EdgeS002G002082E0AtanH5_exact hBridge33
private theorem root158SharedFracBridge_e6274c095dd49413 : q11EdgeS002G002082E0AtanH3 = N3.frac (9017533363584715565747626724567441670299680189039) (((693 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS002G002082E0AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G002082E0AtanH3_exact : hsum (-q11EdgeS002G002082E0AtanDown ^ 2) 3 3 = q11EdgeS002G002082E0AtanH3 := by
  have hBridge1 : q11EdgeS002G002082E0AtanDown = N3.frac (33156629725) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (33156629725 : Int) * (33156629725 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1099362094720753575625 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS002G002082E0AtanDown * q11EdgeS002G002082E0AtanDown) = N3.frac (1099362094720753575625) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G002082E0AtanDown ^ 2) = (q11EdgeS002G002082E0AtanDown * q11EdgeS002G002082E0AtanDown) := pow_two q11EdgeS002G002082E0AtanDown
  have hBridge8 : (q11EdgeS002G002082E0AtanDown ^ 2) = N3.frac (1099362094720753575625) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G002082E0AtanDown ^ 2)) = N3.frac (-1099362094720753575625) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1099362094720753575625) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G002082E0AtanH3 = N3.frac (9017533363584715565747626724567441670299680189039) (((693 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_e6274c095dd49413
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G002082E0AtanH4 = N3.frac (3314651745087743448261359) (((99 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_19d1b53103474f3e
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-1099362094720753575625 : Int) * (3314651745087743448261359 : Int) * (((99 * 2 ^ 156 : Nat) : Int) : Int) = (-3644002485749462948239025409222787688771774375 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((99 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G002082E0AtanDown ^ 2)) * q11EdgeS002G002082E0AtanH4) = N3.frac (-3644002485749462948239025409222787688771774375) (((99 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 156 : Nat) : Int) + (-3644002485749462948239025409222787688771774375 : Int) * 7) * (((693 * 2 ^ 156 : Nat) : Int) : Int) = (9017533363584715565747626724567441670299680189039 : Int) * 7 * ((99 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS002G002082E0AtanDown ^ 2)) * q11EdgeS002G002082E0AtanH4)) = N3.frac (9017533363584715565747626724567441670299680189039) (((693 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (9017533363584715565747626724567441670299680189039 : Int) * ((693 * 2 ^ 156 : Nat) : Int) = (9017533363584715565747626724567441670299680189039 : Int) * ((693 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS002G002082E0AtanDown ^ 2)) * q11EdgeS002G002082E0AtanH4)) = q11EdgeS002G002082E0AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G002082E0AtanDown ^ 2) 3 2 q11EdgeS002G002082E0AtanH4 q11EdgeS002G002082E0AtanH3 q11EdgeS002G002082E0AtanH4_exact hBridge33
private theorem root158SharedFracBridge_7d78d19edd75a459 : q11EdgeS002G002082E0AtanH2 = N3.frac (19082073201464418940439762637716604450909607547678914792164467972458776637) (((3465 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS002G002082E0AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G002082E0AtanH2_exact : hsum (-q11EdgeS002G002082E0AtanDown ^ 2) 2 4 = q11EdgeS002G002082E0AtanH2 := by
  have hBridge1 : q11EdgeS002G002082E0AtanDown = N3.frac (33156629725) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (33156629725 : Int) * (33156629725 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1099362094720753575625 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS002G002082E0AtanDown * q11EdgeS002G002082E0AtanDown) = N3.frac (1099362094720753575625) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G002082E0AtanDown ^ 2) = (q11EdgeS002G002082E0AtanDown * q11EdgeS002G002082E0AtanDown) := pow_two q11EdgeS002G002082E0AtanDown
  have hBridge8 : (q11EdgeS002G002082E0AtanDown ^ 2) = N3.frac (1099362094720753575625) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G002082E0AtanDown ^ 2)) = N3.frac (-1099362094720753575625) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1099362094720753575625) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G002082E0AtanH2 = N3.frac (19082073201464418940439762637716604450909607547678914792164467972458776637) (((3465 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_7d78d19edd75a459
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G002082E0AtanH3 = N3.frac (9017533363584715565747626724567441670299680189039) (((693 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_e6274c095dd49413
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-1099362094720753575625 : Int) * (9017533363584715565747626724567441670299680189039 : Int) * (((693 * 2 ^ 234 : Nat) : Int) : Int) = (-9913534367804775665876122503062020656973304635479347749209835182574375 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((693 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G002082E0AtanDown ^ 2)) * q11EdgeS002G002082E0AtanH3) = N3.frac (-9913534367804775665876122503062020656973304635479347749209835182574375) (((693 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 234 : Nat) : Int) + (-9913534367804775665876122503062020656973304635479347749209835182574375 : Int) * 5) * (((3465 * 2 ^ 234 : Nat) : Int) : Int) = (19082073201464418940439762637716604450909607547678914792164467972458776637 : Int) * 5 * ((693 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS002G002082E0AtanDown ^ 2)) * q11EdgeS002G002082E0AtanH3)) = N3.frac (19082073201464418940439762637716604450909607547678914792164467972458776637) (((3465 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (19082073201464418940439762637716604450909607547678914792164467972458776637 : Int) * ((3465 * 2 ^ 234 : Nat) : Int) = (19082073201464418940439762637716604450909607547678914792164467972458776637 : Int) * ((3465 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS002G002082E0AtanDown ^ 2)) * q11EdgeS002G002082E0AtanH3)) = q11EdgeS002G002082E0AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G002082E0AtanDown ^ 2) 2 3 q11EdgeS002G002082E0AtanH3 q11EdgeS002G002082E0AtanH2 q11EdgeS002G002082E0AtanH3_exact hBridge33
private theorem root158SharedFracBridge_5a0c278e031593a3 : q11EdgeS002G002082E0AtanH1 = N3.frac (1923198930350983371168503149742072186415277712744908620676057511846636988877563660277376003099551) (((693 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS002G002082E0AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G002082E0AtanH1_exact : hsum (-q11EdgeS002G002082E0AtanDown ^ 2) 1 5 = q11EdgeS002G002082E0AtanH1 := by
  have hBridge1 : q11EdgeS002G002082E0AtanDown = N3.frac (33156629725) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (33156629725 : Int) * (33156629725 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1099362094720753575625 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS002G002082E0AtanDown * q11EdgeS002G002082E0AtanDown) = N3.frac (1099362094720753575625) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G002082E0AtanDown ^ 2) = (q11EdgeS002G002082E0AtanDown * q11EdgeS002G002082E0AtanDown) := pow_two q11EdgeS002G002082E0AtanDown
  have hBridge8 : (q11EdgeS002G002082E0AtanDown ^ 2) = N3.frac (1099362094720753575625) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G002082E0AtanDown ^ 2)) = N3.frac (-1099362094720753575625) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1099362094720753575625) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G002082E0AtanH1 = N3.frac (1923198930350983371168503149742072186415277712744908620676057511846636988877563660277376003099551) (((693 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_5a0c278e031593a3
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G002082E0AtanH2 = N3.frac (19082073201464418940439762637716604450909607547678914792164467972458776637) (((3465 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_7d78d19edd75a459
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((693 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-1099362094720753575625 : Int) * (19082073201464418940439762637716604450909607547678914792164467972458776637 : Int) * (((693 * 2 ^ 312 : Nat) : Int) : Int) = (-4195621593275335992629717934359604495756446100352277205843313961694091807311211032406192534625 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((3465 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G002082E0AtanDown ^ 2)) * q11EdgeS002G002082E0AtanH2) = N3.frac (-4195621593275335992629717934359604495756446100352277205843313961694091807311211032406192534625) (((693 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((693 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 312 : Nat) : Int) + (-4195621593275335992629717934359604495756446100352277205843313961694091807311211032406192534625 : Int) * 3) * (((693 * 2 ^ 312 : Nat) : Int) : Int) = (1923198930350983371168503149742072186415277712744908620676057511846636988877563660277376003099551 : Int) * 3 * ((693 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS002G002082E0AtanDown ^ 2)) * q11EdgeS002G002082E0AtanH2)) = N3.frac (1923198930350983371168503149742072186415277712744908620676057511846636988877563660277376003099551) (((693 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (1923198930350983371168503149742072186415277712744908620676057511846636988877563660277376003099551 : Int) * ((693 * 2 ^ 312 : Nat) : Int) = (1923198930350983371168503149742072186415277712744908620676057511846636988877563660277376003099551 : Int) * ((693 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS002G002082E0AtanDown ^ 2)) * q11EdgeS002G002082E0AtanH2)) = q11EdgeS002G002082E0AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G002082E0AtanDown ^ 2) 1 4 q11EdgeS002G002082E0AtanH2 q11EdgeS002G002082E0AtanH1 q11EdgeS002G002082E0AtanH2_exact hBridge33
private theorem root158SharedFracBridge_195155de0d811a31 : q11EdgeS002G002082E0AtanH0 = N3.frac (1745443486817852572283424355071018904264584264738953044425189362261351948106002387535899808869579424089709198160005858857) (((693 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS002G002082E0AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G002082E0AtanH0_exact : hsum (-q11EdgeS002G002082E0AtanDown ^ 2) 0 6 = q11EdgeS002G002082E0AtanH0 := by
  have hBridge1 : q11EdgeS002G002082E0AtanDown = N3.frac (33156629725) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (33156629725 : Int) * (33156629725 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1099362094720753575625 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS002G002082E0AtanDown * q11EdgeS002G002082E0AtanDown) = N3.frac (1099362094720753575625) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G002082E0AtanDown ^ 2) = (q11EdgeS002G002082E0AtanDown * q11EdgeS002G002082E0AtanDown) := pow_two q11EdgeS002G002082E0AtanDown
  have hBridge8 : (q11EdgeS002G002082E0AtanDown ^ 2) = N3.frac (1099362094720753575625) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G002082E0AtanDown ^ 2)) = N3.frac (-1099362094720753575625) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1099362094720753575625) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G002082E0AtanH0 = N3.frac (1745443486817852572283424355071018904264584264738953044425189362261351948106002387535899808869579424089709198160005858857) (((693 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_195155de0d811a31
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G002082E0AtanH1 = N3.frac (1923198930350983371168503149742072186415277712744908620676057511846636988877563660277376003099551) (((693 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_5a0c278e031593a3
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-1099362094720753575625 : Int) * (1923198930350983371168503149742072186415277712744908620676057511846636988877563660277376003099551 : Int) * (((693 * 2 ^ 390 : Nat) : Int) : Int) = (-2114292004635369739575631450550655218312331384730446191653346803754303903441897501545728067076354411346366466082044375 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((693 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G002082E0AtanDown ^ 2)) * q11EdgeS002G002082E0AtanH1) = N3.frac (-2114292004635369739575631450550655218312331384730446191653346803754303903441897501545728067076354411346366466082044375) (((693 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((693 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 390 : Nat) : Int) + (-2114292004635369739575631450550655218312331384730446191653346803754303903441897501545728067076354411346366466082044375 : Int) * 1) * (((693 * 2 ^ 390 : Nat) : Int) : Int) = (1745443486817852572283424355071018904264584264738953044425189362261351948106002387535899808869579424089709198160005858857 : Int) * 1 * ((693 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS002G002082E0AtanDown ^ 2)) * q11EdgeS002G002082E0AtanH1)) = N3.frac (1745443486817852572283424355071018904264584264738953044425189362261351948106002387535899808869579424089709198160005858857) (((693 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (1745443486817852572283424355071018904264584264738953044425189362261351948106002387535899808869579424089709198160005858857 : Int) * ((693 * 2 ^ 390 : Nat) : Int) = (1745443486817852572283424355071018904264584264738953044425189362261351948106002387535899808869579424089709198160005858857 : Int) * ((693 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS002G002082E0AtanDown ^ 2)) * q11EdgeS002G002082E0AtanH1)) = q11EdgeS002G002082E0AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G002082E0AtanDown ^ 2) 0 5 q11EdgeS002G002082E0AtanH1 q11EdgeS002G002082E0AtanH0 q11EdgeS002G002082E0AtanH1_exact hBridge33
theorem q11EdgeS002G002082E0AtanP0_exact : (q11EdgeS002G002082E0AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS002G002082E0AtanP0 := by
  have hBridge1 : q11EdgeS002G002082E0AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS002G002082E0AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_d8803aaca2e67efb : q11EdgeS002G002082E0AtanP1 = N3.frac (1099362094720753575625) (((1 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS002G002082E0AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G002082E0AtanP1_exact : (q11EdgeS002G002082E0AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS002G002082E0AtanP1 := by
  have hBridge1 : q11EdgeS002G002082E0AtanP1 = N3.frac (1099362094720753575625) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_d8803aaca2e67efb
  have hBridge2 : q11EdgeS002G002082E0AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS002G002082E0AtanDown = N3.frac (33156629725) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (33156629725 : Int) * (33156629725 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1099362094720753575625 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS002G002082E0AtanDown * q11EdgeS002G002082E0AtanDown) = N3.frac (1099362094720753575625) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G002082E0AtanDown ^ 2) = (q11EdgeS002G002082E0AtanDown * q11EdgeS002G002082E0AtanDown) := pow_two q11EdgeS002G002082E0AtanDown
  have hBridge10 : (q11EdgeS002G002082E0AtanDown ^ 2) = N3.frac (1099362094720753575625) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (1099362094720753575625 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1099362094720753575625 : Int) * 1 * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G002082E0AtanP0 * (q11EdgeS002G002082E0AtanDown ^ 2)) = N3.frac (1099362094720753575625) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1099362094720753575625 : Int) * ((1 * 2 ^ 78 : Nat) : Int) = (1099362094720753575625 : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G002082E0AtanP0 * (q11EdgeS002G002082E0AtanDown ^ 2)) = q11EdgeS002G002082E0AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G002082E0AtanDown ^ 2) 0 q11EdgeS002G002082E0AtanP0 q11EdgeS002G002082E0AtanP1 q11EdgeS002G002082E0AtanP0_exact hBridge19
private theorem root158SharedFracBridge_b27b9d223bbccf93 : q11EdgeS002G002082E0AtanP2 = N3.frac (1208597015308803156833660434276222594140625) (((1 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS002G002082E0AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G002082E0AtanP2_exact : (q11EdgeS002G002082E0AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS002G002082E0AtanP2 := by
  have hBridge1 : q11EdgeS002G002082E0AtanP2 = N3.frac (1208597015308803156833660434276222594140625) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_b27b9d223bbccf93
  have hBridge2 : q11EdgeS002G002082E0AtanP1 = N3.frac (1099362094720753575625) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_d8803aaca2e67efb
  have hBridge3 : q11EdgeS002G002082E0AtanDown = N3.frac (33156629725) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (33156629725 : Int) * (33156629725 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1099362094720753575625 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS002G002082E0AtanDown * q11EdgeS002G002082E0AtanDown) = N3.frac (1099362094720753575625) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G002082E0AtanDown ^ 2) = (q11EdgeS002G002082E0AtanDown * q11EdgeS002G002082E0AtanDown) := pow_two q11EdgeS002G002082E0AtanDown
  have hBridge10 : (q11EdgeS002G002082E0AtanDown ^ 2) = N3.frac (1099362094720753575625) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1099362094720753575625 : Int) * (1099362094720753575625 : Int) * (((1 * 2 ^ 156 : Nat) : Int) : Int) = (1208597015308803156833660434276222594140625 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G002082E0AtanP1 * (q11EdgeS002G002082E0AtanDown ^ 2)) = N3.frac (1208597015308803156833660434276222594140625) (((1 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1208597015308803156833660434276222594140625 : Int) * ((1 * 2 ^ 156 : Nat) : Int) = (1208597015308803156833660434276222594140625 : Int) * ((1 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G002082E0AtanP1 * (q11EdgeS002G002082E0AtanDown ^ 2)) = q11EdgeS002G002082E0AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G002082E0AtanDown ^ 2) 1 q11EdgeS002G002082E0AtanP1 q11EdgeS002G002082E0AtanP2 q11EdgeS002G002082E0AtanP1_exact hBridge19
private theorem root158SharedFracBridge_656587f459cea3d3 : q11EdgeS002G002082E0AtanP3 = N3.frac (1328685746423136515403986083538005856866227374114018642822265625) (((1 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS002G002082E0AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G002082E0AtanP3_exact : (q11EdgeS002G002082E0AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS002G002082E0AtanP3 := by
  have hBridge1 : q11EdgeS002G002082E0AtanP3 = N3.frac (1328685746423136515403986083538005856866227374114018642822265625) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_656587f459cea3d3
  have hBridge2 : q11EdgeS002G002082E0AtanP2 = N3.frac (1208597015308803156833660434276222594140625) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_b27b9d223bbccf93
  have hBridge3 : q11EdgeS002G002082E0AtanDown = N3.frac (33156629725) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (33156629725 : Int) * (33156629725 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1099362094720753575625 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS002G002082E0AtanDown * q11EdgeS002G002082E0AtanDown) = N3.frac (1099362094720753575625) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G002082E0AtanDown ^ 2) = (q11EdgeS002G002082E0AtanDown * q11EdgeS002G002082E0AtanDown) := pow_two q11EdgeS002G002082E0AtanDown
  have hBridge10 : (q11EdgeS002G002082E0AtanDown ^ 2) = N3.frac (1099362094720753575625) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1208597015308803156833660434276222594140625 : Int) * (1099362094720753575625 : Int) * (((1 * 2 ^ 234 : Nat) : Int) : Int) = (1328685746423136515403986083538005856866227374114018642822265625 : Int) * ((1 * 2 ^ 156 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G002082E0AtanP2 * (q11EdgeS002G002082E0AtanDown ^ 2)) = N3.frac (1328685746423136515403986083538005856866227374114018642822265625) (((1 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1328685746423136515403986083538005856866227374114018642822265625 : Int) * ((1 * 2 ^ 234 : Nat) : Int) = (1328685746423136515403986083538005856866227374114018642822265625 : Int) * ((1 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G002082E0AtanP2 * (q11EdgeS002G002082E0AtanDown ^ 2)) = q11EdgeS002G002082E0AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G002082E0AtanDown ^ 2) 2 q11EdgeS002G002082E0AtanP2 q11EdgeS002G002082E0AtanP3 q11EdgeS002G002082E0AtanP2_exact hBridge19
private theorem root158SharedFracBridge_1de80c48e08c482e : q11EdgeS002G002082E0AtanP4 = N3.frac (1460706745413347372238837094450126908476477675804634267125057510576276440582275390625) (((1 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS002G002082E0AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G002082E0AtanP4_exact : (q11EdgeS002G002082E0AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS002G002082E0AtanP4 := by
  have hBridge1 : q11EdgeS002G002082E0AtanP4 = N3.frac (1460706745413347372238837094450126908476477675804634267125057510576276440582275390625) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_1de80c48e08c482e
  have hBridge2 : q11EdgeS002G002082E0AtanP3 = N3.frac (1328685746423136515403986083538005856866227374114018642822265625) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_656587f459cea3d3
  have hBridge3 : q11EdgeS002G002082E0AtanDown = N3.frac (33156629725) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (33156629725 : Int) * (33156629725 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1099362094720753575625 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS002G002082E0AtanDown * q11EdgeS002G002082E0AtanDown) = N3.frac (1099362094720753575625) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G002082E0AtanDown ^ 2) = (q11EdgeS002G002082E0AtanDown * q11EdgeS002G002082E0AtanDown) := pow_two q11EdgeS002G002082E0AtanDown
  have hBridge10 : (q11EdgeS002G002082E0AtanDown ^ 2) = N3.frac (1099362094720753575625) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1328685746423136515403986083538005856866227374114018642822265625 : Int) * (1099362094720753575625 : Int) * (((1 * 2 ^ 312 : Nat) : Int) : Int) = (1460706745413347372238837094450126908476477675804634267125057510576276440582275390625 : Int) * ((1 * 2 ^ 234 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G002082E0AtanP3 * (q11EdgeS002G002082E0AtanDown ^ 2)) = N3.frac (1460706745413347372238837094450126908476477675804634267125057510576276440582275390625) (((1 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1460706745413347372238837094450126908476477675804634267125057510576276440582275390625 : Int) * ((1 * 2 ^ 312 : Nat) : Int) = (1460706745413347372238837094450126908476477675804634267125057510576276440582275390625 : Int) * ((1 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G002082E0AtanP3 * (q11EdgeS002G002082E0AtanDown ^ 2)) = q11EdgeS002G002082E0AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G002082E0AtanDown ^ 2) 3 q11EdgeS002G002082E0AtanP3 q11EdgeS002G002082E0AtanP4 q11EdgeS002G002082E0AtanP3_exact hBridge19
private theorem root158SharedFracBridge_e4c889beca938965 : q11EdgeS002G002082E0AtanP5 = N3.frac (1605845627410352072390112103420906993985261659936284268852438281673349004223009351570290813541412353515625) (((1 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS002G002082E0AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G002082E0AtanP5_exact : (q11EdgeS002G002082E0AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS002G002082E0AtanP5 := by
  have hBridge1 : q11EdgeS002G002082E0AtanP5 = N3.frac (1605845627410352072390112103420906993985261659936284268852438281673349004223009351570290813541412353515625) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_e4c889beca938965
  have hBridge2 : q11EdgeS002G002082E0AtanP4 = N3.frac (1460706745413347372238837094450126908476477675804634267125057510576276440582275390625) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_1de80c48e08c482e
  have hBridge3 : q11EdgeS002G002082E0AtanDown = N3.frac (33156629725) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (33156629725 : Int) * (33156629725 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1099362094720753575625 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS002G002082E0AtanDown * q11EdgeS002G002082E0AtanDown) = N3.frac (1099362094720753575625) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G002082E0AtanDown ^ 2) = (q11EdgeS002G002082E0AtanDown * q11EdgeS002G002082E0AtanDown) := pow_two q11EdgeS002G002082E0AtanDown
  have hBridge10 : (q11EdgeS002G002082E0AtanDown ^ 2) = N3.frac (1099362094720753575625) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1460706745413347372238837094450126908476477675804634267125057510576276440582275390625 : Int) * (1099362094720753575625 : Int) * (((1 * 2 ^ 390 : Nat) : Int) : Int) = (1605845627410352072390112103420906993985261659936284268852438281673349004223009351570290813541412353515625 : Int) * ((1 * 2 ^ 312 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G002082E0AtanP4 * (q11EdgeS002G002082E0AtanDown ^ 2)) = N3.frac (1605845627410352072390112103420906993985261659936284268852438281673349004223009351570290813541412353515625) (((1 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1605845627410352072390112103420906993985261659936284268852438281673349004223009351570290813541412353515625 : Int) * ((1 * 2 ^ 390 : Nat) : Int) = (1605845627410352072390112103420906993985261659936284268852438281673349004223009351570290813541412353515625 : Int) * ((1 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G002082E0AtanP4 * (q11EdgeS002G002082E0AtanDown ^ 2)) = q11EdgeS002G002082E0AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G002082E0AtanDown ^ 2) 4 q11EdgeS002G002082E0AtanP4 q11EdgeS002G002082E0AtanP5 q11EdgeS002G002082E0AtanP4_exact hBridge19
private theorem root158SharedFracBridge_879ca5e3624f622c : q11EdgeS002G002082E0AtanP6 = N3.frac (1765405812748007429437815992226855014722091173900917090335175222798008492291119606786164312005950453059468884527683258056640625) (((1 * 2 ^ 468 : Nat) : Int)) := by simp only [q11EdgeS002G002082E0AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G002082E0AtanP6_exact : (q11EdgeS002G002082E0AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS002G002082E0AtanP6 := by
  have hBridge1 : q11EdgeS002G002082E0AtanP6 = N3.frac (1765405812748007429437815992226855014722091173900917090335175222798008492291119606786164312005950453059468884527683258056640625) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_879ca5e3624f622c
  have hBridge2 : q11EdgeS002G002082E0AtanP5 = N3.frac (1605845627410352072390112103420906993985261659936284268852438281673349004223009351570290813541412353515625) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_e4c889beca938965
  have hBridge3 : q11EdgeS002G002082E0AtanDown = N3.frac (33156629725) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (33156629725 : Int) * (33156629725 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1099362094720753575625 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS002G002082E0AtanDown * q11EdgeS002G002082E0AtanDown) = N3.frac (1099362094720753575625) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G002082E0AtanDown ^ 2) = (q11EdgeS002G002082E0AtanDown * q11EdgeS002G002082E0AtanDown) := pow_two q11EdgeS002G002082E0AtanDown
  have hBridge10 : (q11EdgeS002G002082E0AtanDown ^ 2) = N3.frac (1099362094720753575625) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1605845627410352072390112103420906993985261659936284268852438281673349004223009351570290813541412353515625 : Int) * (1099362094720753575625 : Int) * (((1 * 2 ^ 468 : Nat) : Int) : Int) = (1765405812748007429437815992226855014722091173900917090335175222798008492291119606786164312005950453059468884527683258056640625 : Int) * ((1 * 2 ^ 390 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G002082E0AtanP5 * (q11EdgeS002G002082E0AtanDown ^ 2)) = N3.frac (1765405812748007429437815992226855014722091173900917090335175222798008492291119606786164312005950453059468884527683258056640625) (((1 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1765405812748007429437815992226855014722091173900917090335175222798008492291119606786164312005950453059468884527683258056640625 : Int) * ((1 * 2 ^ 468 : Nat) : Int) = (1765405812748007429437815992226855014722091173900917090335175222798008492291119606786164312005950453059468884527683258056640625 : Int) * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G002082E0AtanP5 * (q11EdgeS002G002082E0AtanDown ^ 2)) = q11EdgeS002G002082E0AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G002082E0AtanDown ^ 2) 5 q11EdgeS002G002082E0AtanP5 q11EdgeS002G002082E0AtanP6 q11EdgeS002G002082E0AtanP5_exact hBridge19
def q11EdgeS002G002082E0AtanSeries : QI := ⟨((227383624797568408145032099350522817298616491382669600964345650703086670703915365526859916530539680065248578068296746479535630922676545316898033506253885775 : Rat) / (9009 * 2 ^ 507)), ((227383624801001574319554197956359381353211133341269738295173303879769565667793942154550488813704297270576528497963822458716385102722331032168574358588403377 : Rat) / (9009 * 2 ^ 507))⟩
def q11EdgeS002G002082E0AtanShifted : QI := ⟨((227383624797568408145032099350522817298616491382669600964345650703086670703915365526859916530539680065248578068296746479535630922676545316898033506253885775 : Rat) / (9009 * 2 ^ 507)), ((227383624801001574319554197956359381353211133341269738295173303879769565667793942154550488813704297270576528497963822458716385102722331032168574358588403377 : Rat) / (9009 * 2 ^ 507))⟩
def q11EdgeS002G002082E0AtanPositive : QI := ⟨((543778215187538684821465088918417227136680952742128702213678261923639338093136756984067214374300657721520685096501023264913777738091381587224005820077612144826139397757471 : Rat) / (859165191650390625 * 2 ^ 507)), ((543778215187866097063724656487884754812599712143925122827798009011125238610074943502374379203661889865580029750316872677098974670685786424860252057015756997068719763056097 : Rat) / (859165191650390625 * 2 ^ 507))⟩
def q11EdgeS002G002082E0AtanValue : QI := ⟨((830437898087 : Rat) / 549755813888), ((103804737261 : Rat) / 68719476736)⟩
private theorem root158SharedFracBridge_da48b455c70df6a8 : q11EdgeS002G002082E0AtanSeries.lo = N3.frac (227383624797568408145032099350522817298616491382669600964345650703086670703915365526859916530539680065248578068296746479535630922676545316898033506253885775) (((9009 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS002G002082E0AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_90a1c8da76c657a0 : q11EdgeS002G002082E0AtanSeries.hi = N3.frac (227383624801001574319554197956359381353211133341269738295173303879769565667793942154550488813704297270576528497963822458716385102722331032168574358588403377) (((9009 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS002G002082E0AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G002082E0AtanSeries_exact : atser q11EdgeS002G002082E0AtanRatio = q11EdgeS002G002082E0AtanSeries := by
  refine q11Atser082_exact q11EdgeS002G002082E0AtanRatio q11EdgeS002G002082E0AtanDown q11EdgeS002G002082E0AtanUp q11EdgeS002G002082E0AtanH0 q11EdgeS002G002082E0AtanP6 q11EdgeS002G002082E0AtanSeries
    q11EdgeS002G002082E0AtanDown_exact q11EdgeS002G002082E0AtanUp_exact q11EdgeS002G002082E0AtanH0_exact q11EdgeS002G002082E0AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G002082E0AtanDown = N3.frac (33156629725) (549755813888) := rfl
  have hBridge5 : q11EdgeS002G002082E0AtanUp = N3.frac (66313259451) (1099511627776) := rfl
  have hBridge6 : q11EdgeS002G002082E0AtanH0 = N3.frac (1745443486817852572283424355071018904264584264738953044425189362261351948106002387535899808869579424089709198160005858857) (((693 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_195155de0d811a31
  have hBridge7 : q11EdgeS002G002082E0AtanP6 = N3.frac (1765405812748007429437815992226855014722091173900917090335175222798008492291119606786164312005950453059468884527683258056640625) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_879ca5e3624f622c
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (549755813888 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 549755813887 rfl
  have hInt10 : (0 : Int) * 549755813888 ≤ (33156629725 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 33156629725 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS002G002082E0AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((693 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt14 : (((693 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt15 : (33156629725 : Int) * (1745443486817852572283424355071018904264584264738953044425189362261351948106002387535899808869579424089709198160005858857 : Int) * (((693 * 2 ^ 429 : Nat) : Int) : Int) = (57873023398332456258840299096136699887176043897010839878167479147508535221258136213493785107386915781021233066317965565952160724325 : Int) * 549755813888 * ((693 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS002G002082E0AtanDown * q11EdgeS002G002082E0AtanH0) = N3.frac (57873023398332456258840299096136699887176043897010839878167479147508535221258136213493785107386915781021233066317965565952160724325) (((693 * 2 ^ 429 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (33156629725 : Int) * (1765405812748007429437815992226855014722091173900917090335175222798008492291119606786164312005950453059468884527683258056640625 : Int) * (((1 * 2 ^ 507 : Nat) : Int) : Int) = (58534906847648367069418729766949309924399800830723291802167781005307946046302169707896447346190671168788803209443175299465656280517578125 : Int) * 549755813888 * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS002G002082E0AtanDown * q11EdgeS002G002082E0AtanP6) = N3.frac (58534906847648367069418729766949309924399800830723291802167781005307946046302169707896447346190671168788803209443175299465656280517578125) (((1 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (58534906847648367069418729766949309924399800830723291802167781005307946046302169707896447346190671168788803209443175299465656280517578125 : Int) * 1 * (((13 * 2 ^ 507 : Nat) : Int) : Int) = (58534906847648367069418729766949309924399800830723291802167781005307946046302169707896447346190671168788803209443175299465656280517578125 : Int) * ((1 * 2 ^ 507 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS002G002082E0AtanDown * q11EdgeS002G002082E0AtanP6) / (13 : Rat)) = N3.frac (58534906847648367069418729766949309924399800830723291802167781005307946046302169707896447346190671168788803209443175299465656280517578125) (((13 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((693 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt30 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((9009 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt32 : ((57873023398332456258840299096136699887176043897010839878167479147508535221258136213493785107386915781021233066317965565952160724325 : Int) * ((13 * 2 ^ 507 : Nat) : Int) - (58534906847648367069418729766949309924399800830723291802167781005307946046302169707896447346190671168788803209443175299465656280517578125 : Int) * ((693 * 2 ^ 429 : Nat) : Int)) * (((9009 * 2 ^ 507 : Nat) : Int) : Int) = (227383624797568408145032099350522817298616491382669600964345650703086670703915365526859916530539680065248578068296746479535630922676545316898033506253885775 : Int) * ((693 * 2 ^ 429 : Nat) : Int) * ((13 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS002G002082E0AtanDown * q11EdgeS002G002082E0AtanH0) - ((q11EdgeS002G002082E0AtanDown * q11EdgeS002G002082E0AtanP6) / (13 : Rat))) = N3.frac (227383624797568408145032099350522817298616491382669600964345650703086670703915365526859916530539680065248578068296746479535630922676545316898033506253885775) (((9009 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((693 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt35 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((9009 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt37 : ((57873023398332456258840299096136699887176043897010839878167479147508535221258136213493785107386915781021233066317965565952160724325 : Int) * ((13 * 2 ^ 507 : Nat) : Int) + (58534906847648367069418729766949309924399800830723291802167781005307946046302169707896447346190671168788803209443175299465656280517578125 : Int) * ((693 * 2 ^ 429 : Nat) : Int)) * (((9009 * 2 ^ 507 : Nat) : Int) : Int) = (227383624797568489274412990191159575512975948374413156182469602085569108508459838883673136705346895209724599888566986420816879210917510376297638303617167025 : Int) * ((693 * 2 ^ 429 : Nat) : Int) * ((13 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS002G002082E0AtanDown * q11EdgeS002G002082E0AtanH0) + ((q11EdgeS002G002082E0AtanDown * q11EdgeS002G002082E0AtanP6) / (13 : Rat))) = N3.frac (227383624797568489274412990191159575512975948374413156182469602085569108508459838883673136705346895209724599888566986420816879210917510376297638303617167025) (((9009 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((66313259451 : Int) * 549755813888 - (33156629725 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := rfl
  have hBridge43 : (q11EdgeS002G002082E0AtanUp - q11EdgeS002G002082E0AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((9009 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((9009 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt47 : ((227383624797568489274412990191159575512975948374413156182469602085569108508459838883673136705346895209724599888566986420816879210917510376297638303617167025 : Int) * 1099511627776 + (1 : Int) * ((9009 * 2 ^ 507 : Nat) : Int)) * (((9009 * 2 ^ 507 : Nat) : Int) : Int) = (227383624801001574319554197956359381353211133341269738295173303879769565667793942154550488813704297270576528497963822458716385102722331032168574358588403377 : Int) * ((9009 * 2 ^ 507 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS002G002082E0AtanDown * q11EdgeS002G002082E0AtanH0) + ((q11EdgeS002G002082E0AtanDown * q11EdgeS002G002082E0AtanP6) / (13 : Rat))) + (q11EdgeS002G002082E0AtanUp - q11EdgeS002G002082E0AtanDown)) = N3.frac (227383624801001574319554197956359381353211133341269738295173303879769565667793942154550488813704297270576528497963822458716385102722331032168574358588403377) (((9009 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS002G002082E0AtanSeries.lo = N3.frac (227383624797568408145032099350522817298616491382669600964345650703086670703915365526859916530539680065248578068296746479535630922676545316898033506253885775) (((9009 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_da48b455c70df6a8
  have hBridge52 : q11EdgeS002G002082E0AtanSeries.hi = N3.frac (227383624801001574319554197956359381353211133341269738295173303879769565667793942154550488813704297270576528497963822458716385102722331032168574358588403377) (((9009 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_90a1c8da76c657a0
  have hInt53 : (((9009 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt54 : (((9009 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt55 : (227383624797568408145032099350522817298616491382669600964345650703086670703915365526859916530539680065248578068296746479535630922676545316898033506253885775 : Int) * ((9009 * 2 ^ 507 : Nat) : Int) = (227383624797568408145032099350522817298616491382669600964345650703086670703915365526859916530539680065248578068296746479535630922676545316898033506253885775 : Int) * ((9009 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS002G002082E0AtanDown * q11EdgeS002G002082E0AtanH0) - ((q11EdgeS002G002082E0AtanDown * q11EdgeS002G002082E0AtanP6) / (13 : Rat))) = q11EdgeS002G002082E0AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((9009 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt58 : (((9009 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt59 : (227383624801001574319554197956359381353211133341269738295173303879769565667793942154550488813704297270576528497963822458716385102722331032168574358588403377 : Int) * ((9009 * 2 ^ 507 : Nat) : Int) = (227383624801001574319554197956359381353211133341269738295173303879769565667793942154550488813704297270576528497963822458716385102722331032168574358588403377 : Int) * ((9009 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS002G002082E0AtanDown * q11EdgeS002G002082E0AtanH0) + ((q11EdgeS002G002082E0AtanDown * q11EdgeS002G002082E0AtanP6) / (13 : Rat))) + (q11EdgeS002G002082E0AtanUp - q11EdgeS002G002082E0AtanDown)) = q11EdgeS002G002082E0AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_dfab48f0448a86b6 : q11EdgeS002G002082E0AtanShifted.lo = N3.frac (227383624797568408145032099350522817298616491382669600964345650703086670703915365526859916530539680065248578068296746479535630922676545316898033506253885775) (((9009 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS002G002082E0AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_ed7f029ad89f0448 : q11EdgeS002G002082E0AtanShifted.hi = N3.frac (227383624801001574319554197956359381353211133341269738295173303879769565667793942154550488813704297270576528497963822458716385102722331032168574358588403377) (((9009 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS002G002082E0AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G002082E0AtanShifted_exact : atanS q11EdgeS002G002082E0AtanReduced = q11EdgeS002G002082E0AtanShifted := by
  refine q11AtanS082_exact q11EdgeS002G002082E0AtanReduced q11EdgeS002G002082E0AtanRatio q11EdgeS002G002082E0AtanIndex q11EdgeS002G002082E0AtanSeries q11EdgeS002G002082E0AtanShifted
    q11EdgeS002G002082E0AtanIndex_exact q11EdgeS002G002082E0AtanRatio_exact q11EdgeS002G002082E0AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G002082E0AtanSeries.lo = N3.frac (227383624797568408145032099350522817298616491382669600964345650703086670703915365526859916530539680065248578068296746479535630922676545316898033506253885775) (((9009 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_da48b455c70df6a8
  have hBridge5 : q11EdgeS002G002082E0AtanSeries.hi = N3.frac (227383624801001574319554197956359381353211133341269738295173303879769565667793942154550488813704297270576528497963822458716385102722331032168574358588403377) (((9009 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_90a1c8da76c657a0
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((9009 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt8 : (((9009 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt9 : ((0 : Int) * ((9009 * 2 ^ 507 : Nat) : Int) + (227383624797568408145032099350522817298616491382669600964345650703086670703915365526859916530539680065248578068296746479535630922676545316898033506253885775 : Int) * 1) * (((9009 * 2 ^ 507 : Nat) : Int) : Int) = (227383624797568408145032099350522817298616491382669600964345650703086670703915365526859916530539680065248578068296746479535630922676545316898033506253885775 : Int) * 1 * ((9009 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS002G002082E0AtanSeries.lo) = N3.frac (227383624797568408145032099350522817298616491382669600964345650703086670703915365526859916530539680065248578068296746479535630922676545316898033506253885775) (((9009 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((9009 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt13 : (((9009 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt14 : ((0 : Int) * ((9009 * 2 ^ 507 : Nat) : Int) + (227383624801001574319554197956359381353211133341269738295173303879769565667793942154550488813704297270576528497963822458716385102722331032168574358588403377 : Int) * 1) * (((9009 * 2 ^ 507 : Nat) : Int) : Int) = (227383624801001574319554197956359381353211133341269738295173303879769565667793942154550488813704297270576528497963822458716385102722331032168574358588403377 : Int) * 1 * ((9009 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS002G002082E0AtanSeries.hi) = N3.frac (227383624801001574319554197956359381353211133341269738295173303879769565667793942154550488813704297270576528497963822458716385102722331032168574358588403377) (((9009 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS002G002082E0AtanShifted.lo = N3.frac (227383624797568408145032099350522817298616491382669600964345650703086670703915365526859916530539680065248578068296746479535630922676545316898033506253885775) (((9009 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_dfab48f0448a86b6
  have hBridge17 : q11EdgeS002G002082E0AtanShifted.hi = N3.frac (227383624801001574319554197956359381353211133341269738295173303879769565667793942154550488813704297270576528497963822458716385102722331032168574358588403377) (((9009 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_ed7f029ad89f0448
  have hInt18 : (((9009 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt19 : (((9009 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt20 : (227383624797568408145032099350522817298616491382669600964345650703086670703915365526859916530539680065248578068296746479535630922676545316898033506253885775 : Int) * ((9009 * 2 ^ 507 : Nat) : Int) = (227383624797568408145032099350522817298616491382669600964345650703086670703915365526859916530539680065248578068296746479535630922676545316898033506253885775 : Int) * ((9009 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS002G002082E0AtanSeries.lo) = q11EdgeS002G002082E0AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((9009 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt23 : (((9009 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt24 : (227383624801001574319554197956359381353211133341269738295173303879769565667793942154550488813704297270576528497963822458716385102722331032168574358588403377 : Int) * ((9009 * 2 ^ 507 : Nat) : Int) = (227383624801001574319554197956359381353211133341269738295173303879769565667793942154550488813704297270576528497963822458716385102722331032168574358588403377 : Int) * ((9009 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS002G002082E0AtanSeries.hi) = q11EdgeS002G002082E0AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS002G002082E0AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_1bed61710369a42b : q11EdgeS002G002082E0AtanPositive.lo = N3.frac (543778215187538684821465088918417227136680952742128702213678261923639338093136756984067214374300657721520685096501023264913777738091381587224005820077612144826139397757471) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS002G002082E0AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_6231c69d9a7f6f2a : q11EdgeS002G002082E0AtanPositive.hi = N3.frac (543778215187866097063724656487884754812599712143925122827798009011125238610074943502374379203661889865580029750316872677098974670685786424860252057015756997068719763056097) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS002G002082E0AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G002082E0AtanPositive_exact : atanP q11EdgeS002G002082E0AtanMagnitude = q11EdgeS002G002082E0AtanPositive := by
  refine q11AtanP082_exact q11EdgeS002G002082E0AtanMagnitude q11EdgeS002G002082E0AtanReduced q11EdgeS002G002082E0AtanShifted q11EdgeS002G002082E0AtanPositive
    q11EdgeS002G002082E0AtanReduced_exact q11EdgeS002G002082E0AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G002082E0AtanMagnitude = N3.frac (481159399802729526169) (29019473110000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (29019473110000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 29019473109999999999 rfl
  have hInt7 : (1 : Int) * 29019473110000000000 < (481159399802729526169 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 452139926692729526168 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS002G002082E0AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS002G002082E0AtanShifted.lo = N3.frac (227383624797568408145032099350522817298616491382669600964345650703086670703915365526859916530539680065248578068296746479535630922676545316898033506253885775) (((9009 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_dfab48f0448a86b6
  have hBridge24 : q11EdgeS002G002082E0AtanShifted.hi = N3.frac (227383624801001574319554197956359381353211133341269738295173303879769565667793942154550488813704297270576528497963822458716385102722331032168574358588403377) (((9009 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_ed7f029ad89f0448
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((9009 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt32 : (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt33 : ((157079632679489661923 : Int) * ((9009 * 2 ^ 507 : Nat) : Int) - (227383624801001574319554197956359381353211133341269738295173303879769565667793942154550488813704297270576528497963822458716385102722331032168574358588403377 : Int) * 100000000000000000000) * (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) = (543778215187538684821465088918417227136680952742128702213678261923639338093136756984067214374300657721520685096501023264913777738091381587224005820077612144826139397757471 : Int) * 100000000000000000000 * ((9009 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS002G002082E0AtanShifted.hi) = N3.frac (543778215187538684821465088918417227136680952742128702213678261923639338093136756984067214374300657721520685096501023264913777738091381587224005820077612144826139397757471) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((9009 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt42 : (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt43 : ((314159265358979323847 : Int) * ((9009 * 2 ^ 507 : Nat) : Int) - (227383624797568408145032099350522817298616491382669600964345650703086670703915365526859916530539680065248578068296746479535630922676545316898033506253885775 : Int) * 200000000000000000000) * (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) = (543778215187866097063724656487884754812599712143925122827798009011125238610074943502374379203661889865580029750316872677098974670685786424860252057015756997068719763056097 : Int) * 200000000000000000000 * ((9009 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS002G002082E0AtanShifted.lo) = N3.frac (543778215187866097063724656487884754812599712143925122827798009011125238610074943502374379203661889865580029750316872677098974670685786424860252057015756997068719763056097) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS002G002082E0AtanPositive.lo = N3.frac (543778215187538684821465088918417227136680952742128702213678261923639338093136756984067214374300657721520685096501023264913777738091381587224005820077612144826139397757471) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_1bed61710369a42b
  have hBridge46 : q11EdgeS002G002082E0AtanPositive.hi = N3.frac (543778215187866097063724656487884754812599712143925122827798009011125238610074943502374379203661889865580029750316872677098974670685786424860252057015756997068719763056097) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_6231c69d9a7f6f2a
  have hInt47 : (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt48 : (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt49 : (543778215187538684821465088918417227136680952742128702213678261923639338093136756984067214374300657721520685096501023264913777738091381587224005820077612144826139397757471 : Int) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) = (543778215187538684821465088918417227136680952742128702213678261923639338093136756984067214374300657721520685096501023264913777738091381587224005820077612144826139397757471 : Int) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS002G002082E0AtanShifted.hi) = q11EdgeS002G002082E0AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt52 : (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt53 : (543778215187866097063724656487884754812599712143925122827798009011125238610074943502374379203661889865580029750316872677098974670685786424860252057015756997068719763056097 : Int) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) = (543778215187866097063724656487884754812599712143925122827798009011125238610074943502374379203661889865580029750316872677098974670685786424860252057015756997068719763056097 : Int) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS002G002082E0AtanShifted.lo) = q11EdgeS002G002082E0AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS002G002082E0AtanValue_exact : atanI q11EdgeS002G002082E0AtanArgument = q11EdgeS002G002082E0AtanValue := by
  refine q11AtanI082_exact q11EdgeS002G002082E0AtanArgument q11EdgeS002G002082E0AtanMagnitude q11EdgeS002G002082E0AtanPositive q11EdgeS002G002082E0AtanValue
    q11EdgeS002G002082E0AtanMagnitude_exact q11EdgeS002G002082E0AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G002082E0AtanArgument = N3.frac (481159399802729526169) (29019473110000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (29019473110000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 29019473109999999999 rfl
  have hInt7 : (0 : Int) * 29019473110000000000 ≤ (481159399802729526169 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 481159399802729526169 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS002G002082E0AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS002G002082E0AtanPositive.lo = N3.frac (543778215187538684821465088918417227136680952742128702213678261923639338093136756984067214374300657721520685096501023264913777738091381587224005820077612144826139397757471) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_1bed61710369a42b
  have hBridge10 : q11EdgeS002G002082E0AtanPositive.hi = N3.frac (543778215187866097063724656487884754812599712143925122827798009011125238610074943502374379203661889865580029750316872677098974670685786424860252057015756997068719763056097) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_6231c69d9a7f6f2a
  have hInt11 : 0 < ((859165191650390625 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt12 : (1660875796174 : Int) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) ≤ (543778215187538684821465088918417227136680952742128702213678261923639338093136756984067214374300657721520685096501023264913777738091381587224005820077612144826139397757471 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 307176404035514734881511664217442066485555319206564749336985480958303056975884885299459664603672907046881387638096965040581923837594511165956300549090385742201263275114496 rfl
  have hInt13 : (543778215187538684821465088918417227136680952742128702213678261923639338093136756984067214374300657721520685096501023264913777738091381587224005820077612144826139397757471 : Int) * 1099511627776 < ((1660875796174 : Int)+1) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 52808654393883972478703496655602864695105425334474931918568375672288610160464151137837457732314282305808286889554263959931238567457753311795612354384814257798736724885503 rfl
  have hBridge14 : (rdn q11EdgeS002G002082E0AtanPositive.lo) = N3.frac (1660875796174) 1099511627776 := root129_rdn_cert (1660875796174 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((859165191650390625 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt16 : ((1660875796176 : Int)-1) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) < (543778215187866097063724656487884754812599712143925122827798009011125238610074943502374379203661889865580029750316872677098974670685786424860252057015756997068719763056097 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 307184913046723222136397815868162481508581022666689757628489181155616708156944674356668175291390286355059510050284384568064975251900334842418612360529727210190240871350271 rfl
  have hInt17 : (543778215187866097063724656487884754812599712143925122827798009011125238610074943502374379203661889865580029750316872677098974670685786424860252057015756997068719763056097 : Int) * 1099511627776 ≤ (1660875796176 : Int) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 52800145382675485223817345004882449672079721874349923627064675474974958979404362080628947044596902997630164477366844432448187153151929635333300542945472789809759128649728 rfl
  have hBridge18 : (rup q11EdgeS002G002082E0AtanPositive.hi) = N3.frac (1660875796176) 1099511627776 := root129_rup_cert (1660875796176 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS002G002082E0AtanValue.lo = N3.frac (830437898087) (549755813888) := rfl
  have hBridge20 : q11EdgeS002G002082E0AtanValue.hi = N3.frac (103804737261) (68719476736) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1660875796174 : Int) * 549755813888 = (830437898087 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS002G002082E0AtanPositive.lo) = q11EdgeS002G002082E0AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1660875796176 : Int) * 68719476736 = (103804737261 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS002G002082E0AtanPositive.hi) = q11EdgeS002G002082E0AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS002G002082E0 : EV := ⟨⟨((-87484931545 : Rat) / 1099511627776), ((-87484931241 : Rat) / 1099511627776)⟩, ⟨((962831410819 : Rat) / 1099511627776), ((1925662821891 : Rat) / 2199023255552)⟩, ⟨((830437898087 : Rat) / 549755813888), ((103804737261 : Rat) / 68719476736)⟩⟩
theorem q11EdgeS002G002082E0AtU_exact : edge q11EdgeS002G002082E0U q11EdgeS002G002082Y = q11EdgeS002G002082E0 := by
  refine q11Edge082_exact q11EdgeS002G002082E0U q11EdgeS002G002082Y q11EdgeS002G002082E0LogArgument q11EdgeS002G002082E0AtanArgument q11EdgeS002G002082E0LogValue q11EdgeS002G002082E0AtanValue q11EdgeS002G002082E0
    q11EdgeS002G002082E0LogArgument_exact q11EdgeS002G002082E0AtanArgument_exact q11EdgeS002G002082E0LogValue_exact q11EdgeS002G002082E0AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G002082E0U = N3.frac (481159399802729526169) (200802930740815405000) := rfl
  have hBridge5 : q11EdgeS002G002082Y = N3.frac (5803894622000000) (40160586148163081) := rfl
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
  have hInt17 : 0 < (200802930740815405000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 200802930740815404999 rfl
  have hInt18 : (0 : Int) * 200802930740815405000 ≤ (481159399802729526169 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 481159399802729526169 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS002G002082E0U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (40160586148163081 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 40160586148163080 rfl
  have hInt22 : (0 : Int) * 40160586148163081 ≤ (5803894622000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5803894622000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS002G002082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS002G002082E0LogValue.lo = N3.frac (962831410819) (549755813888) := rfl
  have hBridge25 : q11EdgeS002G002082E0LogValue.hi = N3.frac (1925662821891) (1099511627776) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (962831410819 : Int) * (1099511627776 : Int) = (962831410819 : Int) * 2 * 549755813888 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G002082E0LogValue.lo) = N3.frac (962831410819) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (1925662821891 : Int) * (2199023255552 : Int) = (1925662821891 : Int) * 2 * 1099511627776 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G002082E0LogValue.hi) = N3.frac (1925662821891) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS002G002082E0AtanValue.lo = N3.frac (830437898087) (549755813888) := rfl
  have hBridge37 : q11EdgeS002G002082E0AtanValue.hi = N3.frac (103804737261) (68719476736) := rfl
  have hInt38 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((962831410819 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-136680216957 : Int) * 1099511627776 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G002082E0LogValue.lo) - (1 : Rat)) = N3.frac (-136680216957) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (200802930740815405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (220785157241025335513086689280000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (481159399802729526169 : Int) * (-136680216957 : Int) * (220785157241025335513086689280000 : Int) = (-65764971155936974637568729047733 : Int) * 200802930740815405000 * 1099511627776 := rfl
  have hBridge47 : (q11EdgeS002G002082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G002082E0LogValue.lo) - (1 : Rat))) = N3.frac (-65764971155936974637568729047733) (220785157241025335513086689280000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (40160586148163081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (172488404094551043369598976 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (5803894622000000 : Int) * (830437898087 : Int) * (172488404094551043369598976 : Int) = (37654484770407213969640625 : Int) * 40160586148163081 * 549755813888 := rfl
  have hBridge52 : (q11EdgeS002G002082Y * q11EdgeS002G002082E0AtanValue.lo) = N3.frac (37654484770407213969640625) (172488404094551043369598976) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (220785157241025335513086689280000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (172488404094551043369598976 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (220785157241025335513086689280000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-65764971155936974637568729047733 : Int) * 172488404094551043369598976 + (37654484770407213969640625 : Int) * 220785157241025335513086689280000) * (220785157241025335513086689280000 : Int) = (-17567230649815740756428729047733 : Int) * 220785157241025335513086689280000 * 172488404094551043369598976 := rfl
  have hBridge57 : ((q11EdgeS002G002082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G002082E0LogValue.lo) - (1 : Rat))) + (q11EdgeS002G002082Y * q11EdgeS002G002082E0AtanValue.lo)) = N3.frac (-17567230649815740756428729047733) (220785157241025335513086689280000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((1925662821891 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-273360433661 : Int) * 2199023255552 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G002082E0LogValue.hi) - (1 : Rat)) = N3.frac (-273360433661) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (200802930740815405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (441570314482050671026173378560000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (481159399802729526169 : Int) * (-273360433661 : Int) * (441570314482050671026173378560000 : Int) = (-131529942190140621125046887974709 : Int) * 200802930740815405000 * 2199023255552 := rfl
  have hBridge67 : (q11EdgeS002G002082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G002082E0LogValue.hi) - (1 : Rat))) = N3.frac (-131529942190140621125046887974709) (441570314482050671026173378560000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (40160586148163081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (21561050511818880421199872 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (5803894622000000 : Int) * (103804737261 : Int) * (21561050511818880421199872 : Int) = (4706810596306569612046875 : Int) * 40160586148163081 * 68719476736 := rfl
  have hBridge72 : (q11EdgeS002G002082Y * q11EdgeS002G002082E0AtanValue.hi) = N3.frac (4706810596306569612046875) (21561050511818880421199872) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (441570314482050671026173378560000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (21561050511818880421199872 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (441570314482050671026173378560000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-131529942190140621125046887974709 : Int) * 21561050511818880421199872 + (4706810596306569612046875 : Int) * 441570314482050671026173378560000) * (441570314482050671026173378560000 : Int) = (-35134461177782075470326887974709 : Int) * 441570314482050671026173378560000 * 21561050511818880421199872 := rfl
  have hBridge77 : ((q11EdgeS002G002082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G002082E0LogValue.hi) - (1 : Rat))) + (q11EdgeS002G002082Y * q11EdgeS002G002082E0AtanValue.hi)) = N3.frac (-35134461177782075470326887974709) (441570314482050671026173378560000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (220785157241025335513086689280000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-87484931545 : Int) * 220785157241025335513086689280000 ≤ (-17567230649815740756428729047733 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 87819189404869051507720104968192 rfl
  have hInt80 : (-17567230649815740756428729047733 : Int) * 1099511627776 < ((-87484931545 : Int)+1) * 220785157241025335513086689280000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 132965967836156284005366584311807 rfl
  have hBridge81 : (rdn ((q11EdgeS002G002082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G002082E0LogValue.lo) - (1 : Rat))) + (q11EdgeS002G002082Y * q11EdgeS002G002082E0AtanValue.lo))) = N3.frac (-87484931545) 1099511627776 := root129_rdn_cert (-87484931545 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (441570314482050671026173378560000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-87484931241 : Int)-1) * 441570314482050671026173378560000 < (-35134461177782075470326887974709 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 354671872109942221799744461602815 rfl
  have hInt84 : (-35134461177782075470326887974709 : Int) * 1099511627776 ≤ (-87484931241 : Int) * 441570314482050671026173378560000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 86898442372108449226428916957184 rfl
  have hBridge85 : (rup ((q11EdgeS002G002082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G002082E0LogValue.hi) - (1 : Rat))) + (q11EdgeS002G002082Y * q11EdgeS002G002082E0AtanValue.hi))) = N3.frac (-87484931241) 1099511627776 := root129_rup_cert (-87484931241 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS002G002082E0.g.lo = N3.frac (-87484931545) (1099511627776) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-87484931545 : Int) * 1099511627776 = (-87484931545 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS002G002082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G002082E0LogValue.lo) - (1 : Rat))) + (q11EdgeS002G002082Y * q11EdgeS002G002082E0AtanValue.lo))) = q11EdgeS002G002082E0.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS002G002082E0.g.hi = N3.frac (-87484931241) (1099511627776) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-87484931241 : Int) * 1099511627776 = (-87484931241 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS002G002082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G002082E0LogValue.hi) - (1 : Rat))) + (q11EdgeS002G002082Y * q11EdgeS002G002082E0AtanValue.hi))) = q11EdgeS002G002082E0.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS002G002082E0.l.lo = N3.frac (962831410819) (1099511627776) := rfl
  have hInt97 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (962831410819 : Int) * 1099511627776 = (962831410819 : Int) * 1099511627776 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G002082E0LogValue.lo) = q11EdgeS002G002082E0.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS002G002082E0.l.hi = N3.frac (1925662821891) (2199023255552) := rfl
  have hInt102 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1925662821891 : Int) * 2199023255552 = (1925662821891 : Int) * 2199023255552 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G002082E0LogValue.hi) = q11EdgeS002G002082E0.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS002G002082E0.a.lo = N3.frac (830437898087) (549755813888) := rfl
  have hInt107 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (830437898087 : Int) * 549755813888 = (830437898087 : Int) * 549755813888 := rfl
  have hBridge110 : q11EdgeS002G002082E0AtanValue.lo = q11EdgeS002G002082E0.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS002G002082E0.a.hi = N3.frac (103804737261) (68719476736) := rfl
  have hInt112 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (103804737261 : Int) * 68719476736 = (103804737261 : Int) * 68719476736 := rfl
  have hBridge115 : q11EdgeS002G002082E0AtanValue.hi = q11EdgeS002G002082E0.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS002G002082E0_exact : edge (q11EdgeS002G002082X) q11EdgeS002G002082Y = q11EdgeS002G002082E0 := by
  rw [q11EdgeS002G002082E0U_exact]
  exact q11EdgeS002G002082E0AtU_exact

end Li2Lean.P0.Q11Data
end
