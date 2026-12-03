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
def q11EdgeS002G002082F00U : Rat := ((581560865173137228669 : Rat) / 200802930740815405000)
def q11EdgeS002G002082F00LogArgument : Rat := ((339055169720509911038969377321181595511561 : Rat) / 40321816994100708375080764285314025000000)
def q11EdgeS002G002082F00AtanArgument : Rat := ((581560865173137228669 : Rat) / 29019473110000000000)
theorem q11EdgeS002G002082F00U_exact : q11EdgeS002G002082X + frequencyEdge 0 = q11EdgeS002G002082F00U := by
  have hBridge1 : q11EdgeS002G002082X = N3.frac (481159399802729526169) (200802930740815405000) := rfl
  have hBridge2 : frequencyEdge 0 = N3.frac (1) (2) := by simp only [frequencyEdge, frequencyEdge2Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, Nat.cast_one, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (200802930740815405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (200802930740815405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((481159399802729526169 : Int) * 2 + (1 : Int) * 200802930740815405000) * (200802930740815405000 : Int) = (581560865173137228669 : Int) * 200802930740815405000 * 2 := rfl
  have hBridge7 : (q11EdgeS002G002082X + frequencyEdge 0) = N3.frac (581560865173137228669) (200802930740815405000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge2).trans (N3.add hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS002G002082F00U = N3.frac (581560865173137228669) (200802930740815405000) := rfl
  have hInt9 : (200802930740815405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (200802930740815405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (581560865173137228669 : Int) * 200802930740815405000 = (581560865173137228669 : Int) * 200802930740815405000 := rfl
  have hBridge12 : (q11EdgeS002G002082X + frequencyEdge 0) = q11EdgeS002G002082F00U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS002G002082F00LogArgument_exact : q11EdgeS002G002082F00U ^ 2 + q11EdgeS002G002082Y ^ 2 = q11EdgeS002G002082F00LogArgument := by
  have hBridge1 : q11EdgeS002G002082F00U = N3.frac (581560865173137228669) (200802930740815405000) := rfl
  have hInt2 : (200802930740815405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (200802930740815405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (40321816994100708375080764285314025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (581560865173137228669 : Int) * (581560865173137228669 : Int) * (40321816994100708375080764285314025000000 : Int) = (338213039900927897966869377321181595511561 : Int) * 200802930740815405000 * 200802930740815405000 := rfl
  have hBridge6 : (q11EdgeS002G002082F00U * q11EdgeS002G002082F00U) = N3.frac (338213039900927897966869377321181595511561) (40321816994100708375080764285314025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G002082F00U ^ 2) = (q11EdgeS002G002082F00U * q11EdgeS002G002082F00U) := pow_two q11EdgeS002G002082F00U
  have hBridge8 : (q11EdgeS002G002082F00U ^ 2) = N3.frac (338213039900927897966869377321181595511561) (40321816994100708375080764285314025000000) := hBridge7.trans hBridge6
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
  have hInt20 : ((338213039900927897966869377321181595511561 : Int) * 1612872679764028335003230571412561 + (33685192783280522884000000000000 : Int) * 40321816994100708375080764285314025000000) * (40321816994100708375080764285314025000000 : Int) = (339055169720509911038969377321181595511561 : Int) * 40321816994100708375080764285314025000000 * 1612872679764028335003230571412561 := rfl
  have hBridge21 : ((q11EdgeS002G002082F00U ^ 2) + (q11EdgeS002G002082Y ^ 2)) = N3.frac (339055169720509911038969377321181595511561) (40321816994100708375080764285314025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS002G002082F00LogArgument = N3.frac (339055169720509911038969377321181595511561) (40321816994100708375080764285314025000000) := rfl
  have hInt23 : (40321816994100708375080764285314025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (40321816994100708375080764285314025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (339055169720509911038969377321181595511561 : Int) * 40321816994100708375080764285314025000000 = (339055169720509911038969377321181595511561 : Int) * 40321816994100708375080764285314025000000 := rfl
  have hBridge26 : ((q11EdgeS002G002082F00U ^ 2) + (q11EdgeS002G002082Y ^ 2)) = q11EdgeS002G002082F00LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS002G002082F00AtanArgument_exact : q11EdgeS002G002082F00U / q11EdgeS002G002082Y = q11EdgeS002G002082F00AtanArgument := by
  have hBridge1 : q11EdgeS002G002082F00U = N3.frac (581560865173137228669) (200802930740815405000) := rfl
  have hBridge2 : q11EdgeS002G002082Y = N3.frac (5803894622000000) (40160586148163081) := rfl
  have hInt3 : (200802930740815405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (40160586148163081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (29019473110000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5803894622000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (581560865173137228669 : Int) * 40160586148163081 * (29019473110000000000 : Int) = (581560865173137228669 : Int) * 200802930740815405000 * (5803894622000000 : Int) := rfl
  have hBridge8 : (q11EdgeS002G002082F00U / q11EdgeS002G002082Y) = N3.frac (581560865173137228669) (29019473110000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS002G002082F00AtanArgument = N3.frac (581560865173137228669) (29019473110000000000) := rfl
  have hInt10 : (29019473110000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (29019473110000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (581560865173137228669 : Int) * 29019473110000000000 = (581560865173137228669 : Int) * 29019473110000000000 := rfl
  have hBridge13 : (q11EdgeS002G002082F00U / q11EdgeS002G002082Y) = q11EdgeS002G002082F00AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS002G002082F00LogK : Int := 3
def q11EdgeS002G002082F00LogDown : Rat := ((577843350939 : Rat) / 549755813888)
def q11EdgeS002G002082F00LogUp : Rat := ((1155686701879 : Rat) / 1099511627776)
def q11EdgeS002G002082F00LogY : Rat := ((28087537051 : Rat) / 1127599164827)
theorem q11EdgeS002G002082F00LogK_exact : logRed q11EdgeS002G002082F00LogArgument = q11EdgeS002G002082F00LogK := by
  have hBridge1 : q11EdgeS002G002082F00LogArgument = N3.frac (339055169720509911038969377321181595511561) (40321816994100708375080764285314025000000) := rfl
  have hInt2 : (40321816994100708375080764285314025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (10479862862834484652698391128240286066041 : Int) * 339055169720509911038969377321181595511561 + (-88122310612288981940313866878560501545825 : Int) * 40321816994100708375080764285314025000000 = 1 := rfl
  have hBridge4 : q11EdgeS002G002082F00LogArgument.num = (339055169720509911038969377321181595511561 : Int) ∧ q11EdgeS002G002082F00LogArgument.den = (40321816994100708375080764285314025000000 : Nat) := N3.canonical hInt2 (10479862862834484652698391128240286066041) (-88122310612288981940313866878560501545825) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 137 ≤ 339055169720509911038969377321181595511561 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (339055169720509911038969377321181595511561 : Nat) < 2 ^ (137 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 339055169720509911038969377321181595511561 = 137 := N3.log2 hInt5 hInt6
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
  have hInt21 : (339055169720509911038969377321181595511561 : Int) * 1 * (322574535952805667000646114282512200000000 : Int) = (339055169720509911038969377321181595511561 : Int) * 40321816994100708375080764285314025000000 * (8 : Int) := rfl
  have hBridge22 : (q11EdgeS002G002082F00LogArgument / pow2z (3 : Int)) = N3.frac (339055169720509911038969377321181595511561) (322574535952805667000646114282512200000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt41 : (339055169720509911038969377321181595511561 : Int) * 3 ≤ (4 : Int) * 322574535952805667000646114282512200000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 273132634649692934885676325166504013465317 rfl
  have hBridge42 : (q11EdgeS002G002082F00LogArgument / pow2z (3 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (322574535952805667000646114282512200000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 322574535952805667000646114282512199999999 rfl
  have hInt45 : (2 : Int) * 322574535952805667000646114282512200000000 ≤ (339055169720509911038969377321181595511561 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 372016437255918399115615903398520386534683 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS002G002082F00LogArgument / pow2z (3 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (137 : Int) - 134 = 3 := rfl
  have he : (Nat.log2 q11EdgeS002G002082F00LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS002G002082F00LogArgument.den : Int) = 3 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 339055169720509911038969377321181595511561 : Int) - (Nat.log2 40321816994100708375080764285314025000000 : Int)) = 3
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS002G002082F00LogArgument (3) he hBridge42 hBridge46
theorem q11EdgeS002G002082F00LogDown_exact : rdn (q11EdgeS002G002082F00LogArgument / pow2z q11EdgeS002G002082F00LogK) = q11EdgeS002G002082F00LogDown := by
  have hBridge1 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt2 : 0 ≤ (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3 rfl
  have hInt3 : ((2 : Int) ^ 3) = 8 := rfl
  have hBridge4 : pow2z (3 : Int) = (8 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (3 : Int) = (8 : Rat) := hBridge4
  have hBridge6 : pow2z (3 : Int) = N3.frac (8) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS002G002082F00LogK = pow2z (3 : Int) := by simp only [q11EdgeS002G002082F00LogK]
  have hBridge8 : pow2z q11EdgeS002G002082F00LogK = N3.frac (8) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G002082F00LogArgument = N3.frac (339055169720509911038969377321181595511561) (40321816994100708375080764285314025000000) := rfl
  have hInt10 : (40321816994100708375080764285314025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (322574535952805667000646114282512200000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (339055169720509911038969377321181595511561 : Int) * 1 * (322574535952805667000646114282512200000000 : Int) = (339055169720509911038969377321181595511561 : Int) * 40321816994100708375080764285314025000000 * (8 : Int) := rfl
  have hBridge15 : (q11EdgeS002G002082F00LogArgument / pow2z q11EdgeS002G002082F00LogK) = N3.frac (339055169720509911038969377321181595511561) (322574535952805667000646114282512200000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (322574535952805667000646114282512200000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (1155686701878 : Int) * 322574535952805667000646114282512200000000 ≤ (339055169720509911038969377321181595511561 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 141483702553523117636719694311338936718336 rfl
  have hInt18 : (339055169720509911038969377321181595511561 : Int) * 1099511627776 < ((1155686701878 : Int)+1) * 322574535952805667000646114282512200000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 181090833399282549363926419971173263281663 rfl
  have hBridge19 : (rdn (q11EdgeS002G002082F00LogArgument / pow2z q11EdgeS002G002082F00LogK)) = N3.frac (1155686701878) 1099511627776 := root129_rdn_cert (1155686701878 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS002G002082F00LogDown = N3.frac (577843350939) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1155686701878 : Int) * 549755813888 = (577843350939 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS002G002082F00LogArgument / pow2z q11EdgeS002G002082F00LogK)) = q11EdgeS002G002082F00LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS002G002082F00LogUp_exact : rup (q11EdgeS002G002082F00LogArgument / pow2z q11EdgeS002G002082F00LogK) = q11EdgeS002G002082F00LogUp := by
  have hBridge1 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt2 : 0 ≤ (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3 rfl
  have hInt3 : ((2 : Int) ^ 3) = 8 := rfl
  have hBridge4 : pow2z (3 : Int) = (8 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (3 : Int) = (8 : Rat) := hBridge4
  have hBridge6 : pow2z (3 : Int) = N3.frac (8) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS002G002082F00LogK = pow2z (3 : Int) := by simp only [q11EdgeS002G002082F00LogK]
  have hBridge8 : pow2z q11EdgeS002G002082F00LogK = N3.frac (8) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G002082F00LogArgument = N3.frac (339055169720509911038969377321181595511561) (40321816994100708375080764285314025000000) := rfl
  have hInt10 : (40321816994100708375080764285314025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (322574535952805667000646114282512200000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (339055169720509911038969377321181595511561 : Int) * 1 * (322574535952805667000646114282512200000000 : Int) = (339055169720509911038969377321181595511561 : Int) * 40321816994100708375080764285314025000000 * (8 : Int) := rfl
  have hBridge15 : (q11EdgeS002G002082F00LogArgument / pow2z q11EdgeS002G002082F00LogK) = N3.frac (339055169720509911038969377321181595511561) (322574535952805667000646114282512200000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (322574535952805667000646114282512200000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((1155686701879 : Int)-1) * 322574535952805667000646114282512200000000 < (339055169720509911038969377321181595511561 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 141483702553523117636719694311338936718335 rfl
  have hInt18 : (339055169720509911038969377321181595511561 : Int) * 1099511627776 ≤ (1155686701879 : Int) * 322574535952805667000646114282512200000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 181090833399282549363926419971173263281664 rfl
  have hBridge19 : (rup (q11EdgeS002G002082F00LogArgument / pow2z q11EdgeS002G002082F00LogK)) = N3.frac (1155686701879) 1099511627776 := root129_rup_cert (1155686701879 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS002G002082F00LogUp = N3.frac (1155686701879) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1155686701879 : Int) * 1099511627776 = (1155686701879 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS002G002082F00LogArgument / pow2z q11EdgeS002G002082F00LogK)) = q11EdgeS002G002082F00LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS002G002082F00LogY_exact : logCoordinate q11EdgeS002G002082F00LogDown = q11EdgeS002G002082F00LogY := by
  have hBridge1 : q11EdgeS002G002082F00LogDown = N3.frac (577843350939) (549755813888) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((577843350939 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (28087537051 : Int) * 549755813888 * 1 := rfl
  have hBridge7 : (q11EdgeS002G002082F00LogDown - (1 : Rat)) = N3.frac (28087537051) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((577843350939 : Int) * 1 + (1 : Int) * 549755813888) * (549755813888 : Int) = (1127599164827 : Int) * 549755813888 * 1 := rfl
  have hBridge13 : (q11EdgeS002G002082F00LogDown + (1 : Rat)) = N3.frac (1127599164827) (549755813888) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1127599164827 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1127599164827 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (28087537051 : Int) * 549755813888 * (1127599164827 : Int) = (28087537051 : Int) * 549755813888 * (1127599164827 : Int) := rfl
  have hBridge19 : ((q11EdgeS002G002082F00LogDown - (1 : Rat)) / (q11EdgeS002G002082F00LogDown + (1 : Rat))) = N3.frac (28087537051) (1127599164827) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS002G002082F00LogDown = ((q11EdgeS002G002082F00LogDown - (1 : Rat)) / (q11EdgeS002G002082F00LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS002G002082F00LogDown = N3.frac (28087537051) (1127599164827) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS002G002082F00LogY = N3.frac (28087537051) (1127599164827) := rfl
  have hInt23 : (1127599164827 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1127599164827 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (28087537051 : Int) * 1127599164827 = (28087537051 : Int) * 1127599164827 := rfl
  have hBridge26 : logCoordinate q11EdgeS002G002082F00LogDown = q11EdgeS002G002082F00LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS002G002082F00LogH0 : Rat := ((1645290158931908685109753467029324700761070187466118974740452127775281733911140707864695416532549700437470801309321060503956 : Rat) / 1644949820537564814569960425696008871747094352097153954317767722273180339554352144338319047052437672082698815441451427971255)
def q11EdgeS002G002082F00LogH1 : Rat := ((431403464967986103256200217003750607015037920566474624310216374380833166631271350270304225563496101 : Rat) / 1293728552780260104031118158465696836790863307159449062970429659403421545500476405122760949485582095)
def q11EdgeS002G002082F00LogH2 : Rat := ((203589883074738879318644858271320315719015790145163251679207429963010751136 : Rat) / 1017498252762467243031393577195814643454973956537042625070067001978559734055)
def q11EdgeS002G002082F00LogH3 : Rat := ((160126723152512467897345109489642775796278064813055 : Rat) / 1120346125939393942674871954329818588676235623853413)
def q11EdgeS002G002082F00LogH4 : Rat := ((13993378829342348733328628 : Rat) / 125876507775336243480052971)
def q11EdgeS002G002082F00LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS002G002082F00LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS002G002082F00LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS002G002082F00LogP1 : Rat := ((788909737591297776601 : Rat) / 1271479876518547913939929)
def q11EdgeS002G002082F00LogP2 : Rat := ((622378574066370316203592388487286103113201 : Rat) / 1616661076391621850901691131789060012519820525041)
def q11EdgeS002G002082F00LogP3 : Rat := ((491000517549146293750328477034196210012209584665538375512009801 : Rat) / 2055552025782762107134128438779423522131260518256651767818317175714262089)
def q11EdgeS002G002082F00LogP4 : Rat := ((387355089456888401513846867720907122330863739852769495264541398115225157304220466401 : Rat) / 2613593035919717381881046784779185528870430923554442551455413453340245546465608899237900908051681)
def q11EdgeS002G002082F00LogP5 : Rat := ((305588201978087504827578902730897242677229077627149647285606377454774901564108804658916283273430524483001 : Rat) / 3323130950580939019333253385244462367165847175953846372359126711662990584958287160279432418287752872894341041295861470649)
def q11EdgeS002G002082F00LogP6 : Rat := ((241081508233529517581651954226947984545192754140434294592210110436449622806216338448646193199124602627430535145380786320059601 : Rat) / 4225294130699617094438365834251325866212284315157078813525870649770115932512468561859936933101746224748284427476476908554889021270327481782643921)
theorem q11EdgeS002G002082F00LogH6_exact : hsum (q11EdgeS002G002082F00LogY ^ 2) 6 0 = q11EdgeS002G002082F00LogH6 := by
  have hBridge1 : q11EdgeS002G002082F00LogY = N3.frac (28087537051) (1127599164827) := rfl
  have hInt2 : (1127599164827 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1127599164827 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1271479876518547913939929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (28087537051 : Int) * (28087537051 : Int) * (1271479876518547913939929 : Int) = (788909737591297776601 : Int) * 1127599164827 * 1127599164827 := rfl
  have hBridge6 : (q11EdgeS002G002082F00LogY * q11EdgeS002G002082F00LogY) = N3.frac (788909737591297776601) (1271479876518547913939929) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G002082F00LogY ^ 2) = (q11EdgeS002G002082F00LogY * q11EdgeS002G002082F00LogY) := pow_two q11EdgeS002G002082F00LogY
  have hBridge8 : (q11EdgeS002G002082F00LogY ^ 2) = N3.frac (788909737591297776601) (1271479876518547913939929) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G002082F00LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS002G002082F00LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS002G002082F00LogH5_exact : hsum (q11EdgeS002G002082F00LogY ^ 2) 5 1 = q11EdgeS002G002082F00LogH5 := by
  have hBridge1 : q11EdgeS002G002082F00LogY = N3.frac (28087537051) (1127599164827) := rfl
  have hInt2 : (1127599164827 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1127599164827 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1271479876518547913939929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (28087537051 : Int) * (28087537051 : Int) * (1271479876518547913939929 : Int) = (788909737591297776601 : Int) * 1127599164827 * 1127599164827 := rfl
  have hBridge6 : (q11EdgeS002G002082F00LogY * q11EdgeS002G002082F00LogY) = N3.frac (788909737591297776601) (1271479876518547913939929) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G002082F00LogY ^ 2) = (q11EdgeS002G002082F00LogY * q11EdgeS002G002082F00LogY) := pow_two q11EdgeS002G002082F00LogY
  have hBridge8 : (q11EdgeS002G002082F00LogY ^ 2) = N3.frac (788909737591297776601) (1271479876518547913939929) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G002082F00LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G002082F00LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (1271479876518547913939929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (788909737591297776601 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 1271479876518547913939929 * 1 := rfl
  have hBridge23 : ((q11EdgeS002G002082F00LogY ^ 2) * q11EdgeS002G002082F00LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS002G002082F00LogY ^ 2) * q11EdgeS002G002082F00LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS002G002082F00LogY ^ 2) * q11EdgeS002G002082F00LogH6)) = q11EdgeS002G002082F00LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G002082F00LogY ^ 2) 5 0 q11EdgeS002G002082F00LogH6 q11EdgeS002G002082F00LogH5 q11EdgeS002G002082F00LogH6_exact hBridge32
theorem q11EdgeS002G002082F00LogH4_exact : hsum (q11EdgeS002G002082F00LogY ^ 2) 4 2 = q11EdgeS002G002082F00LogH4 := by
  have hBridge1 : q11EdgeS002G002082F00LogY = N3.frac (28087537051) (1127599164827) := rfl
  have hInt2 : (1127599164827 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1127599164827 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1271479876518547913939929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (28087537051 : Int) * (28087537051 : Int) * (1271479876518547913939929 : Int) = (788909737591297776601 : Int) * 1127599164827 * 1127599164827 := rfl
  have hBridge6 : (q11EdgeS002G002082F00LogY * q11EdgeS002G002082F00LogY) = N3.frac (788909737591297776601) (1271479876518547913939929) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G002082F00LogY ^ 2) = (q11EdgeS002G002082F00LogY * q11EdgeS002G002082F00LogY) := pow_two q11EdgeS002G002082F00LogY
  have hBridge8 : (q11EdgeS002G002082F00LogY ^ 2) = N3.frac (788909737591297776601) (1271479876518547913939929) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G002082F00LogH4 = N3.frac (13993378829342348733328628) (125876507775336243480052971) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G002082F00LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (1271479876518547913939929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (13986278641704027053339219 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (788909737591297776601 : Int) * (1 : Int) * (13986278641704027053339219 : Int) = (788909737591297776601 : Int) * 1271479876518547913939929 * 11 := rfl
  have hBridge23 : ((q11EdgeS002G002082F00LogY ^ 2) * q11EdgeS002G002082F00LogH5) = N3.frac (788909737591297776601) (13986278641704027053339219) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (13986278641704027053339219 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (125876507775336243480052971 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 13986278641704027053339219 + (788909737591297776601 : Int) * 9) * (125876507775336243480052971 : Int) = (13993378829342348733328628 : Int) * 9 * 13986278641704027053339219 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS002G002082F00LogY ^ 2) * q11EdgeS002G002082F00LogH5)) = N3.frac (13993378829342348733328628) (125876507775336243480052971) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (125876507775336243480052971 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (125876507775336243480052971 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (13993378829342348733328628 : Int) * 125876507775336243480052971 = (13993378829342348733328628 : Int) * 125876507775336243480052971 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS002G002082F00LogY ^ 2) * q11EdgeS002G002082F00LogH5)) = q11EdgeS002G002082F00LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G002082F00LogY ^ 2) 4 1 q11EdgeS002G002082F00LogH5 q11EdgeS002G002082F00LogH4 q11EdgeS002G002082F00LogH5_exact hBridge32
theorem q11EdgeS002G002082F00LogH3_exact : hsum (q11EdgeS002G002082F00LogY ^ 2) 3 3 = q11EdgeS002G002082F00LogH3 := by
  have hBridge1 : q11EdgeS002G002082F00LogY = N3.frac (28087537051) (1127599164827) := rfl
  have hInt2 : (1127599164827 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1127599164827 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1271479876518547913939929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (28087537051 : Int) * (28087537051 : Int) * (1271479876518547913939929 : Int) = (788909737591297776601 : Int) * 1127599164827 * 1127599164827 := rfl
  have hBridge6 : (q11EdgeS002G002082F00LogY * q11EdgeS002G002082F00LogY) = N3.frac (788909737591297776601) (1271479876518547913939929) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G002082F00LogY ^ 2) = (q11EdgeS002G002082F00LogY * q11EdgeS002G002082F00LogY) := pow_two q11EdgeS002G002082F00LogY
  have hBridge8 : (q11EdgeS002G002082F00LogY ^ 2) = N3.frac (788909737591297776601) (1271479876518547913939929) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G002082F00LogH3 = N3.frac (160126723152512467897345109489642775796278064813055) (1120346125939393942674871954329818588676235623853413) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G002082F00LogH4 = N3.frac (13993378829342348733328628) (125876507775336243480052971) := rfl
  have hInt19 : (1271479876518547913939929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (125876507775336243480052971 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (160049446562770563239267422047116941239462231979059 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (788909737591297776601 : Int) * (13993378829342348733328628 : Int) * (160049446562770563239267422047116941239462231979059 : Int) = (11039512820272094011098206075119222402261833428 : Int) * 1271479876518547913939929 * 125876507775336243480052971 := rfl
  have hBridge23 : ((q11EdgeS002G002082F00LogY ^ 2) * q11EdgeS002G002082F00LogH4) = N3.frac (11039512820272094011098206075119222402261833428) (160049446562770563239267422047116941239462231979059) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (160049446562770563239267422047116941239462231979059 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1120346125939393942674871954329818588676235623853413 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 160049446562770563239267422047116941239462231979059 + (11039512820272094011098206075119222402261833428 : Int) * 7) * (1120346125939393942674871954329818588676235623853413 : Int) = (160126723152512467897345109489642775796278064813055 : Int) * 7 * 160049446562770563239267422047116941239462231979059 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS002G002082F00LogY ^ 2) * q11EdgeS002G002082F00LogH4)) = N3.frac (160126723152512467897345109489642775796278064813055) (1120346125939393942674871954329818588676235623853413) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1120346125939393942674871954329818588676235623853413 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1120346125939393942674871954329818588676235623853413 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (160126723152512467897345109489642775796278064813055 : Int) * 1120346125939393942674871954329818588676235623853413 = (160126723152512467897345109489642775796278064813055 : Int) * 1120346125939393942674871954329818588676235623853413 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS002G002082F00LogY ^ 2) * q11EdgeS002G002082F00LogH4)) = q11EdgeS002G002082F00LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G002082F00LogY ^ 2) 3 2 q11EdgeS002G002082F00LogH4 q11EdgeS002G002082F00LogH3 q11EdgeS002G002082F00LogH4_exact hBridge32
theorem q11EdgeS002G002082F00LogH2_exact : hsum (q11EdgeS002G002082F00LogY ^ 2) 2 4 = q11EdgeS002G002082F00LogH2 := by
  have hBridge1 : q11EdgeS002G002082F00LogY = N3.frac (28087537051) (1127599164827) := rfl
  have hInt2 : (1127599164827 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1127599164827 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1271479876518547913939929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (28087537051 : Int) * (28087537051 : Int) * (1271479876518547913939929 : Int) = (788909737591297776601 : Int) * 1127599164827 * 1127599164827 := rfl
  have hBridge6 : (q11EdgeS002G002082F00LogY * q11EdgeS002G002082F00LogY) = N3.frac (788909737591297776601) (1271479876518547913939929) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G002082F00LogY ^ 2) = (q11EdgeS002G002082F00LogY * q11EdgeS002G002082F00LogY) := pow_two q11EdgeS002G002082F00LogY
  have hBridge8 : (q11EdgeS002G002082F00LogY ^ 2) = N3.frac (788909737591297776601) (1271479876518547913939929) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G002082F00LogH2 = N3.frac (203589883074738879318644858271320315719015790145163251679207429963010751136) (1017498252762467243031393577195814643454973956537042625070067001978559734055) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G002082F00LogH3 = N3.frac (160126723152512467897345109489642775796278064813055) (1120346125939393942674871954329818588676235623853413) := rfl
  have hInt19 : (1271479876518547913939929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1120346125939393942674871954329818588676235623853413 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (203499650552493448606278715439162928690994791307408525014013400395711946811 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (788909737591297776601 : Int) * (160126723152512467897345109489642775796278064813055 : Int) * (203499650552493448606278715439162928690994791307408525014013400395711946811 : Int) = (18046504449086142473228566431477405604199767550945333038805913459760865 : Int) * 1271479876518547913939929 * 1120346125939393942674871954329818588676235623853413 := rfl
  have hBridge23 : ((q11EdgeS002G002082F00LogY ^ 2) * q11EdgeS002G002082F00LogH3) = N3.frac (18046504449086142473228566431477405604199767550945333038805913459760865) (203499650552493448606278715439162928690994791307408525014013400395711946811) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (203499650552493448606278715439162928690994791307408525014013400395711946811 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1017498252762467243031393577195814643454973956537042625070067001978559734055 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 203499650552493448606278715439162928690994791307408525014013400395711946811 + (18046504449086142473228566431477405604199767550945333038805913459760865 : Int) * 5) * (1017498252762467243031393577195814643454973956537042625070067001978559734055 : Int) = (203589883074738879318644858271320315719015790145163251679207429963010751136 : Int) * 5 * 203499650552493448606278715439162928690994791307408525014013400395711946811 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS002G002082F00LogY ^ 2) * q11EdgeS002G002082F00LogH3)) = N3.frac (203589883074738879318644858271320315719015790145163251679207429963010751136) (1017498252762467243031393577195814643454973956537042625070067001978559734055) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1017498252762467243031393577195814643454973956537042625070067001978559734055 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1017498252762467243031393577195814643454973956537042625070067001978559734055 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (203589883074738879318644858271320315719015790145163251679207429963010751136 : Int) * 1017498252762467243031393577195814643454973956537042625070067001978559734055 = (203589883074738879318644858271320315719015790145163251679207429963010751136 : Int) * 1017498252762467243031393577195814643454973956537042625070067001978559734055 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS002G002082F00LogY ^ 2) * q11EdgeS002G002082F00LogH3)) = q11EdgeS002G002082F00LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G002082F00LogY ^ 2) 2 3 q11EdgeS002G002082F00LogH3 q11EdgeS002G002082F00LogH2 q11EdgeS002G002082F00LogH3_exact hBridge32
theorem q11EdgeS002G002082F00LogH1_exact : hsum (q11EdgeS002G002082F00LogY ^ 2) 1 5 = q11EdgeS002G002082F00LogH1 := by
  have hBridge1 : q11EdgeS002G002082F00LogY = N3.frac (28087537051) (1127599164827) := rfl
  have hInt2 : (1127599164827 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1127599164827 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1271479876518547913939929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (28087537051 : Int) * (28087537051 : Int) * (1271479876518547913939929 : Int) = (788909737591297776601 : Int) * 1127599164827 * 1127599164827 := rfl
  have hBridge6 : (q11EdgeS002G002082F00LogY * q11EdgeS002G002082F00LogY) = N3.frac (788909737591297776601) (1271479876518547913939929) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G002082F00LogY ^ 2) = (q11EdgeS002G002082F00LogY * q11EdgeS002G002082F00LogY) := pow_two q11EdgeS002G002082F00LogY
  have hBridge8 : (q11EdgeS002G002082F00LogY ^ 2) = N3.frac (788909737591297776601) (1271479876518547913939929) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G002082F00LogH1 = N3.frac (431403464967986103256200217003750607015037920566474624310216374380833166631271350270304225563496101) (1293728552780260104031118158465696836790863307159449062970429659403421545500476405122760949485582095) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G002082F00LogH2 = N3.frac (203589883074738879318644858271320315719015790145163251679207429963010751136) (1017498252762467243031393577195814643454973956537042625070067001978559734055) := rfl
  have hInt19 : (1271479876518547913939929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1017498252762467243031393577195814643454973956537042625070067001978559734055 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1293728552780260104031118158465696836790863307159449062970429659403421545500476405122760949485582095 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (788909737591297776601 : Int) * (203589883074738879318644858271320315719015790145163251679207429963010751136 : Int) * (1293728552780260104031118158465696836790863307159449062970429659403421545500476405122760949485582095 : Int) = (160614041232735245827497515184994751416818179991603320073154579692651464445881896050575734968736 : Int) * 1271479876518547913939929 * 1017498252762467243031393577195814643454973956537042625070067001978559734055 := rfl
  have hBridge23 : ((q11EdgeS002G002082F00LogY ^ 2) * q11EdgeS002G002082F00LogH2) = N3.frac (160614041232735245827497515184994751416818179991603320073154579692651464445881896050575734968736) (1293728552780260104031118158465696836790863307159449062970429659403421545500476405122760949485582095) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1293728552780260104031118158465696836790863307159449062970429659403421545500476405122760949485582095 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1293728552780260104031118158465696836790863307159449062970429659403421545500476405122760949485582095 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1293728552780260104031118158465696836790863307159449062970429659403421545500476405122760949485582095 + (160614041232735245827497515184994751416818179991603320073154579692651464445881896050575734968736 : Int) * 3) * (1293728552780260104031118158465696836790863307159449062970429659403421545500476405122760949485582095 : Int) = (431403464967986103256200217003750607015037920566474624310216374380833166631271350270304225563496101 : Int) * 3 * 1293728552780260104031118158465696836790863307159449062970429659403421545500476405122760949485582095 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS002G002082F00LogY ^ 2) * q11EdgeS002G002082F00LogH2)) = N3.frac (431403464967986103256200217003750607015037920566474624310216374380833166631271350270304225563496101) (1293728552780260104031118158465696836790863307159449062970429659403421545500476405122760949485582095) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1293728552780260104031118158465696836790863307159449062970429659403421545500476405122760949485582095 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1293728552780260104031118158465696836790863307159449062970429659403421545500476405122760949485582095 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (431403464967986103256200217003750607015037920566474624310216374380833166631271350270304225563496101 : Int) * 1293728552780260104031118158465696836790863307159449062970429659403421545500476405122760949485582095 = (431403464967986103256200217003750607015037920566474624310216374380833166631271350270304225563496101 : Int) * 1293728552780260104031118158465696836790863307159449062970429659403421545500476405122760949485582095 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS002G002082F00LogY ^ 2) * q11EdgeS002G002082F00LogH2)) = q11EdgeS002G002082F00LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G002082F00LogY ^ 2) 1 4 q11EdgeS002G002082F00LogH2 q11EdgeS002G002082F00LogH1 q11EdgeS002G002082F00LogH2_exact hBridge32
theorem q11EdgeS002G002082F00LogH0_exact : hsum (q11EdgeS002G002082F00LogY ^ 2) 0 6 = q11EdgeS002G002082F00LogH0 := by
  have hBridge1 : q11EdgeS002G002082F00LogY = N3.frac (28087537051) (1127599164827) := rfl
  have hInt2 : (1127599164827 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1127599164827 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1271479876518547913939929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (28087537051 : Int) * (28087537051 : Int) * (1271479876518547913939929 : Int) = (788909737591297776601 : Int) * 1127599164827 * 1127599164827 := rfl
  have hBridge6 : (q11EdgeS002G002082F00LogY * q11EdgeS002G002082F00LogY) = N3.frac (788909737591297776601) (1271479876518547913939929) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G002082F00LogY ^ 2) = (q11EdgeS002G002082F00LogY * q11EdgeS002G002082F00LogY) := pow_two q11EdgeS002G002082F00LogY
  have hBridge8 : (q11EdgeS002G002082F00LogY ^ 2) = N3.frac (788909737591297776601) (1271479876518547913939929) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G002082F00LogH0 = N3.frac (1645290158931908685109753467029324700761070187466118974740452127775281733911140707864695416532549700437470801309321060503956) (1644949820537564814569960425696008871747094352097153954317767722273180339554352144338319047052437672082698815441451427971255) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G002082F00LogH1 = N3.frac (431403464967986103256200217003750607015037920566474624310216374380833166631271350270304225563496101) (1293728552780260104031118158465696836790863307159449062970429659403421545500476405122760949485582095) := rfl
  have hInt19 : (1271479876518547913939929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1293728552780260104031118158465696836790863307159449062970429659403421545500476405122760949485582095 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1644949820537564814569960425696008871747094352097153954317767722273180339554352144338319047052437672082698815441451427971255 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (788909737591297776601 : Int) * (431403464967986103256200217003750607015037920566474624310216374380833166631271350270304225563496101 : Int) * (1644949820537564814569960425696008871747094352097153954317767722273180339554352144338319047052437672082698815441451427971255 : Int) = (340338394343870539793041333315829013975835368965020422684405502101394356788563526376369480112028354771985867869632532701 : Int) * 1271479876518547913939929 * 1293728552780260104031118158465696836790863307159449062970429659403421545500476405122760949485582095 := rfl
  have hBridge23 : ((q11EdgeS002G002082F00LogY ^ 2) * q11EdgeS002G002082F00LogH1) = N3.frac (340338394343870539793041333315829013975835368965020422684405502101394356788563526376369480112028354771985867869632532701) (1644949820537564814569960425696008871747094352097153954317767722273180339554352144338319047052437672082698815441451427971255) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1644949820537564814569960425696008871747094352097153954317767722273180339554352144338319047052437672082698815441451427971255 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1644949820537564814569960425696008871747094352097153954317767722273180339554352144338319047052437672082698815441451427971255 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1644949820537564814569960425696008871747094352097153954317767722273180339554352144338319047052437672082698815441451427971255 + (340338394343870539793041333315829013975835368965020422684405502101394356788563526376369480112028354771985867869632532701 : Int) * 1) * (1644949820537564814569960425696008871747094352097153954317767722273180339554352144338319047052437672082698815441451427971255 : Int) = (1645290158931908685109753467029324700761070187466118974740452127775281733911140707864695416532549700437470801309321060503956 : Int) * 1 * 1644949820537564814569960425696008871747094352097153954317767722273180339554352144338319047052437672082698815441451427971255 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS002G002082F00LogY ^ 2) * q11EdgeS002G002082F00LogH1)) = N3.frac (1645290158931908685109753467029324700761070187466118974740452127775281733911140707864695416532549700437470801309321060503956) (1644949820537564814569960425696008871747094352097153954317767722273180339554352144338319047052437672082698815441451427971255) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1644949820537564814569960425696008871747094352097153954317767722273180339554352144338319047052437672082698815441451427971255 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1644949820537564814569960425696008871747094352097153954317767722273180339554352144338319047052437672082698815441451427971255 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1645290158931908685109753467029324700761070187466118974740452127775281733911140707864695416532549700437470801309321060503956 : Int) * 1644949820537564814569960425696008871747094352097153954317767722273180339554352144338319047052437672082698815441451427971255 = (1645290158931908685109753467029324700761070187466118974740452127775281733911140707864695416532549700437470801309321060503956 : Int) * 1644949820537564814569960425696008871747094352097153954317767722273180339554352144338319047052437672082698815441451427971255 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS002G002082F00LogY ^ 2) * q11EdgeS002G002082F00LogH1)) = q11EdgeS002G002082F00LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G002082F00LogY ^ 2) 0 5 q11EdgeS002G002082F00LogH1 q11EdgeS002G002082F00LogH0 q11EdgeS002G002082F00LogH1_exact hBridge32
theorem q11EdgeS002G002082F00LogP0_exact : (q11EdgeS002G002082F00LogY ^ 2) ^ (0 : Nat) = q11EdgeS002G002082F00LogP0 := by
  have hBridge1 : q11EdgeS002G002082F00LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS002G002082F00LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS002G002082F00LogP1_exact : (q11EdgeS002G002082F00LogY ^ 2) ^ (1 : Nat) = q11EdgeS002G002082F00LogP1 := by
  have hBridge1 : q11EdgeS002G002082F00LogP1 = N3.frac (788909737591297776601) (1271479876518547913939929) := rfl
  have hBridge2 : q11EdgeS002G002082F00LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS002G002082F00LogY = N3.frac (28087537051) (1127599164827) := rfl
  have hInt4 : (1127599164827 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1127599164827 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1271479876518547913939929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (28087537051 : Int) * (28087537051 : Int) * (1271479876518547913939929 : Int) = (788909737591297776601 : Int) * 1127599164827 * 1127599164827 := rfl
  have hBridge8 : (q11EdgeS002G002082F00LogY * q11EdgeS002G002082F00LogY) = N3.frac (788909737591297776601) (1271479876518547913939929) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G002082F00LogY ^ 2) = (q11EdgeS002G002082F00LogY * q11EdgeS002G002082F00LogY) := pow_two q11EdgeS002G002082F00LogY
  have hBridge10 : (q11EdgeS002G002082F00LogY ^ 2) = N3.frac (788909737591297776601) (1271479876518547913939929) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1271479876518547913939929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1271479876518547913939929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (788909737591297776601 : Int) * (1271479876518547913939929 : Int) = (788909737591297776601 : Int) * 1 * 1271479876518547913939929 := rfl
  have hBridge15 : (q11EdgeS002G002082F00LogP0 * (q11EdgeS002G002082F00LogY ^ 2)) = N3.frac (788909737591297776601) (1271479876518547913939929) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1271479876518547913939929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1271479876518547913939929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (788909737591297776601 : Int) * 1271479876518547913939929 = (788909737591297776601 : Int) * 1271479876518547913939929 := rfl
  have hBridge19 : (q11EdgeS002G002082F00LogP0 * (q11EdgeS002G002082F00LogY ^ 2)) = q11EdgeS002G002082F00LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G002082F00LogY ^ 2) 0 q11EdgeS002G002082F00LogP0 q11EdgeS002G002082F00LogP1 q11EdgeS002G002082F00LogP0_exact hBridge19
theorem q11EdgeS002G002082F00LogP2_exact : (q11EdgeS002G002082F00LogY ^ 2) ^ (2 : Nat) = q11EdgeS002G002082F00LogP2 := by
  have hBridge1 : q11EdgeS002G002082F00LogP2 = N3.frac (622378574066370316203592388487286103113201) (1616661076391621850901691131789060012519820525041) := rfl
  have hBridge2 : q11EdgeS002G002082F00LogP1 = N3.frac (788909737591297776601) (1271479876518547913939929) := rfl
  have hBridge3 : q11EdgeS002G002082F00LogY = N3.frac (28087537051) (1127599164827) := rfl
  have hInt4 : (1127599164827 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1127599164827 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1271479876518547913939929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (28087537051 : Int) * (28087537051 : Int) * (1271479876518547913939929 : Int) = (788909737591297776601 : Int) * 1127599164827 * 1127599164827 := rfl
  have hBridge8 : (q11EdgeS002G002082F00LogY * q11EdgeS002G002082F00LogY) = N3.frac (788909737591297776601) (1271479876518547913939929) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G002082F00LogY ^ 2) = (q11EdgeS002G002082F00LogY * q11EdgeS002G002082F00LogY) := pow_two q11EdgeS002G002082F00LogY
  have hBridge10 : (q11EdgeS002G002082F00LogY ^ 2) = N3.frac (788909737591297776601) (1271479876518547913939929) := hBridge9.trans hBridge8
  have hInt11 : (1271479876518547913939929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1271479876518547913939929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1616661076391621850901691131789060012519820525041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (788909737591297776601 : Int) * (788909737591297776601 : Int) * (1616661076391621850901691131789060012519820525041 : Int) = (622378574066370316203592388487286103113201 : Int) * 1271479876518547913939929 * 1271479876518547913939929 := rfl
  have hBridge15 : (q11EdgeS002G002082F00LogP1 * (q11EdgeS002G002082F00LogY ^ 2)) = N3.frac (622378574066370316203592388487286103113201) (1616661076391621850901691131789060012519820525041) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1616661076391621850901691131789060012519820525041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1616661076391621850901691131789060012519820525041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (622378574066370316203592388487286103113201 : Int) * 1616661076391621850901691131789060012519820525041 = (622378574066370316203592388487286103113201 : Int) * 1616661076391621850901691131789060012519820525041 := rfl
  have hBridge19 : (q11EdgeS002G002082F00LogP1 * (q11EdgeS002G002082F00LogY ^ 2)) = q11EdgeS002G002082F00LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G002082F00LogY ^ 2) 1 q11EdgeS002G002082F00LogP1 q11EdgeS002G002082F00LogP2 q11EdgeS002G002082F00LogP1_exact hBridge19
theorem q11EdgeS002G002082F00LogP3_exact : (q11EdgeS002G002082F00LogY ^ 2) ^ (3 : Nat) = q11EdgeS002G002082F00LogP3 := by
  have hBridge1 : q11EdgeS002G002082F00LogP3 = N3.frac (491000517549146293750328477034196210012209584665538375512009801) (2055552025782762107134128438779423522131260518256651767818317175714262089) := rfl
  have hBridge2 : q11EdgeS002G002082F00LogP2 = N3.frac (622378574066370316203592388487286103113201) (1616661076391621850901691131789060012519820525041) := rfl
  have hBridge3 : q11EdgeS002G002082F00LogY = N3.frac (28087537051) (1127599164827) := rfl
  have hInt4 : (1127599164827 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1127599164827 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1271479876518547913939929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (28087537051 : Int) * (28087537051 : Int) * (1271479876518547913939929 : Int) = (788909737591297776601 : Int) * 1127599164827 * 1127599164827 := rfl
  have hBridge8 : (q11EdgeS002G002082F00LogY * q11EdgeS002G002082F00LogY) = N3.frac (788909737591297776601) (1271479876518547913939929) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G002082F00LogY ^ 2) = (q11EdgeS002G002082F00LogY * q11EdgeS002G002082F00LogY) := pow_two q11EdgeS002G002082F00LogY
  have hBridge10 : (q11EdgeS002G002082F00LogY ^ 2) = N3.frac (788909737591297776601) (1271479876518547913939929) := hBridge9.trans hBridge8
  have hInt11 : (1616661076391621850901691131789060012519820525041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1271479876518547913939929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2055552025782762107134128438779423522131260518256651767818317175714262089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (622378574066370316203592388487286103113201 : Int) * (788909737591297776601 : Int) * (2055552025782762107134128438779423522131260518256651767818317175714262089 : Int) = (491000517549146293750328477034196210012209584665538375512009801 : Int) * 1616661076391621850901691131789060012519820525041 * 1271479876518547913939929 := rfl
  have hBridge15 : (q11EdgeS002G002082F00LogP2 * (q11EdgeS002G002082F00LogY ^ 2)) = N3.frac (491000517549146293750328477034196210012209584665538375512009801) (2055552025782762107134128438779423522131260518256651767818317175714262089) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (2055552025782762107134128438779423522131260518256651767818317175714262089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2055552025782762107134128438779423522131260518256651767818317175714262089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (491000517549146293750328477034196210012209584665538375512009801 : Int) * 2055552025782762107134128438779423522131260518256651767818317175714262089 = (491000517549146293750328477034196210012209584665538375512009801 : Int) * 2055552025782762107134128438779423522131260518256651767818317175714262089 := rfl
  have hBridge19 : (q11EdgeS002G002082F00LogP2 * (q11EdgeS002G002082F00LogY ^ 2)) = q11EdgeS002G002082F00LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G002082F00LogY ^ 2) 2 q11EdgeS002G002082F00LogP2 q11EdgeS002G002082F00LogP3 q11EdgeS002G002082F00LogP2_exact hBridge19
theorem q11EdgeS002G002082F00LogP4_exact : (q11EdgeS002G002082F00LogY ^ 2) ^ (4 : Nat) = q11EdgeS002G002082F00LogP4 := by
  have hBridge1 : q11EdgeS002G002082F00LogP4 = N3.frac (387355089456888401513846867720907122330863739852769495264541398115225157304220466401) (2613593035919717381881046784779185528870430923554442551455413453340245546465608899237900908051681) := rfl
  have hBridge2 : q11EdgeS002G002082F00LogP3 = N3.frac (491000517549146293750328477034196210012209584665538375512009801) (2055552025782762107134128438779423522131260518256651767818317175714262089) := rfl
  have hBridge3 : q11EdgeS002G002082F00LogY = N3.frac (28087537051) (1127599164827) := rfl
  have hInt4 : (1127599164827 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1127599164827 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1271479876518547913939929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (28087537051 : Int) * (28087537051 : Int) * (1271479876518547913939929 : Int) = (788909737591297776601 : Int) * 1127599164827 * 1127599164827 := rfl
  have hBridge8 : (q11EdgeS002G002082F00LogY * q11EdgeS002G002082F00LogY) = N3.frac (788909737591297776601) (1271479876518547913939929) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G002082F00LogY ^ 2) = (q11EdgeS002G002082F00LogY * q11EdgeS002G002082F00LogY) := pow_two q11EdgeS002G002082F00LogY
  have hBridge10 : (q11EdgeS002G002082F00LogY ^ 2) = N3.frac (788909737591297776601) (1271479876518547913939929) := hBridge9.trans hBridge8
  have hInt11 : (2055552025782762107134128438779423522131260518256651767818317175714262089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1271479876518547913939929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2613593035919717381881046784779185528870430923554442551455413453340245546465608899237900908051681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (491000517549146293750328477034196210012209584665538375512009801 : Int) * (788909737591297776601 : Int) * (2613593035919717381881046784779185528870430923554442551455413453340245546465608899237900908051681 : Int) = (387355089456888401513846867720907122330863739852769495264541398115225157304220466401 : Int) * 2055552025782762107134128438779423522131260518256651767818317175714262089 * 1271479876518547913939929 := rfl
  have hBridge15 : (q11EdgeS002G002082F00LogP3 * (q11EdgeS002G002082F00LogY ^ 2)) = N3.frac (387355089456888401513846867720907122330863739852769495264541398115225157304220466401) (2613593035919717381881046784779185528870430923554442551455413453340245546465608899237900908051681) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (2613593035919717381881046784779185528870430923554442551455413453340245546465608899237900908051681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2613593035919717381881046784779185528870430923554442551455413453340245546465608899237900908051681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (387355089456888401513846867720907122330863739852769495264541398115225157304220466401 : Int) * 2613593035919717381881046784779185528870430923554442551455413453340245546465608899237900908051681 = (387355089456888401513846867720907122330863739852769495264541398115225157304220466401 : Int) * 2613593035919717381881046784779185528870430923554442551455413453340245546465608899237900908051681 := rfl
  have hBridge19 : (q11EdgeS002G002082F00LogP3 * (q11EdgeS002G002082F00LogY ^ 2)) = q11EdgeS002G002082F00LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G002082F00LogY ^ 2) 3 q11EdgeS002G002082F00LogP3 q11EdgeS002G002082F00LogP4 q11EdgeS002G002082F00LogP3_exact hBridge19
theorem q11EdgeS002G002082F00LogP5_exact : (q11EdgeS002G002082F00LogY ^ 2) ^ (5 : Nat) = q11EdgeS002G002082F00LogP5 := by
  have hBridge1 : q11EdgeS002G002082F00LogP5 = N3.frac (305588201978087504827578902730897242677229077627149647285606377454774901564108804658916283273430524483001) (3323130950580939019333253385244462367165847175953846372359126711662990584958287160279432418287752872894341041295861470649) := rfl
  have hBridge2 : q11EdgeS002G002082F00LogP4 = N3.frac (387355089456888401513846867720907122330863739852769495264541398115225157304220466401) (2613593035919717381881046784779185528870430923554442551455413453340245546465608899237900908051681) := rfl
  have hBridge3 : q11EdgeS002G002082F00LogY = N3.frac (28087537051) (1127599164827) := rfl
  have hInt4 : (1127599164827 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1127599164827 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1271479876518547913939929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (28087537051 : Int) * (28087537051 : Int) * (1271479876518547913939929 : Int) = (788909737591297776601 : Int) * 1127599164827 * 1127599164827 := rfl
  have hBridge8 : (q11EdgeS002G002082F00LogY * q11EdgeS002G002082F00LogY) = N3.frac (788909737591297776601) (1271479876518547913939929) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G002082F00LogY ^ 2) = (q11EdgeS002G002082F00LogY * q11EdgeS002G002082F00LogY) := pow_two q11EdgeS002G002082F00LogY
  have hBridge10 : (q11EdgeS002G002082F00LogY ^ 2) = N3.frac (788909737591297776601) (1271479876518547913939929) := hBridge9.trans hBridge8
  have hInt11 : (2613593035919717381881046784779185528870430923554442551455413453340245546465608899237900908051681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1271479876518547913939929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (3323130950580939019333253385244462367165847175953846372359126711662990584958287160279432418287752872894341041295861470649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (387355089456888401513846867720907122330863739852769495264541398115225157304220466401 : Int) * (788909737591297776601 : Int) * (3323130950580939019333253385244462367165847175953846372359126711662990584958287160279432418287752872894341041295861470649 : Int) = (305588201978087504827578902730897242677229077627149647285606377454774901564108804658916283273430524483001 : Int) * 2613593035919717381881046784779185528870430923554442551455413453340245546465608899237900908051681 * 1271479876518547913939929 := rfl
  have hBridge15 : (q11EdgeS002G002082F00LogP4 * (q11EdgeS002G002082F00LogY ^ 2)) = N3.frac (305588201978087504827578902730897242677229077627149647285606377454774901564108804658916283273430524483001) (3323130950580939019333253385244462367165847175953846372359126711662990584958287160279432418287752872894341041295861470649) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (3323130950580939019333253385244462367165847175953846372359126711662990584958287160279432418287752872894341041295861470649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (3323130950580939019333253385244462367165847175953846372359126711662990584958287160279432418287752872894341041295861470649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (305588201978087504827578902730897242677229077627149647285606377454774901564108804658916283273430524483001 : Int) * 3323130950580939019333253385244462367165847175953846372359126711662990584958287160279432418287752872894341041295861470649 = (305588201978087504827578902730897242677229077627149647285606377454774901564108804658916283273430524483001 : Int) * 3323130950580939019333253385244462367165847175953846372359126711662990584958287160279432418287752872894341041295861470649 := rfl
  have hBridge19 : (q11EdgeS002G002082F00LogP4 * (q11EdgeS002G002082F00LogY ^ 2)) = q11EdgeS002G002082F00LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G002082F00LogY ^ 2) 4 q11EdgeS002G002082F00LogP4 q11EdgeS002G002082F00LogP5 q11EdgeS002G002082F00LogP4_exact hBridge19
theorem q11EdgeS002G002082F00LogP6_exact : (q11EdgeS002G002082F00LogY ^ 2) ^ (6 : Nat) = q11EdgeS002G002082F00LogP6 := by
  have hBridge1 : q11EdgeS002G002082F00LogP6 = N3.frac (241081508233529517581651954226947984545192754140434294592210110436449622806216338448646193199124602627430535145380786320059601) (4225294130699617094438365834251325866212284315157078813525870649770115932512468561859936933101746224748284427476476908554889021270327481782643921) := rfl
  have hBridge2 : q11EdgeS002G002082F00LogP5 = N3.frac (305588201978087504827578902730897242677229077627149647285606377454774901564108804658916283273430524483001) (3323130950580939019333253385244462367165847175953846372359126711662990584958287160279432418287752872894341041295861470649) := rfl
  have hBridge3 : q11EdgeS002G002082F00LogY = N3.frac (28087537051) (1127599164827) := rfl
  have hInt4 : (1127599164827 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1127599164827 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1271479876518547913939929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (28087537051 : Int) * (28087537051 : Int) * (1271479876518547913939929 : Int) = (788909737591297776601 : Int) * 1127599164827 * 1127599164827 := rfl
  have hBridge8 : (q11EdgeS002G002082F00LogY * q11EdgeS002G002082F00LogY) = N3.frac (788909737591297776601) (1271479876518547913939929) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G002082F00LogY ^ 2) = (q11EdgeS002G002082F00LogY * q11EdgeS002G002082F00LogY) := pow_two q11EdgeS002G002082F00LogY
  have hBridge10 : (q11EdgeS002G002082F00LogY ^ 2) = N3.frac (788909737591297776601) (1271479876518547913939929) := hBridge9.trans hBridge8
  have hInt11 : (3323130950580939019333253385244462367165847175953846372359126711662990584958287160279432418287752872894341041295861470649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1271479876518547913939929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4225294130699617094438365834251325866212284315157078813525870649770115932512468561859936933101746224748284427476476908554889021270327481782643921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (305588201978087504827578902730897242677229077627149647285606377454774901564108804658916283273430524483001 : Int) * (788909737591297776601 : Int) * (4225294130699617094438365834251325866212284315157078813525870649770115932512468561859936933101746224748284427476476908554889021270327481782643921 : Int) = (241081508233529517581651954226947984545192754140434294592210110436449622806216338448646193199124602627430535145380786320059601 : Int) * 3323130950580939019333253385244462367165847175953846372359126711662990584958287160279432418287752872894341041295861470649 * 1271479876518547913939929 := rfl
  have hBridge15 : (q11EdgeS002G002082F00LogP5 * (q11EdgeS002G002082F00LogY ^ 2)) = N3.frac (241081508233529517581651954226947984545192754140434294592210110436449622806216338448646193199124602627430535145380786320059601) (4225294130699617094438365834251325866212284315157078813525870649770115932512468561859936933101746224748284427476476908554889021270327481782643921) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (4225294130699617094438365834251325866212284315157078813525870649770115932512468561859936933101746224748284427476476908554889021270327481782643921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (4225294130699617094438365834251325866212284315157078813525870649770115932512468561859936933101746224748284427476476908554889021270327481782643921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (241081508233529517581651954226947984545192754140434294592210110436449622806216338448646193199124602627430535145380786320059601 : Int) * 4225294130699617094438365834251325866212284315157078813525870649770115932512468561859936933101746224748284427476476908554889021270327481782643921 = (241081508233529517581651954226947984545192754140434294592210110436449622806216338448646193199124602627430535145380786320059601 : Int) * 4225294130699617094438365834251325866212284315157078813525870649770115932512468561859936933101746224748284427476476908554889021270327481782643921 := rfl
  have hBridge19 : (q11EdgeS002G002082F00LogP5 * (q11EdgeS002G002082F00LogY ^ 2)) = q11EdgeS002G002082F00LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G002082F00LogY ^ 2) 5 q11EdgeS002G002082F00LogP5 q11EdgeS002G002082F00LogP6 q11EdgeS002G002082F00LogP5_exact hBridge19
def q11EdgeS002G002082F00LogPositive : QI := ⟨((292644661019 : Rat) / 137438953472), ((1170578644077 : Rat) / 549755813888)⟩
theorem q11EdgeS002G002082F00LogPositive_exact : logPos q11EdgeS002G002082F00LogArgument q11EdgeS002G002082F00LogK = q11EdgeS002G002082F00LogPositive := by
  refine q11LogPos082_exact q11EdgeS002G002082F00LogArgument q11EdgeS002G002082F00LogK q11EdgeS002G002082F00LogDown q11EdgeS002G002082F00LogUp q11EdgeS002G002082F00LogY q11EdgeS002G002082F00LogH0 q11EdgeS002G002082F00LogP6 q11EdgeS002G002082F00LogPositive
    q11EdgeS002G002082F00LogDown_exact q11EdgeS002G002082F00LogUp_exact q11EdgeS002G002082F00LogY_exact q11EdgeS002G002082F00LogH0_exact q11EdgeS002G002082F00LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G002082F00LogDown = N3.frac (577843350939) (549755813888) := rfl
  have hBridge5 : q11EdgeS002G002082F00LogUp = N3.frac (1155686701879) (1099511627776) := rfl
  have hBridge6 : q11EdgeS002G002082F00LogY = N3.frac (28087537051) (1127599164827) := rfl
  have hBridge7 : q11EdgeS002G002082F00LogH0 = N3.frac (1645290158931908685109753467029324700761070187466118974740452127775281733911140707864695416532549700437470801309321060503956) (1644949820537564814569960425696008871747094352097153954317767722273180339554352144338319047052437672082698815441451427971255) := rfl
  have hBridge8 : q11EdgeS002G002082F00LogP6 = N3.frac (241081508233529517581651954226947984545192754140434294592210110436449622806216338448646193199124602627430535145380786320059601) (4225294130699617094438365834251325866212284315157078813525870649770115932512468561859936933101746224748284427476476908554889021270327481782643921) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (549755813888 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 549755813887 rfl
  have hInt11 : (0 : Int) * 549755813888 < (577843350939 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 577843350938 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS002G002082F00LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt14 : 0 < (1127599164827 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1127599164826 rfl
  have hInt15 : (0 : Int) * 1127599164827 ≤ (28087537051 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 28087537051 rfl
  have hBridge16 : (0 : Rat) ≤ q11EdgeS002G002082F00LogY := by simpa only [hBridge1, hBridge6] using N3.le hInt13 hInt14 hInt15
  have hInt17 : (1127599164827 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1644949820537564814569960425696008871747094352097153954317767722273180339554352144338319047052437672082698815441451427971255 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1854844043820481617089468497177260993969206147788719474852355394202216236822643751328945113989395235114923277967962841497073684963047885 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (28087537051 : Int) * (1645290158931908685109753467029324700761070187466118974740452127775281733911140707864695416532549700437470801309321060503956 : Int) * (1854844043820481617089468497177260993969206147788719474852355394202216236822643751328945113989395235114923277967962841497073684963047885 : Int) = (46212148298645663779168892506661864436136046788866132510196582247380011903192687773823999606687867658536412040506214598559476882073756 : Int) * 1127599164827 * 1644949820537564814569960425696008871747094352097153954317767722273180339554352144338319047052437672082698815441451427971255 := rfl
  have hBridge21 : (q11EdgeS002G002082F00LogY * q11EdgeS002G002082F00LogH0) = N3.frac (46212148298645663779168892506661864436136046788866132510196582247380011903192687773823999606687867658536412040506214598559476882073756) (1854844043820481617089468497177260993969206147788719474852355394202216236822643751328945113989395235114923277967962841497073684963047885) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1854844043820481617089468497177260993969206147788719474852355394202216236822643751328945113989395235114923277967962841497073684963047885 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1854844043820481617089468497177260993969206147788719474852355394202216236822643751328945113989395235114923277967962841497073684963047885 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2 : Int) * (46212148298645663779168892506661864436136046788866132510196582247380011903192687773823999606687867658536412040506214598559476882073756 : Int) * (1854844043820481617089468497177260993969206147788719474852355394202216236822643751328945113989395235114923277967962841497073684963047885 : Int) = (92424296597291327558337785013323728872272093577732265020393164494760023806385375547647999213375735317072824081012429197118953764147512 : Int) * 1 * 1854844043820481617089468497177260993969206147788719474852355394202216236822643751328945113989395235114923277967962841497073684963047885 := rfl
  have hBridge26 : ((2 : Rat) * (q11EdgeS002G002082F00LogY * q11EdgeS002G002082F00LogH0)) = N3.frac (92424296597291327558337785013323728872272093577732265020393164494760023806385375547647999213375735317072824081012429197118953764147512) (1854844043820481617089468497177260993969206147788719474852355394202216236822643751328945113989395235114923277967962841497073684963047885) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge21).trans (N3.mul hInt22 hInt23 hInt24 hInt25)
  have hInt27 : (1127599164827 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (4225294130699617094438365834251325866212284315157078813525870649770115932512468561859936933101746224748284427476476908554889021270327481782643921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (4764438132925313216897393701328486157558394131658993727448787815838814545044025846117358671516420813641465758723525213274843711872092707054895342463528566667 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (28087537051 : Int) * (241081508233529517581651954226947984545192754140434294592210110436449622806216338448646193199124602627430535145380786320059601 : Int) * (4764438132925313216897393701328486157558394131658993727448787815838814545044025846117358671516420813641465758723525213274843711872092707054895342463528566667 : Int) = (6771385794820221885576805182135957578562876865856181906589750412860580561464575999297905812270516497063607104824640507268187987615776651 : Int) * 1127599164827 * 4225294130699617094438365834251325866212284315157078813525870649770115932512468561859936933101746224748284427476476908554889021270327481782643921 := rfl
  have hBridge31 : (q11EdgeS002G002082F00LogY * q11EdgeS002G002082F00LogP6) = N3.frac (6771385794820221885576805182135957578562876865856181906589750412860580561464575999297905812270516497063607104824640507268187987615776651) (4764438132925313216897393701328486157558394131658993727448787815838814545044025846117358671516420813641465758723525213274843711872092707054895342463528566667) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge8).trans (N3.mul hInt27 hInt28 hInt29 hInt30)
  have hInt32 : (1127599164827 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (1127599164827 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1271479876518547913939929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (28087537051 : Int) * (28087537051 : Int) * (1271479876518547913939929 : Int) = (788909737591297776601 : Int) * 1127599164827 * 1127599164827 := rfl
  have hBridge36 : (q11EdgeS002G002082F00LogY * q11EdgeS002G002082F00LogY) = N3.frac (788909737591297776601) (1271479876518547913939929) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt32 hInt33 hInt34 hInt35)
  have hBridge37 : (q11EdgeS002G002082F00LogY ^ 2) = (q11EdgeS002G002082F00LogY * q11EdgeS002G002082F00LogY) := pow_two q11EdgeS002G002082F00LogY
  have hBridge38 : (q11EdgeS002G002082F00LogY ^ 2) = N3.frac (788909737591297776601) (1271479876518547913939929) := hBridge37.trans hBridge36
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1271479876518547913939929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1271479876518547913939929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((1 : Int) * 1271479876518547913939929 - (788909737591297776601 : Int) * 1) * (1271479876518547913939929 : Int) = (1270690966780956616163328 : Int) * 1 * 1271479876518547913939929 := rfl
  have hBridge43 : ((1 : Rat) - (q11EdgeS002G002082F00LogY ^ 2)) = N3.frac (1270690966780956616163328) (1271479876518547913939929) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge38).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (4764438132925313216897393701328486157558394131658993727448787815838814545044025846117358671516420813641465758723525213274843711872092707054895342463528566667 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (1271479876518547913939929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (4761481962161912817328092598517682331335350995742913208908341270695259579764129844209226425041074712630152103790973776437089400347728212489561458854953222144 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (1270690966780956616163328 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (6771385794820221885576805182135957578562876865856181906589750412860580561464575999297905812270516497063607104824640507268187987615776651 : Int) * 1271479876518547913939929 * (4761481962161912817328092598517682331335350995742913208908341270695259579764129844209226425041074712630152103790973776437089400347728212489561458854953222144 : Int) = (6771385794820221885576805182135957578562876865856181906589750412860580561464575999297905812270516497063607104824640507268187987615776651 : Int) * 4764438132925313216897393701328486157558394131658993727448787815838814545044025846117358671516420813641465758723525213274843711872092707054895342463528566667 * (1270690966780956616163328 : Int) := rfl
  have hBridge49 : ((q11EdgeS002G002082F00LogY * q11EdgeS002G002082F00LogP6) / ((1 : Rat) - (q11EdgeS002G002082F00LogY ^ 2))) = N3.frac (6771385794820221885576805182135957578562876865856181906589750412860580561464575999297905812270516497063607104824640507268187987615776651) (4761481962161912817328092598517682331335350995742913208908341270695259579764129844209226425041074712630152103790973776437089400347728212489561458854953222144) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge31 hBridge43).trans (N3.div hInt44 hInt47 hInt45 hInt46 hInt48)
  have hInt50 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (4761481962161912817328092598517682331335350995742913208908341270695259579764129844209226425041074712630152103790973776437089400347728212489561458854953222144 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (2380740981080956408664046299258841165667675497871456604454170635347629789882064922104613212520537356315076051895486888218544700173864106244780729427476611072 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (2 : Int) * (6771385794820221885576805182135957578562876865856181906589750412860580561464575999297905812270516497063607104824640507268187987615776651 : Int) * (2380740981080956408664046299258841165667675497871456604454170635347629789882064922104613212520537356315076051895486888218544700173864106244780729427476611072 : Int) = (6771385794820221885576805182135957578562876865856181906589750412860580561464575999297905812270516497063607104824640507268187987615776651 : Int) * 1 * 4761481962161912817328092598517682331335350995742913208908341270695259579764129844209226425041074712630152103790973776437089400347728212489561458854953222144 := rfl
  have hBridge54 : ((2 : Rat) * ((q11EdgeS002G002082F00LogY * q11EdgeS002G002082F00LogP6) / ((1 : Rat) - (q11EdgeS002G002082F00LogY ^ 2)))) = N3.frac (6771385794820221885576805182135957578562876865856181906589750412860580561464575999297905812270516497063607104824640507268187987615776651) (2380740981080956408664046299258841165667675497871456604454170635347629789882064922104613212520537356315076051895486888218544700173864106244780729427476611072) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge49).trans (N3.mul hInt50 hInt51 hInt52 hInt53)
  have hInt55 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge56 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt55
  have hBridge57 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge58 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge60 : (q11EdgeS002G002082F00LogK : Rat) = (3 : Rat) := by simp only [q11EdgeS002G002082F00LogK, Int.cast_ofNat]
  have hBridge61 : (q11EdgeS002G002082F00LogK : Rat) = N3.frac (3) (1) := hBridge60.trans hBridge59
  have hInt62 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : (0 : Int) * 1 ≤ (3 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3 rfl
  have hBridge65 : (0 : Rat) ≤ (q11EdgeS002G002082F00LogK : Rat) := by simpa only [hBridge1, hBridge61] using N3.le hInt62 hInt63 hInt64
  have hInt66 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt67 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : ((1155686701879 : Int) * 549755813888 - (577843350939 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := rfl
  have hBridge70 : (q11EdgeS002G002082F00LogUp - q11EdgeS002G002082F00LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt66 hInt67 hInt68 hInt69)
  have hInt71 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt72 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1155686701878 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (577843350939 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (1 : Int) * 549755813888 * (1155686701878 : Int) = (1 : Int) * 1099511627776 * (577843350939 : Int) := rfl
  have hBridge76 : ((q11EdgeS002G002082F00LogUp - q11EdgeS002G002082F00LogDown) / q11EdgeS002G002082F00LogDown) = N3.frac (1) (1155686701878) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge70 hBridge4).trans (N3.div hInt71 hInt74 hInt72 hInt73 hInt75)
  have hInt77 : (1854844043820481617089468497177260993969206147788719474852355394202216236822643751328945113989395235114923277967962841497073684963047885 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt78 : (2380740981080956408664046299258841165667675497871456604454170635347629789882064922104613212520537356315076051895486888218544700173864106244780729427476611072 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (130940753959452602476522546459236264111722152382930113244979384944119638443513570715753726688629554597329182854251778852019958509562525843462940118511213608960 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : ((92424296597291327558337785013323728872272093577732265020393164494760023806385375547647999213375735317072824081012429197118953764147512 : Int) * 2380740981080956408664046299258841165667675497871456604454170635347629789882064922104613212520537356315076051895486888218544700173864106244780729427476611072 - (6771385794820221885576805182135957578562876865856181906589750412860580561464575999297905812270516497063607104824640507268187987615776651 : Int) * 1854844043820481617089468497177260993969206147788719474852355394202216236822643751328945113989395235114923277967962841497073684963047885) * (130940753959452602476522546459236264111722152382930113244979384944119638443513570715753726688629554597329182854251778852019958509562525843462940118511213608960 : Int) = (6524595488736777550762189717042113853394304890892425463683651718813953811989160533816442646688408990777860276386502577785464639606819844699846303832803219747 : Int) * 1854844043820481617089468497177260993969206147788719474852355394202216236822643751328945113989395235114923277967962841497073684963047885 * 2380740981080956408664046299258841165667675497871456604454170635347629789882064922104613212520537356315076051895486888218544700173864106244780729427476611072 := rfl
  have hBridge81 : (((2 : Rat) * (q11EdgeS002G002082F00LogY * q11EdgeS002G002082F00LogH0)) - ((2 : Rat) * ((q11EdgeS002G002082F00LogY * q11EdgeS002G002082F00LogP6) / ((1 : Rat) - (q11EdgeS002G002082F00LogY ^ 2))))) = N3.frac (6524595488736777550762189717042113853394304890892425463683651718813953811989160533816442646688408990777860276386502577785464639606819844699846303832803219747) (130940753959452602476522546459236264111722152382930113244979384944119638443513570715753726688629554597329182854251778852019958509562525843462940118511213608960) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge26 hBridge54).trans (N3.sub hInt77 hInt78 hInt79 hInt80)
  have hInt82 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt83 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (3 : Int) * (693147180559945309417 : Int) * (1000000000000000000000 : Int) = (2079441541679835928251 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge86 : ((q11EdgeS002G002082F00LogK : Rat) * L2.lo) = N3.frac (2079441541679835928251) (1000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge57).trans (N3.mul hInt82 hInt83 hInt84 hInt85)
  have hInt87 : (130940753959452602476522546459236264111722152382930113244979384944119638443513570715753726688629554597329182854251778852019958509562525843462940118511213608960 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (12487483402199993369724516530917765055820670355122577023027361387645686954833371230674145382750468692524832044053247342302318430858852943750661861277696000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : ((6524595488736777550762189717042113853394304890892425463683651718813953811989160533816442646688408990777860276386502577785464639606819844699846303832803219747 : Int) * 1000000000000000000000 + (2079441541679835928251 : Int) * 130940753959452602476522546459236264111722152382930113244979384944119638443513570715753726688629554597329182854251778852019958509562525843462940118511213608960) * (12487483402199993369724516530917765055820670355122577023027361387645686954833371230674145382750468692524832044053247342302318430858852943750661861277696000000000000000000000 : Int) = (26589225651826951768389979712290274752388188605385157554681497536221256598870896305336036512951378100706931729493195490546477302877287052174538945863274430115571275650011571 : Int) * 130940753959452602476522546459236264111722152382930113244979384944119638443513570715753726688629554597329182854251778852019958509562525843462940118511213608960 * 1000000000000000000000 := rfl
  have hBridge91 : ((((2 : Rat) * (q11EdgeS002G002082F00LogY * q11EdgeS002G002082F00LogH0)) - ((2 : Rat) * ((q11EdgeS002G002082F00LogY * q11EdgeS002G002082F00LogP6) / ((1 : Rat) - (q11EdgeS002G002082F00LogY ^ 2))))) + ((q11EdgeS002G002082F00LogK : Rat) * L2.lo)) = N3.frac (26589225651826951768389979712290274752388188605385157554681497536221256598870896305336036512951378100706931729493195490546477302877287052174538945863274430115571275650011571) (12487483402199993369724516530917765055820670355122577023027361387645686954833371230674145382750468692524832044053247342302318430858852943750661861277696000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge81 hBridge86).trans (N3.add hInt87 hInt88 hInt89 hInt90)
  have hInt92 : (1854844043820481617089468497177260993969206147788719474852355394202216236822643751328945113989395235114923277967962841497073684963047885 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (2380740981080956408664046299258841165667675497871456604454170635347629789882064922104613212520537356315076051895486888218544700173864106244780729427476611072 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (43646917986484200825507515486412088037240717460976704414993128314706546147837856905251242229543184865776394284750592950673319503187508614487646706170404536320 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : ((92424296597291327558337785013323728872272093577732265020393164494760023806385375547647999213375735317072824081012429197118953764147512 : Int) * 2380740981080956408664046299258841165667675497871456604454170635347629789882064922104613212520537356315076051895486888218544700173864106244780729427476611072 + (6771385794820221885576805182135957578562876865856181906589750412860580561464575999297905812270516497063607104824640507268187987615776651 : Int) * 1854844043820481617089468497177260993969206147788719474852355394202216236822643751328945113989395235114923277967962841497073684963047885) * (43646917986484200825507515486412088037240717460976704414993128314706546147837856905251242229543184865776394284750592950673319503187508614487646706170404536320 : Int) = (2174865162912259183835680718157446086935917820309126932441856058019377940571344359743702169483170783566876638578753130820820473712510100166448994156846217119 : Int) * 1854844043820481617089468497177260993969206147788719474852355394202216236822643751328945113989395235114923277967962841497073684963047885 * 2380740981080956408664046299258841165667675497871456604454170635347629789882064922104613212520537356315076051895486888218544700173864106244780729427476611072 := rfl
  have hBridge96 : (((2 : Rat) * (q11EdgeS002G002082F00LogY * q11EdgeS002G002082F00LogH0)) + ((2 : Rat) * ((q11EdgeS002G002082F00LogY * q11EdgeS002G002082F00LogP6) / ((1 : Rat) - (q11EdgeS002G002082F00LogY ^ 2))))) = N3.frac (2174865162912259183835680718157446086935917820309126932441856058019377940571344359743702169483170783566876638578753130820820473712510100166448994156846217119) (43646917986484200825507515486412088037240717460976704414993128314706546147837856905251242229543184865776394284750592950673319503187508614487646706170404536320) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge26 hBridge54).trans (N3.add hInt92 hInt93 hInt94 hInt95)
  have hInt97 : (43646917986484200825507515486412088037240717460976704414993128314706546147837856905251242229543184865776394284750592950673319503187508614487646706170404536320 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1155686701878 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (130940753959452602476522546459236264111722152382930113244979384944119638443513570715753726688629554597329182854251778852019958509562525843462940118511213608960 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : ((2174865162912259183835680718157446086935917820309126932441856058019377940571344359743702169483170783566876638578753130820820473712510100166448994156846217119 : Int) * 1155686701878 + (1 : Int) * 43646917986484200825507515486412088037240717460976704414993128314706546147837856905251242229543184865776394284750592950673319503187508614487646706170404536320) * (130940753959452602476522546459236264111722152382930113244979384944119638443513570715753726688629554597329182854251778852019958509562525843462940118511213608960 : Int) = (6524595488850078806723246377624245274516533610743618217924106028098441887088862686311973294073925873228821128189760921784011895661593065393476726606459987677 : Int) * 43646917986484200825507515486412088037240717460976704414993128314706546147837856905251242229543184865776394284750592950673319503187508614487646706170404536320 * 1155686701878 := rfl
  have hBridge101 : ((((2 : Rat) * (q11EdgeS002G002082F00LogY * q11EdgeS002G002082F00LogH0)) + ((2 : Rat) * ((q11EdgeS002G002082F00LogY * q11EdgeS002G002082F00LogP6) / ((1 : Rat) - (q11EdgeS002G002082F00LogY ^ 2))))) + ((q11EdgeS002G002082F00LogUp - q11EdgeS002G002082F00LogDown) / q11EdgeS002G002082F00LogDown)) = N3.frac (6524595488850078806723246377624245274516533610743618217924106028098441887088862686311973294073925873228821128189760921784011895661593065393476726606459987677) (130940753959452602476522546459236264111722152382930113244979384944119638443513570715753726688629554597329182854251778852019958509562525843462940118511213608960) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge96 hBridge76).trans (N3.add hInt97 hInt98 hInt99 hInt100)
  have hInt102 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (3 : Int) * (693147180559945309418 : Int) * (500000000000000000000 : Int) = (1039720770839917964127 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge106 : ((q11EdgeS002G002082F00LogK : Rat) * L2.hi) = N3.frac (1039720770839917964127) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge58).trans (N3.mul hInt102 hInt103 hInt104 hInt105)
  have hInt107 : (130940753959452602476522546459236264111722152382930113244979384944119638443513570715753726688629554597329182854251778852019958509562525843462940118511213608960 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (12487483402199993369724516530917765055820670355122577023027361387645686954833371230674145382750468692524832044053247342302318430858852943750661861277696000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : ((6524595488850078806723246377624245274516533610743618217924106028098441887088862686311973294073925873228821128189760921784011895661593065393476726606459987677 : Int) * 500000000000000000000 + (1039720770839917964127 : Int) * 130940753959452602476522546459236264111722152382930113244979384944119638443513570715753726688629554597329182854251778852019958509562525843462940118511213608960) * (12487483402199993369724516530917765055820670355122577023027361387645686954833371230674145382750468692524832044053247342302318430858852943750661861277696000000000000000000000 : Int) = (26589225651837757018210105189362083493819596186640965578761356389221256447697747225758389262081251147066778038379642158006969895175559047456682567146075518969444416019000909 : Int) * 130940753959452602476522546459236264111722152382930113244979384944119638443513570715753726688629554597329182854251778852019958509562525843462940118511213608960 * 500000000000000000000 := rfl
  have hBridge111 : (((((2 : Rat) * (q11EdgeS002G002082F00LogY * q11EdgeS002G002082F00LogH0)) + ((2 : Rat) * ((q11EdgeS002G002082F00LogY * q11EdgeS002G002082F00LogP6) / ((1 : Rat) - (q11EdgeS002G002082F00LogY ^ 2))))) + ((q11EdgeS002G002082F00LogUp - q11EdgeS002G002082F00LogDown) / q11EdgeS002G002082F00LogDown)) + ((q11EdgeS002G002082F00LogK : Rat) * L2.hi)) = N3.frac (26589225651837757018210105189362083493819596186640965578761356389221256447697747225758389262081251147066778038379642158006969895175559047456682567146075518969444416019000909) (12487483402199993369724516530917765055820670355122577023027361387645686954833371230674145382750468692524832044053247342302318430858852943750661861277696000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge101 hBridge106).trans (N3.add hInt107 hInt108 hInt109 hInt110)
  have hInt112 : 0 < (12487483402199993369724516530917765055820670355122577023027361387645686954833371230674145382750468692524832044053247342302318430858852943750661861277696000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt113 : (2341157288152 : Int) * 12487483402199993369724516530917765055820670355122577023027361387645686954833371230674145382750468692524832044053247342302318430858852943750661861277696000000000000000000000 ≤ (26589225651826951768389979712290274752388188605385157554681497536221256598870896305336036512951378100706931729493195490546477302877287052174538945863274430115571275650011571 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5979178914078915395166644206823085517618677597594441683315256119902380915152777967061278352304860046594735132742989337363985042574238024412425031112737094093014903444996096 rfl
  have hInt114 : (26589225651826951768389979712290274752388188605385157554681497536221256598870896305336036512951378100706931729493195490546477302877287052174538945863274430115571275650011571 : Int) * 1099511627776 < ((2341157288152 : Int)+1) * 12487483402199993369724516530917765055820670355122577023027361387645686954833371230674145382750468692524832044053247342302318430858852943750661861277696000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6508304488121077974557872324094679538201992757528135339712105267743306039680593263612867030445608645930096911310258004938333388284614919338236830164958905906985096555003903 rfl
  have hBridge115 : (rdn ((((2 : Rat) * (q11EdgeS002G002082F00LogY * q11EdgeS002G002082F00LogH0)) - ((2 : Rat) * ((q11EdgeS002G002082F00LogY * q11EdgeS002G002082F00LogP6) / ((1 : Rat) - (q11EdgeS002G002082F00LogY ^ 2))))) + ((q11EdgeS002G002082F00LogK : Rat) * L2.lo))) = N3.frac (2341157288152) 1099511627776 := root129_rdn_cert (2341157288152 : Int) hInt112 hBridge91 hInt113 hInt114
  have hInt116 : 0 < (12487483402199993369724516530917765055820670355122577023027361387645686954833371230674145382750468692524832044053247342302318430858852943750661861277696000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt117 : ((2341157288154 : Int)-1) * 12487483402199993369724516530917765055820670355122577023027361387645686954833371230674145382750468692524832044053247342302318430858852943750661861277696000000000000000000000 < (26589225651837757018210105189362083493819596186640965578761356389221256447697747225758389262081251147066778038379642158006969895175559047456682567146075518969444416019000909 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5372193330131416525235123007698162379278474052679676738642029443621473449984319347842413800896917882992172372786524323724629056380510503929665608382307863405419199813648383 rfl
  have hInt118 : (26589225651837757018210105189362083493819596186640965578761356389221256447697747225758389262081251147066778038379642158006969895175559047456682567146075518969444416019000909 : Int) * 1099511627776 ≤ (2341157288154 : Int) * 12487483402199993369724516530917765055820670355122577023027361387645686954833371230674145382750468692524832044053247342302318430858852943750661861277696000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 7115290072068576844489393523219602676542196302442900284385331944024213504849051882831731581853550809532659671266723018577689374478342439820996252895388136594580800186351616 rfl
  have hBridge119 : (rup (((((2 : Rat) * (q11EdgeS002G002082F00LogY * q11EdgeS002G002082F00LogH0)) + ((2 : Rat) * ((q11EdgeS002G002082F00LogY * q11EdgeS002G002082F00LogP6) / ((1 : Rat) - (q11EdgeS002G002082F00LogY ^ 2))))) + ((q11EdgeS002G002082F00LogUp - q11EdgeS002G002082F00LogDown) / q11EdgeS002G002082F00LogDown)) + ((q11EdgeS002G002082F00LogK : Rat) * L2.hi))) = N3.frac (2341157288154) 1099511627776 := root129_rup_cert (2341157288154 : Int) hInt116 hBridge111 hInt117 hInt118
  have hBridge120 : q11EdgeS002G002082F00LogPositive.lo = N3.frac (292644661019) (137438953472) := rfl
  have hBridge121 : q11EdgeS002G002082F00LogPositive.hi = N3.frac (1170578644077) (549755813888) := rfl
  have hInt122 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt123 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (2341157288152 : Int) * 137438953472 = (292644661019 : Int) * 1099511627776 := rfl
  have hBridge125 : (rdn ((((2 : Rat) * (q11EdgeS002G002082F00LogY * q11EdgeS002G002082F00LogH0)) - ((2 : Rat) * ((q11EdgeS002G002082F00LogY * q11EdgeS002G002082F00LogP6) / ((1 : Rat) - (q11EdgeS002G002082F00LogY ^ 2))))) + ((q11EdgeS002G002082F00LogK : Rat) * L2.lo))) = q11EdgeS002G002082F00LogPositive.lo := by simpa only [hBridge115, hBridge120] using N3.eq hInt122 hInt123 hInt124
  have hInt126 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt127 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (2341157288154 : Int) * 549755813888 = (1170578644077 : Int) * 1099511627776 := rfl
  have hBridge129 : (rup (((((2 : Rat) * (q11EdgeS002G002082F00LogY * q11EdgeS002G002082F00LogH0)) + ((2 : Rat) * ((q11EdgeS002G002082F00LogY * q11EdgeS002G002082F00LogP6) / ((1 : Rat) - (q11EdgeS002G002082F00LogY ^ 2))))) + ((q11EdgeS002G002082F00LogUp - q11EdgeS002G002082F00LogDown) / q11EdgeS002G002082F00LogDown)) + ((q11EdgeS002G002082F00LogK : Rat) * L2.hi))) = q11EdgeS002G002082F00LogPositive.hi := by simpa only [hBridge119, hBridge121] using N3.eq hInt126 hInt127 hInt128
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge65, abs_of_nonneg hBridge16]
  exact ⟨hBridge125, hBridge129⟩
def q11EdgeS002G002082F00LogValue : QI := ⟨((292644661019 : Rat) / 137438953472), ((1170578644077 : Rat) / 549755813888)⟩
theorem q11EdgeS002G002082F00LogValue_exact : logI q11EdgeS002G002082F00LogArgument = q11EdgeS002G002082F00LogValue := by
  refine q11LogI082_exact q11EdgeS002G002082F00LogArgument q11EdgeS002G002082F00LogK q11EdgeS002G002082F00LogPositive q11EdgeS002G002082F00LogValue q11EdgeS002G002082F00LogK_exact q11EdgeS002G002082F00LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G002082F00LogArgument = N3.frac (339055169720509911038969377321181595511561) (40321816994100708375080764285314025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (40321816994100708375080764285314025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 40321816994100708375080764285314024999999 rfl
  have hInt7 : (0 : Int) * 40321816994100708375080764285314025000000 < (339055169720509911038969377321181595511561 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 339055169720509911038969377321181595511560 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS002G002082F00LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS002G002082F00LogPositive.lo = N3.frac (292644661019) (137438953472) := rfl
  have hBridge10 : q11EdgeS002G002082F00LogPositive.hi = N3.frac (1170578644077) (549755813888) := rfl
  have hBridge11 : q11EdgeS002G002082F00LogValue.lo = N3.frac (292644661019) (137438953472) := rfl
  have hBridge12 : q11EdgeS002G002082F00LogValue.hi = N3.frac (1170578644077) (549755813888) := rfl
  have hInt13 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (292644661019 : Int) * 137438953472 = (292644661019 : Int) * 137438953472 := rfl
  have hBridge16 : q11EdgeS002G002082F00LogPositive.lo = q11EdgeS002G002082F00LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1170578644077 : Int) * 549755813888 = (1170578644077 : Int) * 549755813888 := rfl
  have hBridge20 : q11EdgeS002G002082F00LogPositive.hi = q11EdgeS002G002082F00LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS002G002082F00AtanMagnitude : Rat := ((581560865173137228669 : Rat) / 29019473110000000000)
def q11EdgeS002G002082F00AtanReduced : Rat := ((29019473110000000000 : Rat) / 581560865173137228669)
def q11EdgeS002G002082F00AtanRatio : Rat := ((29019473110000000000 : Rat) / 581560865173137228669)
def q11EdgeS002G002082F00AtanDown : Rat := ((54864847391 : Rat) / 1099511627776)
def q11EdgeS002G002082F00AtanUp : Rat := ((1714526481 : Rat) / 34359738368)
def q11EdgeS002G002082F00AtanIndex : Nat := 0
theorem q11EdgeS002G002082F00AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS002G002082F00AtanArgument = q11EdgeS002G002082F00AtanMagnitude := by
  have hBridge1 : q11EdgeS002G002082F00AtanArgument = N3.frac (581560865173137228669) (29019473110000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (29019473110000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 29019473109999999999 rfl
  have hInt5 : (0 : Int) * 29019473110000000000 ≤ (581560865173137228669 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 581560865173137228669 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS002G002082F00AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS002G002082F00AtanMagnitude = N3.frac (581560865173137228669) (29019473110000000000) := rfl
  have hInt8 : (29019473110000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (29019473110000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (581560865173137228669 : Int) * 29019473110000000000 = (581560865173137228669 : Int) * 29019473110000000000 := rfl
  have hBridge11 : q11EdgeS002G002082F00AtanArgument = q11EdgeS002G002082F00AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS002G002082F00AtanReduced_exact : q11AtanPArg082 q11EdgeS002G002082F00AtanMagnitude = q11EdgeS002G002082F00AtanReduced := by
  have hBridge1 : q11EdgeS002G002082F00AtanMagnitude = N3.frac (581560865173137228669) (29019473110000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (29019473110000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 29019473109999999999 rfl
  have hInt5 : (1 : Int) * 29019473110000000000 < (581560865173137228669 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 552541392063137228668 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS002G002082F00AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (29019473110000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (581560865173137228669 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (581560865173137228669 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 29019473110000000000 * (581560865173137228669 : Int) = (29019473110000000000 : Int) * 1 * (581560865173137228669 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS002G002082F00AtanMagnitude) = N3.frac (29019473110000000000) (581560865173137228669) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS002G002082F00AtanReduced = N3.frac (29019473110000000000) (581560865173137228669) := rfl
  have hInt14 : (581560865173137228669 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (581560865173137228669 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (29019473110000000000 : Int) * 581560865173137228669 = (29019473110000000000 : Int) * 581560865173137228669 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS002G002082F00AtanMagnitude) = q11EdgeS002G002082F00AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS002G002082F00AtanIndex_exact : atIdx q11EdgeS002G002082F00AtanReduced = q11EdgeS002G002082F00AtanIndex := by
  have hBridge1 : q11EdgeS002G002082F00AtanReduced = N3.frac (29019473110000000000) (581560865173137228669) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (581560865173137228669 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 581560865173137228668 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (29019473110000000000 : Int) * 8 < (1 : Int) * 581560865173137228669 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 349405080293137228668 rfl
  have hBridge13 : q11EdgeS002G002082F00AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS002G002082F00AtanIndex]
theorem q11EdgeS002G002082F00AtanRatio_exact : (q11EdgeS002G002082F00AtanReduced - (q11EdgeS002G002082F00AtanIndex : Rat) / 4) / (1 + q11EdgeS002G002082F00AtanReduced * ((q11EdgeS002G002082F00AtanIndex : Rat) / 4)) = q11EdgeS002G002082F00AtanRatio := by
  have hBridge1 : q11EdgeS002G002082F00AtanReduced = N3.frac (29019473110000000000) (581560865173137228669) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS002G002082F00AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS002G002082F00AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS002G002082F00AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS002G002082F00AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (581560865173137228669 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (581560865173137228669 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((29019473110000000000 : Int) * 1 - (0 : Int) * 581560865173137228669) * (581560865173137228669 : Int) = (29019473110000000000 : Int) * 581560865173137228669 * 1 := rfl
  have hBridge16 : (q11EdgeS002G002082F00AtanReduced - ((q11EdgeS002G002082F00AtanIndex : Rat) / (4 : Rat))) = N3.frac (29019473110000000000) (581560865173137228669) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (581560865173137228669 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (29019473110000000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 581560865173137228669 * 1 := rfl
  have hBridge22 : (q11EdgeS002G002082F00AtanReduced * ((q11EdgeS002G002082F00AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS002G002082F00AtanReduced * ((q11EdgeS002G002082F00AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (581560865173137228669 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (581560865173137228669 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (29019473110000000000 : Int) * 1 * (581560865173137228669 : Int) = (29019473110000000000 : Int) * 581560865173137228669 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS002G002082F00AtanReduced - ((q11EdgeS002G002082F00AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS002G002082F00AtanReduced * ((q11EdgeS002G002082F00AtanIndex : Rat) / (4 : Rat))))) = N3.frac (29019473110000000000) (581560865173137228669) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS002G002082F00AtanRatio = N3.frac (29019473110000000000) (581560865173137228669) := rfl
  have hInt35 : (581560865173137228669 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (581560865173137228669 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (29019473110000000000 : Int) * 581560865173137228669 = (29019473110000000000 : Int) * 581560865173137228669 := rfl
  have hBridge38 : ((q11EdgeS002G002082F00AtanReduced - ((q11EdgeS002G002082F00AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS002G002082F00AtanReduced * ((q11EdgeS002G002082F00AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS002G002082F00AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS002G002082F00AtanDown_exact : rdn q11EdgeS002G002082F00AtanRatio = q11EdgeS002G002082F00AtanDown := by
  have hBridge1 : q11EdgeS002G002082F00AtanRatio = N3.frac (29019473110000000000) (581560865173137228669) := rfl
  have hInt2 : 0 < (581560865173137228669 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (54864847391 : Int) * 581560865173137228669 ≤ (29019473110000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 75860259734644947421 rfl
  have hInt4 : (29019473110000000000 : Int) * 1099511627776 < ((54864847391 : Int)+1) * 581560865173137228669 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 505700605438492281247 rfl
  have hBridge5 : (rdn q11EdgeS002G002082F00AtanRatio) = N3.frac (54864847391) 1099511627776 := root129_rdn_cert (54864847391 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS002G002082F00AtanDown = N3.frac (54864847391) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (54864847391 : Int) * 1099511627776 = (54864847391 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS002G002082F00AtanRatio) = q11EdgeS002G002082F00AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS002G002082F00AtanUp_exact : rup q11EdgeS002G002082F00AtanRatio = q11EdgeS002G002082F00AtanUp := by
  have hBridge1 : q11EdgeS002G002082F00AtanRatio = N3.frac (29019473110000000000) (581560865173137228669) := rfl
  have hInt2 : 0 < (581560865173137228669 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((54864847392 : Int)-1) * 581560865173137228669 < (29019473110000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 75860259734644947420 rfl
  have hInt4 : (29019473110000000000 : Int) * 1099511627776 ≤ (54864847392 : Int) * 581560865173137228669 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 505700605438492281248 rfl
  have hBridge5 : (rup q11EdgeS002G002082F00AtanRatio) = N3.frac (54864847392) 1099511627776 := root129_rup_cert (54864847392 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS002G002082F00AtanUp = N3.frac (1714526481) (34359738368) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (54864847392 : Int) * 34359738368 = (1714526481 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS002G002082F00AtanRatio) = q11EdgeS002G002082F00AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS002G002082F00AtanH0 : Rat := ((8940080662968157425050988719173347775736998507203570166452258263205315510390689209628720229630415543126373903915703502694533 : Rat) / (3465 * 2 ^ 400))
def q11EdgeS002G002082F00AtanH1 : Rat := ((2463385864175389970094528943704903848122439753714507272480277545247947974717577462344682991839077947 : Rat) / (3465 * 2 ^ 320))
def q11EdgeS002G002082F00AtanH2 : Rat := ((1222251550673746686822608994430830134580744596664421663597827274461983775493 : Rat) / (3465 * 2 ^ 240))
def q11EdgeS002G002082F00AtanH3 : Rat := ((144409026101507323262923054400082916603850661515455 : Rat) / (693 * 2 ^ 160))
def q11EdgeS002G002082F00AtanH4 : Rat := ((13271092652447781446206007 : Rat) / (99 * 2 ^ 80))
def q11EdgeS002G002082F00AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS002G002082F00AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS002G002082F00AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS002G002082F00AtanP1 : Rat := ((3010151479237719506881 : Rat) / (1 * 2 ^ 80))
def q11EdgeS002G002082F00AtanP2 : Rat := ((9061011927957030891506496217949745806348161 : Rat) / (1 * 2 ^ 160))
def q11EdgeS002G002082F00AtanP3 : Rat := ((27275018458330477273873772609855141778792069497004501552321195841 : Rat) / (1 * 2 ^ 240))
def q11EdgeS002G002082F00AtanP4 : Rat := ((82101937158579589974811518584943795410639527534375678362038835359489792535246748081921 : Rat) / (1 * 2 ^ 320))
def q11EdgeS002G002082F00AtanP5 : Rat := ((247139267586180642317204855841907918296141592099579950949438105749229429416805618213966763076852092711198401 : Rat) / (1 * 2 ^ 400))
def q11EdgeS002G002082F00AtanP6 : Rat := ((743926631902268245253822553420334689953938815883533321628064959626935964332061090128977417308683448404412024417664057232275697281 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS002G002082F00AtanH6_exact : hsum (-q11EdgeS002G002082F00AtanDown ^ 2) 6 0 = q11EdgeS002G002082F00AtanH6 := by
  have hBridge1 : q11EdgeS002G002082F00AtanDown = N3.frac (54864847391) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (54864847391 : Int) * (54864847391 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3010151479237719506881 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G002082F00AtanDown * q11EdgeS002G002082F00AtanDown) = N3.frac (3010151479237719506881) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G002082F00AtanDown ^ 2) = (q11EdgeS002G002082F00AtanDown * q11EdgeS002G002082F00AtanDown) := pow_two q11EdgeS002G002082F00AtanDown
  have hBridge8 : (q11EdgeS002G002082F00AtanDown ^ 2) = N3.frac (3010151479237719506881) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G002082F00AtanDown ^ 2)) = N3.frac (-3010151479237719506881) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (3010151479237719506881) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G002082F00AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS002G002082F00AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS002G002082F00AtanH5_exact : hsum (-q11EdgeS002G002082F00AtanDown ^ 2) 5 1 = q11EdgeS002G002082F00AtanH5 := by
  have hBridge1 : q11EdgeS002G002082F00AtanDown = N3.frac (54864847391) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (54864847391 : Int) * (54864847391 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3010151479237719506881 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G002082F00AtanDown * q11EdgeS002G002082F00AtanDown) = N3.frac (3010151479237719506881) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G002082F00AtanDown ^ 2) = (q11EdgeS002G002082F00AtanDown * q11EdgeS002G002082F00AtanDown) := pow_two q11EdgeS002G002082F00AtanDown
  have hBridge8 : (q11EdgeS002G002082F00AtanDown ^ 2) = N3.frac (3010151479237719506881) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G002082F00AtanDown ^ 2)) = N3.frac (-3010151479237719506881) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (3010151479237719506881) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G002082F00AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G002082F00AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-3010151479237719506881 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS002G002082F00AtanDown ^ 2)) * q11EdgeS002G002082F00AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS002G002082F00AtanDown ^ 2)) * q11EdgeS002G002082F00AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS002G002082F00AtanDown ^ 2)) * q11EdgeS002G002082F00AtanH6)) = q11EdgeS002G002082F00AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G002082F00AtanDown ^ 2) 5 0 q11EdgeS002G002082F00AtanH6 q11EdgeS002G002082F00AtanH5 q11EdgeS002G002082F00AtanH6_exact hBridge33
private theorem root158SharedFracBridge_e70c9354e3d062bb : q11EdgeS002G002082F00AtanH4 = N3.frac (13271092652447781446206007) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS002G002082F00AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G002082F00AtanH4_exact : hsum (-q11EdgeS002G002082F00AtanDown ^ 2) 4 2 = q11EdgeS002G002082F00AtanH4 := by
  have hBridge1 : q11EdgeS002G002082F00AtanDown = N3.frac (54864847391) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (54864847391 : Int) * (54864847391 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3010151479237719506881 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G002082F00AtanDown * q11EdgeS002G002082F00AtanDown) = N3.frac (3010151479237719506881) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G002082F00AtanDown ^ 2) = (q11EdgeS002G002082F00AtanDown * q11EdgeS002G002082F00AtanDown) := pow_two q11EdgeS002G002082F00AtanDown
  have hBridge8 : (q11EdgeS002G002082F00AtanDown ^ 2) = N3.frac (3010151479237719506881) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G002082F00AtanDown ^ 2)) = N3.frac (-3010151479237719506881) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (3010151479237719506881) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G002082F00AtanH4 = N3.frac (13271092652447781446206007) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_e70c9354e3d062bb
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G002082F00AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-3010151479237719506881 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-3010151479237719506881 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS002G002082F00AtanDown ^ 2)) * q11EdgeS002G002082F00AtanH5) = N3.frac (-3010151479237719506881) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-3010151479237719506881 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13271092652447781446206007 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS002G002082F00AtanDown ^ 2)) * q11EdgeS002G002082F00AtanH5)) = N3.frac (13271092652447781446206007) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (13271092652447781446206007 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13271092652447781446206007 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS002G002082F00AtanDown ^ 2)) * q11EdgeS002G002082F00AtanH5)) = q11EdgeS002G002082F00AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G002082F00AtanDown ^ 2) 4 1 q11EdgeS002G002082F00AtanH5 q11EdgeS002G002082F00AtanH4 q11EdgeS002G002082F00AtanH5_exact hBridge33
private theorem root158SharedFracBridge_74dc9bbef0e20df7 : q11EdgeS002G002082F00AtanH3 = N3.frac (144409026101507323262923054400082916603850661515455) (((693 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS002G002082F00AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G002082F00AtanH3_exact : hsum (-q11EdgeS002G002082F00AtanDown ^ 2) 3 3 = q11EdgeS002G002082F00AtanH3 := by
  have hBridge1 : q11EdgeS002G002082F00AtanDown = N3.frac (54864847391) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (54864847391 : Int) * (54864847391 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3010151479237719506881 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G002082F00AtanDown * q11EdgeS002G002082F00AtanDown) = N3.frac (3010151479237719506881) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G002082F00AtanDown ^ 2) = (q11EdgeS002G002082F00AtanDown * q11EdgeS002G002082F00AtanDown) := pow_two q11EdgeS002G002082F00AtanDown
  have hBridge8 : (q11EdgeS002G002082F00AtanDown ^ 2) = N3.frac (3010151479237719506881) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G002082F00AtanDown ^ 2)) = N3.frac (-3010151479237719506881) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (3010151479237719506881) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G002082F00AtanH3 = N3.frac (144409026101507323262923054400082916603850661515455) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_74dc9bbef0e20df7
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G002082F00AtanH4 = N3.frac (13271092652447781446206007) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_e70c9354e3d062bb
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-3010151479237719506881 : Int) * (13271092652447781446206007 : Int) * (((99 * 2 ^ 160 : Nat) : Int) : Int) = (-39947999178866519891677719832728906012380034167 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G002082F00AtanDown ^ 2)) * q11EdgeS002G002082F00AtanH4) = N3.frac (-39947999178866519891677719832728906012380034167) (((99 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 160 : Nat) : Int) + (-39947999178866519891677719832728906012380034167 : Int) * 7) * (((693 * 2 ^ 160 : Nat) : Int) : Int) = (144409026101507323262923054400082916603850661515455 : Int) * 7 * ((99 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS002G002082F00AtanDown ^ 2)) * q11EdgeS002G002082F00AtanH4)) = N3.frac (144409026101507323262923054400082916603850661515455) (((693 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (144409026101507323262923054400082916603850661515455 : Int) * ((693 * 2 ^ 160 : Nat) : Int) = (144409026101507323262923054400082916603850661515455 : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS002G002082F00AtanDown ^ 2)) * q11EdgeS002G002082F00AtanH4)) = q11EdgeS002G002082F00AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G002082F00AtanDown ^ 2) 3 2 q11EdgeS002G002082F00AtanH4 q11EdgeS002G002082F00AtanH3 q11EdgeS002G002082F00AtanH4_exact hBridge33
private theorem root158SharedFracBridge_c9e13255e7863106 : q11EdgeS002G002082F00AtanH2 = N3.frac (1222251550673746686822608994430830134580744596664421663597827274461983775493) (((3465 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS002G002082F00AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G002082F00AtanH2_exact : hsum (-q11EdgeS002G002082F00AtanDown ^ 2) 2 4 = q11EdgeS002G002082F00AtanH2 := by
  have hBridge1 : q11EdgeS002G002082F00AtanDown = N3.frac (54864847391) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (54864847391 : Int) * (54864847391 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3010151479237719506881 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G002082F00AtanDown * q11EdgeS002G002082F00AtanDown) = N3.frac (3010151479237719506881) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G002082F00AtanDown ^ 2) = (q11EdgeS002G002082F00AtanDown * q11EdgeS002G002082F00AtanDown) := pow_two q11EdgeS002G002082F00AtanDown
  have hBridge8 : (q11EdgeS002G002082F00AtanDown ^ 2) = N3.frac (3010151479237719506881) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G002082F00AtanDown ^ 2)) = N3.frac (-3010151479237719506881) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (3010151479237719506881) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G002082F00AtanH2 = N3.frac (1222251550673746686822608994430830134580744596664421663597827274461983775493) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_c9e13255e7863106
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G002082F00AtanH3 = N3.frac (144409026101507323262923054400082916603850661515455) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_74dc9bbef0e20df7
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-3010151479237719506881 : Int) * (144409026101507323262923054400082916603850661515455 : Int) * (((693 * 2 ^ 240 : Nat) : Int) : Int) = (-434693043534730715723234716802479377540348774076454876089164606760345855 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G002082F00AtanDown ^ 2)) * q11EdgeS002G002082F00AtanH3) = N3.frac (-434693043534730715723234716802479377540348774076454876089164606760345855) (((693 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 240 : Nat) : Int) + (-434693043534730715723234716802479377540348774076454876089164606760345855 : Int) * 5) * (((3465 * 2 ^ 240 : Nat) : Int) : Int) = (1222251550673746686822608994430830134580744596664421663597827274461983775493 : Int) * 5 * ((693 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS002G002082F00AtanDown ^ 2)) * q11EdgeS002G002082F00AtanH3)) = N3.frac (1222251550673746686822608994430830134580744596664421663597827274461983775493) (((3465 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (1222251550673746686822608994430830134580744596664421663597827274461983775493 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) = (1222251550673746686822608994430830134580744596664421663597827274461983775493 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS002G002082F00AtanDown ^ 2)) * q11EdgeS002G002082F00AtanH3)) = q11EdgeS002G002082F00AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G002082F00AtanDown ^ 2) 2 3 q11EdgeS002G002082F00AtanH3 q11EdgeS002G002082F00AtanH2 q11EdgeS002G002082F00AtanH3_exact hBridge33
private theorem root158SharedFracBridge_f8ffac5b3d8a4e52 : q11EdgeS002G002082F00AtanH1 = N3.frac (2463385864175389970094528943704903848122439753714507272480277545247947974717577462344682991839077947) (((3465 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS002G002082F00AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G002082F00AtanH1_exact : hsum (-q11EdgeS002G002082F00AtanDown ^ 2) 1 5 = q11EdgeS002G002082F00AtanH1 := by
  have hBridge1 : q11EdgeS002G002082F00AtanDown = N3.frac (54864847391) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (54864847391 : Int) * (54864847391 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3010151479237719506881 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G002082F00AtanDown * q11EdgeS002G002082F00AtanDown) = N3.frac (3010151479237719506881) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G002082F00AtanDown ^ 2) = (q11EdgeS002G002082F00AtanDown * q11EdgeS002G002082F00AtanDown) := pow_two q11EdgeS002G002082F00AtanDown
  have hBridge8 : (q11EdgeS002G002082F00AtanDown ^ 2) = N3.frac (3010151479237719506881) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G002082F00AtanDown ^ 2)) = N3.frac (-3010151479237719506881) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (3010151479237719506881) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G002082F00AtanH1 = N3.frac (2463385864175389970094528943704903848122439753714507272480277545247947974717577462344682991839077947) (((3465 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_f8ffac5b3d8a4e52
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G002082F00AtanH2 = N3.frac (1222251550673746686822608994430830134580744596664421663597827274461983775493) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_c9e13255e7863106
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-3010151479237719506881 : Int) * (1222251550673746686822608994430830134580744596664421663597827274461983775493 : Int) * (((3465 * 2 ^ 320 : Nat) : Int) : Int) = (-3679162313261175071721126920928844243683969607426676808555511786715808559062372931838218572667333 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G002082F00AtanDown ^ 2)) * q11EdgeS002G002082F00AtanH2) = N3.frac (-3679162313261175071721126920928844243683969607426676808555511786715808559062372931838218572667333) (((3465 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) + (-3679162313261175071721126920928844243683969607426676808555511786715808559062372931838218572667333 : Int) * 3) * (((3465 * 2 ^ 320 : Nat) : Int) : Int) = (2463385864175389970094528943704903848122439753714507272480277545247947974717577462344682991839077947 : Int) * 3 * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS002G002082F00AtanDown ^ 2)) * q11EdgeS002G002082F00AtanH2)) = N3.frac (2463385864175389970094528943704903848122439753714507272480277545247947974717577462344682991839077947) (((3465 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (2463385864175389970094528943704903848122439753714507272480277545247947974717577462344682991839077947 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) = (2463385864175389970094528943704903848122439753714507272480277545247947974717577462344682991839077947 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS002G002082F00AtanDown ^ 2)) * q11EdgeS002G002082F00AtanH2)) = q11EdgeS002G002082F00AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G002082F00AtanDown ^ 2) 1 4 q11EdgeS002G002082F00AtanH2 q11EdgeS002G002082F00AtanH1 q11EdgeS002G002082F00AtanH2_exact hBridge33
private theorem root158SharedFracBridge_0e9cb0a221cce419 : q11EdgeS002G002082F00AtanH0 = N3.frac (8940080662968157425050988719173347775736998507203570166452258263205315510390689209628720229630415543126373903915703502694533) (((3465 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS002G002082F00AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G002082F00AtanH0_exact : hsum (-q11EdgeS002G002082F00AtanDown ^ 2) 0 6 = q11EdgeS002G002082F00AtanH0 := by
  have hBridge1 : q11EdgeS002G002082F00AtanDown = N3.frac (54864847391) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (54864847391 : Int) * (54864847391 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3010151479237719506881 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G002082F00AtanDown * q11EdgeS002G002082F00AtanDown) = N3.frac (3010151479237719506881) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G002082F00AtanDown ^ 2) = (q11EdgeS002G002082F00AtanDown * q11EdgeS002G002082F00AtanDown) := pow_two q11EdgeS002G002082F00AtanDown
  have hBridge8 : (q11EdgeS002G002082F00AtanDown ^ 2) = N3.frac (3010151479237719506881) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G002082F00AtanDown ^ 2)) = N3.frac (-3010151479237719506881) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (3010151479237719506881) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G002082F00AtanH0 = N3.frac (8940080662968157425050988719173347775736998507203570166452258263205315510390689209628720229630415543126373903915703502694533) (((3465 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_0e9cb0a221cce419
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G002082F00AtanH1 = N3.frac (2463385864175389970094528943704903848122439753714507272480277545247947974717577462344682991839077947) (((3465 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_f8ffac5b3d8a4e52
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-3010151479237719506881 : Int) * (2463385864175389970094528943704903848122439753714507272480277545247947974717577462344682991839077947 : Int) * (((3465 * 2 ^ 400 : Nat) : Int) : Int) = (-7415164602980838106771211817088368815432064949689305505976407208028499897665529763000919485262042799030586969866561853307 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G002082F00AtanDown ^ 2)) * q11EdgeS002G002082F00AtanH1) = N3.frac (-7415164602980838106771211817088368815432064949689305505976407208028499897665529763000919485262042799030586969866561853307) (((3465 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) + (-7415164602980838106771211817088368815432064949689305505976407208028499897665529763000919485262042799030586969866561853307 : Int) * 1) * (((3465 * 2 ^ 400 : Nat) : Int) : Int) = (8940080662968157425050988719173347775736998507203570166452258263205315510390689209628720229630415543126373903915703502694533 : Int) * 1 * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS002G002082F00AtanDown ^ 2)) * q11EdgeS002G002082F00AtanH1)) = N3.frac (8940080662968157425050988719173347775736998507203570166452258263205315510390689209628720229630415543126373903915703502694533) (((3465 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (8940080662968157425050988719173347775736998507203570166452258263205315510390689209628720229630415543126373903915703502694533 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) = (8940080662968157425050988719173347775736998507203570166452258263205315510390689209628720229630415543126373903915703502694533 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS002G002082F00AtanDown ^ 2)) * q11EdgeS002G002082F00AtanH1)) = q11EdgeS002G002082F00AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G002082F00AtanDown ^ 2) 0 5 q11EdgeS002G002082F00AtanH1 q11EdgeS002G002082F00AtanH0 q11EdgeS002G002082F00AtanH1_exact hBridge33
theorem q11EdgeS002G002082F00AtanP0_exact : (q11EdgeS002G002082F00AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS002G002082F00AtanP0 := by
  have hBridge1 : q11EdgeS002G002082F00AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS002G002082F00AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_f2f1a9b80800f469 : q11EdgeS002G002082F00AtanP1 = N3.frac (3010151479237719506881) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS002G002082F00AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G002082F00AtanP1_exact : (q11EdgeS002G002082F00AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS002G002082F00AtanP1 := by
  have hBridge1 : q11EdgeS002G002082F00AtanP1 = N3.frac (3010151479237719506881) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_f2f1a9b80800f469
  have hBridge2 : q11EdgeS002G002082F00AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS002G002082F00AtanDown = N3.frac (54864847391) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (54864847391 : Int) * (54864847391 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3010151479237719506881 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G002082F00AtanDown * q11EdgeS002G002082F00AtanDown) = N3.frac (3010151479237719506881) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G002082F00AtanDown ^ 2) = (q11EdgeS002G002082F00AtanDown * q11EdgeS002G002082F00AtanDown) := pow_two q11EdgeS002G002082F00AtanDown
  have hBridge10 : (q11EdgeS002G002082F00AtanDown ^ 2) = N3.frac (3010151479237719506881) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (3010151479237719506881 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3010151479237719506881 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G002082F00AtanP0 * (q11EdgeS002G002082F00AtanDown ^ 2)) = N3.frac (3010151479237719506881) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (3010151479237719506881 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (3010151479237719506881 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G002082F00AtanP0 * (q11EdgeS002G002082F00AtanDown ^ 2)) = q11EdgeS002G002082F00AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G002082F00AtanDown ^ 2) 0 q11EdgeS002G002082F00AtanP0 q11EdgeS002G002082F00AtanP1 q11EdgeS002G002082F00AtanP0_exact hBridge19
private theorem root158SharedFracBridge_9471ecf0be4877bf : q11EdgeS002G002082F00AtanP2 = N3.frac (9061011927957030891506496217949745806348161) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS002G002082F00AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G002082F00AtanP2_exact : (q11EdgeS002G002082F00AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS002G002082F00AtanP2 := by
  have hBridge1 : q11EdgeS002G002082F00AtanP2 = N3.frac (9061011927957030891506496217949745806348161) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_9471ecf0be4877bf
  have hBridge2 : q11EdgeS002G002082F00AtanP1 = N3.frac (3010151479237719506881) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_f2f1a9b80800f469
  have hBridge3 : q11EdgeS002G002082F00AtanDown = N3.frac (54864847391) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (54864847391 : Int) * (54864847391 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3010151479237719506881 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G002082F00AtanDown * q11EdgeS002G002082F00AtanDown) = N3.frac (3010151479237719506881) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G002082F00AtanDown ^ 2) = (q11EdgeS002G002082F00AtanDown * q11EdgeS002G002082F00AtanDown) := pow_two q11EdgeS002G002082F00AtanDown
  have hBridge10 : (q11EdgeS002G002082F00AtanDown ^ 2) = N3.frac (3010151479237719506881) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (3010151479237719506881 : Int) * (3010151479237719506881 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (9061011927957030891506496217949745806348161 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G002082F00AtanP1 * (q11EdgeS002G002082F00AtanDown ^ 2)) = N3.frac (9061011927957030891506496217949745806348161) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (9061011927957030891506496217949745806348161 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (9061011927957030891506496217949745806348161 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G002082F00AtanP1 * (q11EdgeS002G002082F00AtanDown ^ 2)) = q11EdgeS002G002082F00AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G002082F00AtanDown ^ 2) 1 q11EdgeS002G002082F00AtanP1 q11EdgeS002G002082F00AtanP2 q11EdgeS002G002082F00AtanP1_exact hBridge19
private theorem root158SharedFracBridge_8b15caadece4d460 : q11EdgeS002G002082F00AtanP3 = N3.frac (27275018458330477273873772609855141778792069497004501552321195841) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS002G002082F00AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G002082F00AtanP3_exact : (q11EdgeS002G002082F00AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS002G002082F00AtanP3 := by
  have hBridge1 : q11EdgeS002G002082F00AtanP3 = N3.frac (27275018458330477273873772609855141778792069497004501552321195841) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_8b15caadece4d460
  have hBridge2 : q11EdgeS002G002082F00AtanP2 = N3.frac (9061011927957030891506496217949745806348161) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_9471ecf0be4877bf
  have hBridge3 : q11EdgeS002G002082F00AtanDown = N3.frac (54864847391) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (54864847391 : Int) * (54864847391 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3010151479237719506881 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G002082F00AtanDown * q11EdgeS002G002082F00AtanDown) = N3.frac (3010151479237719506881) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G002082F00AtanDown ^ 2) = (q11EdgeS002G002082F00AtanDown * q11EdgeS002G002082F00AtanDown) := pow_two q11EdgeS002G002082F00AtanDown
  have hBridge10 : (q11EdgeS002G002082F00AtanDown ^ 2) = N3.frac (3010151479237719506881) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (9061011927957030891506496217949745806348161 : Int) * (3010151479237719506881 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (27275018458330477273873772609855141778792069497004501552321195841 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G002082F00AtanP2 * (q11EdgeS002G002082F00AtanDown ^ 2)) = N3.frac (27275018458330477273873772609855141778792069497004501552321195841) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (27275018458330477273873772609855141778792069497004501552321195841 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (27275018458330477273873772609855141778792069497004501552321195841 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G002082F00AtanP2 * (q11EdgeS002G002082F00AtanDown ^ 2)) = q11EdgeS002G002082F00AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G002082F00AtanDown ^ 2) 2 q11EdgeS002G002082F00AtanP2 q11EdgeS002G002082F00AtanP3 q11EdgeS002G002082F00AtanP2_exact hBridge19
private theorem root158SharedFracBridge_384d18c360ed9264 : q11EdgeS002G002082F00AtanP4 = N3.frac (82101937158579589974811518584943795410639527534375678362038835359489792535246748081921) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS002G002082F00AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G002082F00AtanP4_exact : (q11EdgeS002G002082F00AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS002G002082F00AtanP4 := by
  have hBridge1 : q11EdgeS002G002082F00AtanP4 = N3.frac (82101937158579589974811518584943795410639527534375678362038835359489792535246748081921) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_384d18c360ed9264
  have hBridge2 : q11EdgeS002G002082F00AtanP3 = N3.frac (27275018458330477273873772609855141778792069497004501552321195841) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_8b15caadece4d460
  have hBridge3 : q11EdgeS002G002082F00AtanDown = N3.frac (54864847391) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (54864847391 : Int) * (54864847391 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3010151479237719506881 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G002082F00AtanDown * q11EdgeS002G002082F00AtanDown) = N3.frac (3010151479237719506881) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G002082F00AtanDown ^ 2) = (q11EdgeS002G002082F00AtanDown * q11EdgeS002G002082F00AtanDown) := pow_two q11EdgeS002G002082F00AtanDown
  have hBridge10 : (q11EdgeS002G002082F00AtanDown ^ 2) = N3.frac (3010151479237719506881) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (27275018458330477273873772609855141778792069497004501552321195841 : Int) * (3010151479237719506881 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (82101937158579589974811518584943795410639527534375678362038835359489792535246748081921 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G002082F00AtanP3 * (q11EdgeS002G002082F00AtanDown ^ 2)) = N3.frac (82101937158579589974811518584943795410639527534375678362038835359489792535246748081921) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (82101937158579589974811518584943795410639527534375678362038835359489792535246748081921 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (82101937158579589974811518584943795410639527534375678362038835359489792535246748081921 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G002082F00AtanP3 * (q11EdgeS002G002082F00AtanDown ^ 2)) = q11EdgeS002G002082F00AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G002082F00AtanDown ^ 2) 3 q11EdgeS002G002082F00AtanP3 q11EdgeS002G002082F00AtanP4 q11EdgeS002G002082F00AtanP3_exact hBridge19
private theorem root158SharedFracBridge_6a960a47c4046192 : q11EdgeS002G002082F00AtanP5 = N3.frac (247139267586180642317204855841907918296141592099579950949438105749229429416805618213966763076852092711198401) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS002G002082F00AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G002082F00AtanP5_exact : (q11EdgeS002G002082F00AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS002G002082F00AtanP5 := by
  have hBridge1 : q11EdgeS002G002082F00AtanP5 = N3.frac (247139267586180642317204855841907918296141592099579950949438105749229429416805618213966763076852092711198401) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_6a960a47c4046192
  have hBridge2 : q11EdgeS002G002082F00AtanP4 = N3.frac (82101937158579589974811518584943795410639527534375678362038835359489792535246748081921) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_384d18c360ed9264
  have hBridge3 : q11EdgeS002G002082F00AtanDown = N3.frac (54864847391) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (54864847391 : Int) * (54864847391 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3010151479237719506881 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G002082F00AtanDown * q11EdgeS002G002082F00AtanDown) = N3.frac (3010151479237719506881) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G002082F00AtanDown ^ 2) = (q11EdgeS002G002082F00AtanDown * q11EdgeS002G002082F00AtanDown) := pow_two q11EdgeS002G002082F00AtanDown
  have hBridge10 : (q11EdgeS002G002082F00AtanDown ^ 2) = N3.frac (3010151479237719506881) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (82101937158579589974811518584943795410639527534375678362038835359489792535246748081921 : Int) * (3010151479237719506881 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (247139267586180642317204855841907918296141592099579950949438105749229429416805618213966763076852092711198401 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G002082F00AtanP4 * (q11EdgeS002G002082F00AtanDown ^ 2)) = N3.frac (247139267586180642317204855841907918296141592099579950949438105749229429416805618213966763076852092711198401) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (247139267586180642317204855841907918296141592099579950949438105749229429416805618213966763076852092711198401 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (247139267586180642317204855841907918296141592099579950949438105749229429416805618213966763076852092711198401 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G002082F00AtanP4 * (q11EdgeS002G002082F00AtanDown ^ 2)) = q11EdgeS002G002082F00AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G002082F00AtanDown ^ 2) 4 q11EdgeS002G002082F00AtanP4 q11EdgeS002G002082F00AtanP5 q11EdgeS002G002082F00AtanP4_exact hBridge19
private theorem root158SharedFracBridge_7b73559cae6d3798 : q11EdgeS002G002082F00AtanP6 = N3.frac (743926631902268245253822553420334689953938815883533321628064959626935964332061090128977417308683448404412024417664057232275697281) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS002G002082F00AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G002082F00AtanP6_exact : (q11EdgeS002G002082F00AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS002G002082F00AtanP6 := by
  have hBridge1 : q11EdgeS002G002082F00AtanP6 = N3.frac (743926631902268245253822553420334689953938815883533321628064959626935964332061090128977417308683448404412024417664057232275697281) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_7b73559cae6d3798
  have hBridge2 : q11EdgeS002G002082F00AtanP5 = N3.frac (247139267586180642317204855841907918296141592099579950949438105749229429416805618213966763076852092711198401) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_6a960a47c4046192
  have hBridge3 : q11EdgeS002G002082F00AtanDown = N3.frac (54864847391) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (54864847391 : Int) * (54864847391 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3010151479237719506881 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G002082F00AtanDown * q11EdgeS002G002082F00AtanDown) = N3.frac (3010151479237719506881) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G002082F00AtanDown ^ 2) = (q11EdgeS002G002082F00AtanDown * q11EdgeS002G002082F00AtanDown) := pow_two q11EdgeS002G002082F00AtanDown
  have hBridge10 : (q11EdgeS002G002082F00AtanDown ^ 2) = N3.frac (3010151479237719506881) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (247139267586180642317204855841907918296141592099579950949438105749229429416805618213966763076852092711198401 : Int) * (3010151479237719506881 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (743926631902268245253822553420334689953938815883533321628064959626935964332061090128977417308683448404412024417664057232275697281 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G002082F00AtanP5 * (q11EdgeS002G002082F00AtanDown ^ 2)) = N3.frac (743926631902268245253822553420334689953938815883533321628064959626935964332061090128977417308683448404412024417664057232275697281) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (743926631902268245253822553420334689953938815883533321628064959626935964332061090128977417308683448404412024417664057232275697281 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (743926631902268245253822553420334689953938815883533321628064959626935964332061090128977417308683448404412024417664057232275697281 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G002082F00AtanP5 * (q11EdgeS002G002082F00AtanDown ^ 2)) = q11EdgeS002G002082F00AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G002082F00AtanDown ^ 2) 5 q11EdgeS002G002082F00AtanP5 q11EdgeS002G002082F00AtanP6 q11EdgeS002G002082F00AtanP5_exact hBridge19
def q11EdgeS002G002082F00AtanSeries : QI := ⟨((7708655158636158959057052705739583047561167649568273198507561652619586407885021695067060441110168648780646855310514230681142871533398588306157984677629108387049 : Rat) / (45045 * 2 ^ 520)), ((7708655158776778405356905002672921661769798583718931136274352171023063603571975015927473357203587979012158428308247232134825656232017765520674604243288951390999 : Rat) / (45045 * 2 ^ 520))⟩
def q11EdgeS002G002082F00AtanShifted : QI := ⟨((7708655158636158959057052705739583047561167649568273198507561652619586407885021695067060441110168648780646855310514230681142871533398588306157984677629108387049 : Rat) / (45045 * 2 ^ 520)), ((7708655158776778405356905002672921661769798583718931136274352171023063603571975015927473357203587979012158428308247232134825656232017765520674604243288951390999 : Rat) / (45045 * 2 ^ 520))⟩
def q11EdgeS002G002082F00AtanPositive : QI := ⟨((4485243666912940251981286058743533303488971154008787290332089237951423615400157970141024447344779640497451361974086777326739872781124547027880055309661721903056896818743655557 : Rat) / (859165191650390625 * 2 ^ 520)), ((4485243666915622355082499787141566386465065022987043732048217488095254204238780775491479634147334493410376382583593785927471981194156932192908093705338867547345789426641093499 : Rat) / (859165191650390625 * 2 ^ 520))⟩
def q11EdgeS002G002082F00AtanValue : QI := ⟨((52259045237 : Rat) / 34359738368), ((836144723793 : Rat) / 549755813888)⟩
private theorem root158SharedFracBridge_62c8017c6f92d13e : q11EdgeS002G002082F00AtanSeries.lo = N3.frac (7708655158636158959057052705739583047561167649568273198507561652619586407885021695067060441110168648780646855310514230681142871533398588306157984677629108387049) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G002082F00AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_a635e99c96f96fd2 : q11EdgeS002G002082F00AtanSeries.hi = N3.frac (7708655158776778405356905002672921661769798583718931136274352171023063603571975015927473357203587979012158428308247232134825656232017765520674604243288951390999) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G002082F00AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G002082F00AtanSeries_exact : atser q11EdgeS002G002082F00AtanRatio = q11EdgeS002G002082F00AtanSeries := by
  refine q11Atser082_exact q11EdgeS002G002082F00AtanRatio q11EdgeS002G002082F00AtanDown q11EdgeS002G002082F00AtanUp q11EdgeS002G002082F00AtanH0 q11EdgeS002G002082F00AtanP6 q11EdgeS002G002082F00AtanSeries
    q11EdgeS002G002082F00AtanDown_exact q11EdgeS002G002082F00AtanUp_exact q11EdgeS002G002082F00AtanH0_exact q11EdgeS002G002082F00AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G002082F00AtanDown = N3.frac (54864847391) (1099511627776) := rfl
  have hBridge5 : q11EdgeS002G002082F00AtanUp = N3.frac (1714526481) (34359738368) := rfl
  have hBridge6 : q11EdgeS002G002082F00AtanH0 = N3.frac (8940080662968157425050988719173347775736998507203570166452258263205315510390689209628720229630415543126373903915703502694533) (((3465 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_0e9cb0a221cce419
  have hBridge7 : q11EdgeS002G002082F00AtanP6 = N3.frac (743926631902268245253822553420334689953938815883533321628064959626935964332061090128977417308683448404412024417664057232275697281) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_7b73559cae6d3798
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt10 : (0 : Int) * 1099511627776 ≤ (54864847391 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 54864847391 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS002G002082F00AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt14 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt15 : (54864847391 : Int) * (8940080662968157425050988719173347775736998507203570166452258263205315510390689209628720229630415543126373903915703502694533 : Int) * (((3465 * 2 ^ 440 : Nat) : Int) : Int) = (490496161236978062217886016471108281390379715650118691352763617498078345977590438273590143169307225105542883265539970003739710335013403 : Int) * 1099511627776 * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS002G002082F00AtanDown * q11EdgeS002G002082F00AtanH0) = N3.frac (490496161236978062217886016471108281390379715650118691352763617498078345977590438273590143169307225105542883265539970003739710335013403) (((3465 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (54864847391 : Int) * (743926631902268245253822553420334689953938815883533321628064959626935964332061090128977417308683448404412024417664057232275697281 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (40815421129418579302596334452800607840466153952801302520987103672566417976007950958415442507526239335835688170760504144754695970960178643871 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS002G002082F00AtanDown * q11EdgeS002G002082F00AtanP6) = N3.frac (40815421129418579302596334452800607840466153952801302520987103672566417976007950958415442507526239335835688170760504144754695970960178643871) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (40815421129418579302596334452800607840466153952801302520987103672566417976007950958415442507526239335835688170760504144754695970960178643871 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (40815421129418579302596334452800607840466153952801302520987103672566417976007950958415442507526239335835688170760504144754695970960178643871 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS002G002082F00AtanDown * q11EdgeS002G002082F00AtanP6) / (13 : Rat)) = N3.frac (40815421129418579302596334452800607840466153952801302520987103672566417976007950958415442507526239335835688170760504144754695970960178643871) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt30 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : ((490496161236978062217886016471108281390379715650118691352763617498078345977590438273590143169307225105542883265539970003739710335013403 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (40815421129418579302596334452800607840466153952801302520987103672566417976007950958415442507526239335835688170760504144754695970960178643871 : Int) * ((3465 * 2 ^ 440 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (7708655158636158959057052705739583047561167649568273198507561652619586407885021695067060441110168648780646855310514230681142871533398588306157984677629108387049 : Int) * ((3465 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS002G002082F00AtanDown * q11EdgeS002G002082F00AtanH0) - ((q11EdgeS002G002082F00AtanDown * q11EdgeS002G002082F00AtanP6) / (13 : Rat))) = N3.frac (7708655158636158959057052705739583047561167649568273198507561652619586407885021695067060441110168648780646855310514230681142871533398588306157984677629108387049) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt35 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt37 : ((490496161236978062217886016471108281390379715650118691352763617498078345977590438273590143169307225105542883265539970003739710335013403 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (40815421129418579302596334452800607840466153952801302520987103672566417976007950958415442507526239335835688170760504144754695970960178643871 : Int) * ((3465 * 2 ^ 440 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (7708655158636159241907921132610337614553765407476485532938008545532612878325650145952337014845268790599663432467352828022461894903692311456201063431667110413079 : Int) * ((3465 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS002G002082F00AtanDown * q11EdgeS002G002082F00AtanH0) + ((q11EdgeS002G002082F00AtanDown * q11EdgeS002G002082F00AtanP6) / (13 : Rat))) = N3.frac (7708655158636159241907921132610337614553765407476485532938008545532612878325650145952337014845268790599663432467352828022461894903692311456201063431667110413079) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((1714526481 : Int) * 1099511627776 - (54864847391 : Int) * 34359738368) * (1099511627776 : Int) = (1 : Int) * 34359738368 * 1099511627776 := rfl
  have hBridge43 : (q11EdgeS002G002082F00AtanUp - q11EdgeS002G002082F00AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt47 : ((7708655158636159241907921132610337614553765407476485532938008545532612878325650145952337014845268790599663432467352828022461894903692311456201063431667110413079 : Int) * 1099511627776 + (1 : Int) * ((45045 * 2 ^ 520 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (7708655158776778405356905002672921661769798583718931136274352171023063603571975015927473357203587979012158428308247232134825656232017765520674604243288951390999 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS002G002082F00AtanDown * q11EdgeS002G002082F00AtanH0) + ((q11EdgeS002G002082F00AtanDown * q11EdgeS002G002082F00AtanP6) / (13 : Rat))) + (q11EdgeS002G002082F00AtanUp - q11EdgeS002G002082F00AtanDown)) = N3.frac (7708655158776778405356905002672921661769798583718931136274352171023063603571975015927473357203587979012158428308247232134825656232017765520674604243288951390999) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS002G002082F00AtanSeries.lo = N3.frac (7708655158636158959057052705739583047561167649568273198507561652619586407885021695067060441110168648780646855310514230681142871533398588306157984677629108387049) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_62c8017c6f92d13e
  have hBridge52 : q11EdgeS002G002082F00AtanSeries.hi = N3.frac (7708655158776778405356905002672921661769798583718931136274352171023063603571975015927473357203587979012158428308247232134825656232017765520674604243288951390999) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_a635e99c96f96fd2
  have hInt53 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt54 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt55 : (7708655158636158959057052705739583047561167649568273198507561652619586407885021695067060441110168648780646855310514230681142871533398588306157984677629108387049 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (7708655158636158959057052705739583047561167649568273198507561652619586407885021695067060441110168648780646855310514230681142871533398588306157984677629108387049 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS002G002082F00AtanDown * q11EdgeS002G002082F00AtanH0) - ((q11EdgeS002G002082F00AtanDown * q11EdgeS002G002082F00AtanP6) / (13 : Rat))) = q11EdgeS002G002082F00AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt58 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt59 : (7708655158776778405356905002672921661769798583718931136274352171023063603571975015927473357203587979012158428308247232134825656232017765520674604243288951390999 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (7708655158776778405356905002672921661769798583718931136274352171023063603571975015927473357203587979012158428308247232134825656232017765520674604243288951390999 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS002G002082F00AtanDown * q11EdgeS002G002082F00AtanH0) + ((q11EdgeS002G002082F00AtanDown * q11EdgeS002G002082F00AtanP6) / (13 : Rat))) + (q11EdgeS002G002082F00AtanUp - q11EdgeS002G002082F00AtanDown)) = q11EdgeS002G002082F00AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_3de878855f7c29ac : q11EdgeS002G002082F00AtanShifted.lo = N3.frac (7708655158636158959057052705739583047561167649568273198507561652619586407885021695067060441110168648780646855310514230681142871533398588306157984677629108387049) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G002082F00AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_6b38988d99837927 : q11EdgeS002G002082F00AtanShifted.hi = N3.frac (7708655158776778405356905002672921661769798583718931136274352171023063603571975015927473357203587979012158428308247232134825656232017765520674604243288951390999) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G002082F00AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G002082F00AtanShifted_exact : atanS q11EdgeS002G002082F00AtanReduced = q11EdgeS002G002082F00AtanShifted := by
  refine q11AtanS082_exact q11EdgeS002G002082F00AtanReduced q11EdgeS002G002082F00AtanRatio q11EdgeS002G002082F00AtanIndex q11EdgeS002G002082F00AtanSeries q11EdgeS002G002082F00AtanShifted
    q11EdgeS002G002082F00AtanIndex_exact q11EdgeS002G002082F00AtanRatio_exact q11EdgeS002G002082F00AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G002082F00AtanSeries.lo = N3.frac (7708655158636158959057052705739583047561167649568273198507561652619586407885021695067060441110168648780646855310514230681142871533398588306157984677629108387049) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_62c8017c6f92d13e
  have hBridge5 : q11EdgeS002G002082F00AtanSeries.hi = N3.frac (7708655158776778405356905002672921661769798583718931136274352171023063603571975015927473357203587979012158428308247232134825656232017765520674604243288951390999) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_a635e99c96f96fd2
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt8 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt9 : ((0 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) + (7708655158636158959057052705739583047561167649568273198507561652619586407885021695067060441110168648780646855310514230681142871533398588306157984677629108387049 : Int) * 1) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (7708655158636158959057052705739583047561167649568273198507561652619586407885021695067060441110168648780646855310514230681142871533398588306157984677629108387049 : Int) * 1 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS002G002082F00AtanSeries.lo) = N3.frac (7708655158636158959057052705739583047561167649568273198507561652619586407885021695067060441110168648780646855310514230681142871533398588306157984677629108387049) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt13 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt14 : ((0 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) + (7708655158776778405356905002672921661769798583718931136274352171023063603571975015927473357203587979012158428308247232134825656232017765520674604243288951390999 : Int) * 1) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (7708655158776778405356905002672921661769798583718931136274352171023063603571975015927473357203587979012158428308247232134825656232017765520674604243288951390999 : Int) * 1 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS002G002082F00AtanSeries.hi) = N3.frac (7708655158776778405356905002672921661769798583718931136274352171023063603571975015927473357203587979012158428308247232134825656232017765520674604243288951390999) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS002G002082F00AtanShifted.lo = N3.frac (7708655158636158959057052705739583047561167649568273198507561652619586407885021695067060441110168648780646855310514230681142871533398588306157984677629108387049) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_3de878855f7c29ac
  have hBridge17 : q11EdgeS002G002082F00AtanShifted.hi = N3.frac (7708655158776778405356905002672921661769798583718931136274352171023063603571975015927473357203587979012158428308247232134825656232017765520674604243288951390999) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_6b38988d99837927
  have hInt18 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt19 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt20 : (7708655158636158959057052705739583047561167649568273198507561652619586407885021695067060441110168648780646855310514230681142871533398588306157984677629108387049 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (7708655158636158959057052705739583047561167649568273198507561652619586407885021695067060441110168648780646855310514230681142871533398588306157984677629108387049 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS002G002082F00AtanSeries.lo) = q11EdgeS002G002082F00AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt23 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt24 : (7708655158776778405356905002672921661769798583718931136274352171023063603571975015927473357203587979012158428308247232134825656232017765520674604243288951390999 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (7708655158776778405356905002672921661769798583718931136274352171023063603571975015927473357203587979012158428308247232134825656232017765520674604243288951390999 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS002G002082F00AtanSeries.hi) = q11EdgeS002G002082F00AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS002G002082F00AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_c1bbe127d6c3533d : q11EdgeS002G002082F00AtanPositive.lo = N3.frac (4485243666912940251981286058743533303488971154008787290332089237951423615400157970141024447344779640497451361974086777326739872781124547027880055309661721903056896818743655557) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G002082F00AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_7ac0535c0ba73aa4 : q11EdgeS002G002082F00AtanPositive.hi = N3.frac (4485243666915622355082499787141566386465065022987043732048217488095254204238780775491479634147334493410376382583593785927471981194156932192908093705338867547345789426641093499) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G002082F00AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G002082F00AtanPositive_exact : atanP q11EdgeS002G002082F00AtanMagnitude = q11EdgeS002G002082F00AtanPositive := by
  refine q11AtanP082_exact q11EdgeS002G002082F00AtanMagnitude q11EdgeS002G002082F00AtanReduced q11EdgeS002G002082F00AtanShifted q11EdgeS002G002082F00AtanPositive
    q11EdgeS002G002082F00AtanReduced_exact q11EdgeS002G002082F00AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G002082F00AtanMagnitude = N3.frac (581560865173137228669) (29019473110000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (29019473110000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 29019473109999999999 rfl
  have hInt7 : (1 : Int) * 29019473110000000000 < (581560865173137228669 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 552541392063137228668 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS002G002082F00AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS002G002082F00AtanShifted.lo = N3.frac (7708655158636158959057052705739583047561167649568273198507561652619586407885021695067060441110168648780646855310514230681142871533398588306157984677629108387049) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_3de878855f7c29ac
  have hBridge24 : q11EdgeS002G002082F00AtanShifted.hi = N3.frac (7708655158776778405356905002672921661769798583718931136274352171023063603571975015927473357203587979012158428308247232134825656232017765520674604243288951390999) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_6b38988d99837927
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt33 : ((157079632679489661923 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) - (7708655158776778405356905002672921661769798583718931136274352171023063603571975015927473357203587979012158428308247232134825656232017765520674604243288951390999 : Int) * 100000000000000000000) * (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) = (4485243666912940251981286058743533303488971154008787290332089237951423615400157970141024447344779640497451361974086777326739872781124547027880055309661721903056896818743655557 : Int) * 100000000000000000000 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS002G002082F00AtanShifted.hi) = N3.frac (4485243666912940251981286058743533303488971154008787290332089237951423615400157970141024447344779640497451361974086777326739872781124547027880055309661721903056896818743655557) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt42 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt43 : ((314159265358979323847 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) - (7708655158636158959057052705739583047561167649568273198507561652619586407885021695067060441110168648780646855310514230681142871533398588306157984677629108387049 : Int) * 200000000000000000000) * (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) = (4485243666915622355082499787141566386465065022987043732048217488095254204238780775491479634147334493410376382583593785927471981194156932192908093705338867547345789426641093499 : Int) * 200000000000000000000 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS002G002082F00AtanShifted.lo) = N3.frac (4485243666915622355082499787141566386465065022987043732048217488095254204238780775491479634147334493410376382583593785927471981194156932192908093705338867547345789426641093499) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS002G002082F00AtanPositive.lo = N3.frac (4485243666912940251981286058743533303488971154008787290332089237951423615400157970141024447344779640497451361974086777326739872781124547027880055309661721903056896818743655557) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_c1bbe127d6c3533d
  have hBridge46 : q11EdgeS002G002082F00AtanPositive.hi = N3.frac (4485243666915622355082499787141566386465065022987043732048217488095254204238780775491479634147334493410376382583593785927471981194156932192908093705338867547345789426641093499) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_7ac0535c0ba73aa4
  have hInt47 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt48 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt49 : (4485243666912940251981286058743533303488971154008787290332089237951423615400157970141024447344779640497451361974086777326739872781124547027880055309661721903056896818743655557 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) = (4485243666912940251981286058743533303488971154008787290332089237951423615400157970141024447344779640497451361974086777326739872781124547027880055309661721903056896818743655557 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS002G002082F00AtanShifted.hi) = q11EdgeS002G002082F00AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt52 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt53 : (4485243666915622355082499787141566386465065022987043732048217488095254204238780775491479634147334493410376382583593785927471981194156932192908093705338867547345789426641093499 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) = (4485243666915622355082499787141566386465065022987043732048217488095254204238780775491479634147334493410376382583593785927471981194156932192908093705338867547345789426641093499 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS002G002082F00AtanShifted.lo) = q11EdgeS002G002082F00AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS002G002082F00AtanValue_exact : atanI q11EdgeS002G002082F00AtanArgument = q11EdgeS002G002082F00AtanValue := by
  refine q11AtanI082_exact q11EdgeS002G002082F00AtanArgument q11EdgeS002G002082F00AtanMagnitude q11EdgeS002G002082F00AtanPositive q11EdgeS002G002082F00AtanValue
    q11EdgeS002G002082F00AtanMagnitude_exact q11EdgeS002G002082F00AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G002082F00AtanArgument = N3.frac (581560865173137228669) (29019473110000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (29019473110000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 29019473109999999999 rfl
  have hInt7 : (0 : Int) * 29019473110000000000 ≤ (581560865173137228669 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 581560865173137228669 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS002G002082F00AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS002G002082F00AtanPositive.lo = N3.frac (4485243666912940251981286058743533303488971154008787290332089237951423615400157970141024447344779640497451361974086777326739872781124547027880055309661721903056896818743655557) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_c1bbe127d6c3533d
  have hBridge10 : q11EdgeS002G002082F00AtanPositive.hi = N3.frac (4485243666915622355082499787141566386465065022987043732048217488095254204238780775491479634147334493410376382583593785927471981194156932192908093705338867547345789426641093499) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_7ac0535c0ba73aa4
  have hInt11 : 0 < ((859165191650390625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt12 : (1672289447584 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) ≤ (4485243666912940251981286058743533303488971154008787290332089237951423615400157970141024447344779640497451361974086777326739872781124547027880055309661721903056896818743655557 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 413592977226359167922795040814923415127080630483227233145466339625174983326504957960777583120295806901389306676040178285361340114542531586531660203754665920112748749737951232 rfl
  have hInt13 : (4485243666912940251981286058743533303488971154008787290332089237951423615400157970141024447344779640497451361974086777326739872781124547027880055309661721903056896818743655557 : Int) * 1099511627776 < ((1672289447584 : Int)+1) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 2535404621427275042772087557057060661104892188796969835700030853892631953854466348533560443056111248275844507054478689686842486307645619015212010301514172479887251250262048767 rfl
  have hBridge14 : (rdn q11EdgeS002G002082F00AtanPositive.lo) = N3.frac (1672289447584) 1099511627776 := root129_rdn_cert (1672289447584 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((859165191650390625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt16 : ((1672289447586 : Int)-1) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) < (4485243666915622355082499787141566386465065022987043732048217488095254204238780775491479634147334493410376382583593785927471981194156932192908093705338867547345789426641093499 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 413598925251289149427224342687583713351517992860873392321646004042106135100118235285678598762333351521554180416913896834899458696127266095993958811994416825878453218101428223 rfl
  have hInt17 : (4485243666915622355082499787141566386465065022987043732048217488095254204238780775491479634147334493410376382583593785927471981194156932192908093705338867547345789426641093499 : Int) * 1099511627776 ≤ (1672289447586 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 2535398673402345061267658255184400362880454826419323676523851189475700802080853071208659427414073703655679633313604971137304367726060884505749711693274421574121546781898571776 rfl
  have hBridge18 : (rup q11EdgeS002G002082F00AtanPositive.hi) = N3.frac (1672289447586) 1099511627776 := root129_rup_cert (1672289447586 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS002G002082F00AtanValue.lo = N3.frac (52259045237) (34359738368) := rfl
  have hBridge20 : q11EdgeS002G002082F00AtanValue.hi = N3.frac (836144723793) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1672289447584 : Int) * 34359738368 = (52259045237 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS002G002082F00AtanPositive.lo) = q11EdgeS002G002082F00AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1672289447586 : Int) * 549755813888 = (836144723793 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS002G002082F00AtanPositive.hi) = q11EdgeS002G002082F00AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS002G002082F00 : EV := ⟨⟨((447497224315 : Rat) / 1099511627776), ((3496072065 : Rat) / 8589934592)⟩, ⟨((292644661019 : Rat) / 274877906944), ((1170578644077 : Rat) / 1099511627776)⟩, ⟨((52259045237 : Rat) / 34359738368), ((836144723793 : Rat) / 549755813888)⟩⟩
theorem q11EdgeS002G002082F00AtU_exact : edge q11EdgeS002G002082F00U q11EdgeS002G002082Y = q11EdgeS002G002082F00 := by
  refine q11Edge082_exact q11EdgeS002G002082F00U q11EdgeS002G002082Y q11EdgeS002G002082F00LogArgument q11EdgeS002G002082F00AtanArgument q11EdgeS002G002082F00LogValue q11EdgeS002G002082F00AtanValue q11EdgeS002G002082F00
    q11EdgeS002G002082F00LogArgument_exact q11EdgeS002G002082F00AtanArgument_exact q11EdgeS002G002082F00LogValue_exact q11EdgeS002G002082F00AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G002082F00U = N3.frac (581560865173137228669) (200802930740815405000) := rfl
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
  have hInt18 : (0 : Int) * 200802930740815405000 ≤ (581560865173137228669 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 581560865173137228669 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS002G002082F00U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (40160586148163081 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 40160586148163080 rfl
  have hInt22 : (0 : Int) * 40160586148163081 ≤ (5803894622000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5803894622000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS002G002082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS002G002082F00LogValue.lo = N3.frac (292644661019) (137438953472) := rfl
  have hBridge25 : q11EdgeS002G002082F00LogValue.hi = N3.frac (1170578644077) (549755813888) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (292644661019 : Int) * (274877906944 : Int) = (292644661019 : Int) * 2 * 137438953472 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G002082F00LogValue.lo) = N3.frac (292644661019) (274877906944) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (1170578644077 : Int) * (1099511627776 : Int) = (1170578644077 : Int) * 2 * 549755813888 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G002082F00LogValue.hi) = N3.frac (1170578644077) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS002G002082F00AtanValue.lo = N3.frac (52259045237) (34359738368) := rfl
  have hBridge37 : q11EdgeS002G002082F00AtanValue.hi = N3.frac (836144723793) (549755813888) := rfl
  have hInt38 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((292644661019 : Int) * 1 - (1 : Int) * 274877906944) * (274877906944 : Int) = (17766754075 : Int) * 274877906944 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G002082F00LogValue.lo) - (1 : Rat)) = N3.frac (17766754075) (274877906944) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (200802930740815405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (2207851572410253355130866892800 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (581560865173137228669 : Int) * (17766754075 : Int) * (2207851572410253355130866892800 : Int) = (413297954847014457519566503047 : Int) * 200802930740815405000 * 274877906944 := rfl
  have hBridge47 : (q11EdgeS002G002082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G002082F00LogValue.lo) - (1 : Rat))) = N3.frac (413297954847014457519566503047) (2207851572410253355130866892800) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (40160586148163081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (10780525255909440210599936 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (5803894622000000 : Int) * (52259045237 : Int) * (10780525255909440210599936 : Int) = (2369578059389679807921875 : Int) * 40160586148163081 * 34359738368 := rfl
  have hBridge52 : (q11EdgeS002G002082Y * q11EdgeS002G002082F00AtanValue.lo) = N3.frac (2369578059389679807921875) (10780525255909440210599936) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (2207851572410253355130866892800 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (10780525255909440210599936 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (2207851572410253355130866892800 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((413297954847014457519566503047 : Int) * 10780525255909440210599936 + (2369578059389679807921875 : Int) * 2207851572410253355130866892800) * (2207851572410253355130866892800 : Int) = (898587541410020882181966503047 : Int) * 2207851572410253355130866892800 * 10780525255909440210599936 := rfl
  have hBridge57 : ((q11EdgeS002G002082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G002082F00LogValue.lo) - (1 : Rat))) + (q11EdgeS002G002082Y * q11EdgeS002G002082F00AtanValue.lo)) = N3.frac (898587541410020882181966503047) (2207851572410253355130866892800) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((1170578644077 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (71067016301 : Int) * 1099511627776 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G002082F00LogValue.hi) - (1 : Rat)) = N3.frac (71067016301) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (200802930740815405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (220785157241025335513086689280000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (581560865173137228669 : Int) * (71067016301 : Int) * (220785157241025335513086689280000 : Int) = (41329795485283006617129787533369 : Int) * 200802930740815405000 * 1099511627776 := rfl
  have hBridge67 : (q11EdgeS002G002082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G002082F00LogValue.hi) - (1 : Rat))) = N3.frac (41329795485283006617129787533369) (220785157241025335513086689280000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (40160586148163081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (172488404094551043369598976 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (5803894622000000 : Int) * (836144723793 : Int) * (172488404094551043369598976 : Int) = (37913248950280219853484375 : Int) * 40160586148163081 * 549755813888 := rfl
  have hBridge72 : (q11EdgeS002G002082Y * q11EdgeS002G002082F00AtanValue.hi) = N3.frac (37913248950280219853484375) (172488404094551043369598976) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (220785157241025335513086689280000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (172488404094551043369598976 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (220785157241025335513086689280000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((41329795485283006617129787533369 : Int) * 172488404094551043369598976 + (37913248950280219853484375 : Int) * 220785157241025335513086689280000) * (220785157241025335513086689280000 : Int) = (89858754141641688029589787533369 : Int) * 220785157241025335513086689280000 * 172488404094551043369598976 := rfl
  have hBridge77 : ((q11EdgeS002G002082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G002082F00LogValue.hi) - (1 : Rat))) + (q11EdgeS002G002082Y * q11EdgeS002G002082F00AtanValue.hi)) = N3.frac (89858754141641688029589787533369) (220785157241025335513086689280000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (2207851572410253355130866892800 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (447497224315 : Int) * 2207851572410253355130866892800 ≤ (898587541410020882181966503047 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1869255539066606290184775401472 rfl
  have hInt80 : (898587541410020882181966503047 : Int) * 1099511627776 < ((447497224315 : Int)+1) * 2207851572410253355130866892800 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 338596033343647064946091491327 rfl
  have hBridge81 : (rdn ((q11EdgeS002G002082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G002082F00LogValue.lo) - (1 : Rat))) + (q11EdgeS002G002082Y * q11EdgeS002G002082F00AtanValue.lo))) = N3.frac (447497224315) 1099511627776 := root129_rdn_cert (447497224315 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (220785157241025335513086689280000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((447497224320 : Int)-1) * 220785157241025335513086689280000 < (89858754141641688029589787533369 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7032354692650191535328506937343 rfl
  have hInt84 : (89858754141641688029589787533369 : Int) * 1099511627776 ≤ (447497224320 : Int) * 220785157241025335513086689280000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 213752802548375143977758182342656 rfl
  have hBridge85 : (rup ((q11EdgeS002G002082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G002082F00LogValue.hi) - (1 : Rat))) + (q11EdgeS002G002082Y * q11EdgeS002G002082F00AtanValue.hi))) = N3.frac (447497224320) 1099511627776 := root129_rup_cert (447497224320 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS002G002082F00.g.lo = N3.frac (447497224315) (1099511627776) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (447497224315 : Int) * 1099511627776 = (447497224315 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS002G002082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G002082F00LogValue.lo) - (1 : Rat))) + (q11EdgeS002G002082Y * q11EdgeS002G002082F00AtanValue.lo))) = q11EdgeS002G002082F00.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS002G002082F00.g.hi = N3.frac (3496072065) (8589934592) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (8589934592 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (447497224320 : Int) * 8589934592 = (3496072065 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS002G002082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G002082F00LogValue.hi) - (1 : Rat))) + (q11EdgeS002G002082Y * q11EdgeS002G002082F00AtanValue.hi))) = q11EdgeS002G002082F00.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS002G002082F00.l.lo = N3.frac (292644661019) (274877906944) := rfl
  have hInt97 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (292644661019 : Int) * 274877906944 = (292644661019 : Int) * 274877906944 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G002082F00LogValue.lo) = q11EdgeS002G002082F00.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS002G002082F00.l.hi = N3.frac (1170578644077) (1099511627776) := rfl
  have hInt102 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1170578644077 : Int) * 1099511627776 = (1170578644077 : Int) * 1099511627776 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G002082F00LogValue.hi) = q11EdgeS002G002082F00.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS002G002082F00.a.lo = N3.frac (52259045237) (34359738368) := rfl
  have hInt107 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (52259045237 : Int) * 34359738368 = (52259045237 : Int) * 34359738368 := rfl
  have hBridge110 : q11EdgeS002G002082F00AtanValue.lo = q11EdgeS002G002082F00.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS002G002082F00.a.hi = N3.frac (836144723793) (549755813888) := rfl
  have hInt112 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (836144723793 : Int) * 549755813888 = (836144723793 : Int) * 549755813888 := rfl
  have hBridge115 : q11EdgeS002G002082F00AtanValue.hi = q11EdgeS002G002082F00.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS002G002082F00_exact : edge (q11EdgeS002G002082X + frequencyEdge 0) q11EdgeS002G002082Y = q11EdgeS002G002082F00 := by
  rw [q11EdgeS002G002082F00U_exact]
  exact q11EdgeS002G002082F00AtU_exact

end Li2Lean.P0.Q11Data
end
