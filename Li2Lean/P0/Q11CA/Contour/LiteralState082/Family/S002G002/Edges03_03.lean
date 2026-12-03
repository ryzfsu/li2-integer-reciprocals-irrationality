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
def q11EdgeS002G002082P03U : Rat := ((88914392022429974511 : Rat) / 50200732685203851250)
def q11EdgeS002G002082P03LogArgument : Rat := ((7958402222442234909951478380564109689121 : Rat) / 2520113562131294273442547767832126562500)
def q11EdgeS002G002082P03AtanArgument : Rat := ((88914392022429974511 : Rat) / 7254868277500000000)
theorem q11EdgeS002G002082P03U_exact : q11EdgeS002G002082X - pinnedEdge 3 = q11EdgeS002G002082P03U := by
  have hBridge1 : q11EdgeS002G002082X = N3.frac (481159399802729526169) (200802930740815405000) := rfl
  have hBridge2 : pinnedEdge 3 = N3.frac (20) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (200802930740815405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (50200732685203851250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((481159399802729526169 : Int) * 32 - (20 : Int) * 200802930740815405000) * (50200732685203851250 : Int) = (88914392022429974511 : Int) * 200802930740815405000 * 32 := rfl
  have hBridge7 : (q11EdgeS002G002082X - pinnedEdge 3) = N3.frac (88914392022429974511) (50200732685203851250) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS002G002082P03U = N3.frac (88914392022429974511) (50200732685203851250) := rfl
  have hInt9 : (50200732685203851250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (50200732685203851250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (88914392022429974511 : Int) * 50200732685203851250 = (88914392022429974511 : Int) * 50200732685203851250 := rfl
  have hBridge12 : (q11EdgeS002G002082X - pinnedEdge 3) = q11EdgeS002G002082P03U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS002G002082P03LogArgument_exact : q11EdgeS002G002082P03U ^ 2 + q11EdgeS002G002082Y ^ 2 = q11EdgeS002G002082P03LogArgument := by
  have hBridge1 : q11EdgeS002G002082P03U = N3.frac (88914392022429974511) (50200732685203851250) := rfl
  have hInt2 : (50200732685203851250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (50200732685203851250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (2520113562131294273442547767832126562500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (88914392022429974511 : Int) * (88914392022429974511 : Int) * (2520113562131294273442547767832126562500 : Int) = (7905769108718359092945228380564109689121 : Int) * 50200732685203851250 * 50200732685203851250 := rfl
  have hBridge6 : (q11EdgeS002G002082P03U * q11EdgeS002G002082P03U) = N3.frac (7905769108718359092945228380564109689121) (2520113562131294273442547767832126562500) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G002082P03U ^ 2) = (q11EdgeS002G002082P03U * q11EdgeS002G002082P03U) := pow_two q11EdgeS002G002082P03U
  have hBridge8 : (q11EdgeS002G002082P03U ^ 2) = N3.frac (7905769108718359092945228380564109689121) (2520113562131294273442547767832126562500) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G002082Y = N3.frac (5803894622000000) (40160586148163081) := rfl
  have hInt10 : (40160586148163081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (40160586148163081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1612872679764028335003230571412561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (5803894622000000 : Int) * (5803894622000000 : Int) * (1612872679764028335003230571412561 : Int) = (33685192783280522884000000000000 : Int) * 40160586148163081 * 40160586148163081 := rfl
  have hBridge14 : (q11EdgeS002G002082Y * q11EdgeS002G002082Y) = N3.frac (33685192783280522884000000000000) (1612872679764028335003230571412561) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS002G002082Y ^ 2) = (q11EdgeS002G002082Y * q11EdgeS002G002082Y) := pow_two q11EdgeS002G002082Y
  have hBridge16 : (q11EdgeS002G002082Y ^ 2) = N3.frac (33685192783280522884000000000000) (1612872679764028335003230571412561) := hBridge15.trans hBridge14
  have hInt17 : (2520113562131294273442547767832126562500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1612872679764028335003230571412561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (2520113562131294273442547767832126562500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((7905769108718359092945228380564109689121 : Int) * 1612872679764028335003230571412561 + (33685192783280522884000000000000 : Int) * 2520113562131294273442547767832126562500) * (2520113562131294273442547767832126562500 : Int) = (7958402222442234909951478380564109689121 : Int) * 2520113562131294273442547767832126562500 * 1612872679764028335003230571412561 := rfl
  have hBridge21 : ((q11EdgeS002G002082P03U ^ 2) + (q11EdgeS002G002082Y ^ 2)) = N3.frac (7958402222442234909951478380564109689121) (2520113562131294273442547767832126562500) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS002G002082P03LogArgument = N3.frac (7958402222442234909951478380564109689121) (2520113562131294273442547767832126562500) := rfl
  have hInt23 : (2520113562131294273442547767832126562500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (2520113562131294273442547767832126562500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (7958402222442234909951478380564109689121 : Int) * 2520113562131294273442547767832126562500 = (7958402222442234909951478380564109689121 : Int) * 2520113562131294273442547767832126562500 := rfl
  have hBridge26 : ((q11EdgeS002G002082P03U ^ 2) + (q11EdgeS002G002082Y ^ 2)) = q11EdgeS002G002082P03LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS002G002082P03AtanArgument_exact : q11EdgeS002G002082P03U / q11EdgeS002G002082Y = q11EdgeS002G002082P03AtanArgument := by
  have hBridge1 : q11EdgeS002G002082P03U = N3.frac (88914392022429974511) (50200732685203851250) := rfl
  have hBridge2 : q11EdgeS002G002082Y = N3.frac (5803894622000000) (40160586148163081) := rfl
  have hInt3 : (50200732685203851250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (40160586148163081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (7254868277500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5803894622000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (88914392022429974511 : Int) * 40160586148163081 * (7254868277500000000 : Int) = (88914392022429974511 : Int) * 50200732685203851250 * (5803894622000000 : Int) := rfl
  have hBridge8 : (q11EdgeS002G002082P03U / q11EdgeS002G002082Y) = N3.frac (88914392022429974511) (7254868277500000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS002G002082P03AtanArgument = N3.frac (88914392022429974511) (7254868277500000000) := rfl
  have hInt10 : (7254868277500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (7254868277500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (88914392022429974511 : Int) * 7254868277500000000 = (88914392022429974511 : Int) * 7254868277500000000 := rfl
  have hBridge13 : (q11EdgeS002G002082P03U / q11EdgeS002G002082Y) = q11EdgeS002G002082P03AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS002G002082P03LogK : Int := 2
def q11EdgeS002G002082P03LogDown : Rat := ((868051733221 : Rat) / 1099511627776)
def q11EdgeS002G002082P03LogUp : Rat := ((434025866611 : Rat) / 549755813888)
def q11EdgeS002G002082P03LogY : Rat := ((-231459894555 : Rat) / 1967563360997)
theorem q11EdgeS002G002082P03LogK_exact : logRed q11EdgeS002G002082P03LogArgument = q11EdgeS002G002082P03LogK := by
  have hBridge1 : q11EdgeS002G002082P03LogArgument = N3.frac (7958402222442234909951478380564109689121) (2520113562131294273442547767832126562500) := rfl
  have hInt2 : (2520113562131294273442547767832126562500 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (-1158531791816601993970405117906073370219 : Int) * 7958402222442234909951478380564109689121 + (3658589884721583045548035399571090706211 : Int) * 2520113562131294273442547767832126562500 = 1 := rfl
  have hBridge4 : q11EdgeS002G002082P03LogArgument.num = (7958402222442234909951478380564109689121 : Int) ∧ q11EdgeS002G002082P03LogArgument.den = (2520113562131294273442547767832126562500 : Nat) := N3.canonical hInt2 (-1158531791816601993970405117906073370219) (3658589884721583045548035399571090706211) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 132 ≤ 7958402222442234909951478380564109689121 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (7958402222442234909951478380564109689121 : Nat) < 2 ^ (132 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 7958402222442234909951478380564109689121 = 132 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 130 ≤ 2520113562131294273442547767832126562500 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (2520113562131294273442547767832126562500 : Nat) < 2 ^ (130 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 2520113562131294273442547767832126562500 = 130 := N3.log2 hInt8 hInt9
  have hBridge11 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt12 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt13 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge14 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (2 : Int) = (4 : Rat) := hBridge14
  have hBridge16 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge15.trans hBridge11
  have hInt17 : (2520113562131294273442547767832126562500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (10080454248525177093770191071328506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (7958402222442234909951478380564109689121 : Int) * 1 * (10080454248525177093770191071328506250000 : Int) = (7958402222442234909951478380564109689121 : Int) * 2520113562131294273442547767832126562500 * (4 : Int) := rfl
  have hBridge22 : (q11EdgeS002G002082P03LogArgument / pow2z (2 : Int)) = N3.frac (7958402222442234909951478380564109689121) (10080454248525177093770191071328506250000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (10080454248525177093770191071328506250000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 10080454248525177093770191071328506249999 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (7958402222442234909951478380564109689121 : Int) * 3 ≤ (4 : Int) * 10080454248525177093770191071328506250000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 16446610326774003645226329143621695932637 rfl
  have hBridge42 : (q11EdgeS002G002082P03LogArgument / pow2z (2 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (10080454248525177093770191071328506250000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 10080454248525177093770191071328506249999 rfl
  have hInt45 : (2 : Int) * 10080454248525177093770191071328506250000 ≤ (7958402222442234909951478380564109689121 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3714298170276350542314052999035316567363 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS002G002082P03LogArgument / pow2z (2 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (132 : Int) - 130 = 2 := rfl
  have he : (Nat.log2 q11EdgeS002G002082P03LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS002G002082P03LogArgument.den : Int) = 2 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 7958402222442234909951478380564109689121 : Int) - (Nat.log2 2520113562131294273442547767832126562500 : Int)) = 2
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS002G002082P03LogArgument (2) he hBridge42 hBridge46
theorem q11EdgeS002G002082P03LogDown_exact : rdn (q11EdgeS002G002082P03LogArgument / pow2z q11EdgeS002G002082P03LogK) = q11EdgeS002G002082P03LogDown := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS002G002082P03LogK = pow2z (2 : Int) := by simp only [q11EdgeS002G002082P03LogK]
  have hBridge8 : pow2z q11EdgeS002G002082P03LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G002082P03LogArgument = N3.frac (7958402222442234909951478380564109689121) (2520113562131294273442547767832126562500) := rfl
  have hInt10 : (2520113562131294273442547767832126562500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (10080454248525177093770191071328506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7958402222442234909951478380564109689121 : Int) * 1 * (10080454248525177093770191071328506250000 : Int) = (7958402222442234909951478380564109689121 : Int) * 2520113562131294273442547767832126562500 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS002G002082P03LogArgument / pow2z q11EdgeS002G002082P03LogK) = N3.frac (7958402222442234909951478380564109689121) (10080454248525177093770191071328506250000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (10080454248525177093770191071328506250000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (868051733221 : Int) * 10080454248525177093770191071328506250000 ≤ (7958402222442234909951478380564109689121 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6324684668940774460667956032212897374896 rfl
  have hInt18 : (7958402222442234909951478380564109689121 : Int) * 1099511627776 < ((868051733221 : Int)+1) * 10080454248525177093770191071328506250000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3755769579584402633102235039115608875103 rfl
  have hBridge19 : (rdn (q11EdgeS002G002082P03LogArgument / pow2z q11EdgeS002G002082P03LogK)) = N3.frac (868051733221) 1099511627776 := root129_rdn_cert (868051733221 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS002G002082P03LogDown = N3.frac (868051733221) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (868051733221 : Int) * 1099511627776 = (868051733221 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS002G002082P03LogArgument / pow2z q11EdgeS002G002082P03LogK)) = q11EdgeS002G002082P03LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS002G002082P03LogUp_exact : rup (q11EdgeS002G002082P03LogArgument / pow2z q11EdgeS002G002082P03LogK) = q11EdgeS002G002082P03LogUp := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS002G002082P03LogK = pow2z (2 : Int) := by simp only [q11EdgeS002G002082P03LogK]
  have hBridge8 : pow2z q11EdgeS002G002082P03LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G002082P03LogArgument = N3.frac (7958402222442234909951478380564109689121) (2520113562131294273442547767832126562500) := rfl
  have hInt10 : (2520113562131294273442547767832126562500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (10080454248525177093770191071328506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7958402222442234909951478380564109689121 : Int) * 1 * (10080454248525177093770191071328506250000 : Int) = (7958402222442234909951478380564109689121 : Int) * 2520113562131294273442547767832126562500 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS002G002082P03LogArgument / pow2z q11EdgeS002G002082P03LogK) = N3.frac (7958402222442234909951478380564109689121) (10080454248525177093770191071328506250000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (10080454248525177093770191071328506250000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((868051733222 : Int)-1) * 10080454248525177093770191071328506250000 < (7958402222442234909951478380564109689121 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6324684668940774460667956032212897374895 rfl
  have hInt18 : (7958402222442234909951478380564109689121 : Int) * 1099511627776 ≤ (868051733222 : Int) * 10080454248525177093770191071328506250000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3755769579584402633102235039115608875104 rfl
  have hBridge19 : (rup (q11EdgeS002G002082P03LogArgument / pow2z q11EdgeS002G002082P03LogK)) = N3.frac (868051733222) 1099511627776 := root129_rup_cert (868051733222 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS002G002082P03LogUp = N3.frac (434025866611) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (868051733222 : Int) * 549755813888 = (434025866611 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS002G002082P03LogArgument / pow2z q11EdgeS002G002082P03LogK)) = q11EdgeS002G002082P03LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS002G002082P03LogY_exact : logCoordinate q11EdgeS002G002082P03LogDown = q11EdgeS002G002082P03LogY := by
  have hBridge1 : q11EdgeS002G002082P03LogDown = N3.frac (868051733221) (1099511627776) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((868051733221 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-231459894555 : Int) * 1099511627776 * 1 := rfl
  have hBridge7 : (q11EdgeS002G002082P03LogDown - (1 : Rat)) = N3.frac (-231459894555) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((868051733221 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (1967563360997 : Int) * 1099511627776 * 1 := rfl
  have hBridge13 : (q11EdgeS002G002082P03LogDown + (1 : Rat)) = N3.frac (1967563360997) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1967563360997 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1967563360997 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-231459894555 : Int) * 1099511627776 * (1967563360997 : Int) = (-231459894555 : Int) * 1099511627776 * (1967563360997 : Int) := rfl
  have hBridge19 : ((q11EdgeS002G002082P03LogDown - (1 : Rat)) / (q11EdgeS002G002082P03LogDown + (1 : Rat))) = N3.frac (-231459894555) (1967563360997) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS002G002082P03LogDown = ((q11EdgeS002G002082P03LogDown - (1 : Rat)) / (q11EdgeS002G002082P03LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS002G002082P03LogDown = N3.frac (-231459894555) (1967563360997) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS002G002082P03LogY = N3.frac (-231459894555) (1967563360997) := rfl
  have hInt23 : (1967563360997 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1967563360997 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-231459894555 : Int) * 1967563360997 = (-231459894555 : Int) * 1967563360997 := rfl
  have hBridge26 : logCoordinate q11EdgeS002G002082P03LogDown = q11EdgeS002G002082P03LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS002G002082P03LogH0 : Rat := ((67265668147426783771297616493290922877660037315971773807578064525763848481759598141744465282748212912534542998491964893314748 : Rat) / 66954225799600080599365873427363229532299419538713668206335713144869759111685568172943947629259597022507022751697912056036773)
def q11EdgeS002G002082P03LogH1 : Rat := ((17440037624212939421029523208983615669024479341823558015046806894780554005751958690284770359936688717 : Rat) / 51884996746441524677875191827771104741885412349925374448497147169808093676690670980746750975916579591)
def q11EdgeS002G002082P03LogH2 : Rat := ((4512125518418132045481668027659036689981772684913427698342693108180688519008 : Rat) / 22337424106863363176289196734649197951144729698105556512689569537314345150665)
def q11EdgeS002G002082P03LogH3 : Rat := ((166651589821070489206452398528200402060158632885191 : Rat) / 1153999530542365139916753971836195162549361807930237)
def q11EdgeS002G002082P03LogH4 : Rat := ((43066524520002625817006324 : Rat) / 383259252374243283142566891)
def q11EdgeS002G002082P03LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS002G002082P03LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS002G002082P03LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS002G002082P03LogP1 : Rat := ((53573682787411718648025 : Rat) / 3871305579537810940834009)
def q11EdgeS002G002082P03LogP2 : Rat := ((2870139487406214655862737220336481533836400625 : Rat) / 14987006890160586232685116517353183929212491012081)
def q11EdgeS002G002082P03LogP3 : Rat := ((153763942453925015335018706867939533905767316950295043031857265015625 : Rat) / 58019283394450293964387523986101812860116181034040406526466414382634662729)
def q11EdgeS002G002082P03LogP4 : Rat := ((8237700677168408617144526642622392184193961235244326048932242992650421818703882255500390625 : Rat) / 224610375525720886051407756830177942605564555627382573370117520215619453145847060522713207687950561)
def q11EdgeS002G002082P03LogP5 : Rat := ((441323962976267031618136604266213657044444438148621872681241079046075943976750223124218737358392080322984384765625 : Rat) / 869535399994806241550206148407314669250641812191086600082281988894412455995916469778492826354020740552039256515557299429049)
def q11EdgeS002G002082P03LogP6 : Rat := ((23643349998973963666693773570410680494844524224084839449646492065725329438565942301123949976337984073776159681786395428025764531494140625 : Rat) / 3366237245605535625497017760229591028056312681638536637575530393813487080864480873654176683661549839749024804446167908844449612481452733735581727441)
theorem q11EdgeS002G002082P03LogH6_exact : hsum (q11EdgeS002G002082P03LogY ^ 2) 6 0 = q11EdgeS002G002082P03LogH6 := by
  have hBridge1 : q11EdgeS002G002082P03LogY = N3.frac (-231459894555) (1967563360997) := rfl
  have hInt2 : (1967563360997 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1967563360997 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3871305579537810940834009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-231459894555 : Int) * (-231459894555 : Int) * (3871305579537810940834009 : Int) = (53573682787411718648025 : Int) * 1967563360997 * 1967563360997 := rfl
  have hBridge6 : (q11EdgeS002G002082P03LogY * q11EdgeS002G002082P03LogY) = N3.frac (53573682787411718648025) (3871305579537810940834009) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G002082P03LogY ^ 2) = (q11EdgeS002G002082P03LogY * q11EdgeS002G002082P03LogY) := pow_two q11EdgeS002G002082P03LogY
  have hBridge8 : (q11EdgeS002G002082P03LogY ^ 2) = N3.frac (53573682787411718648025) (3871305579537810940834009) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G002082P03LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS002G002082P03LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS002G002082P03LogH5_exact : hsum (q11EdgeS002G002082P03LogY ^ 2) 5 1 = q11EdgeS002G002082P03LogH5 := by
  have hBridge1 : q11EdgeS002G002082P03LogY = N3.frac (-231459894555) (1967563360997) := rfl
  have hInt2 : (1967563360997 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1967563360997 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3871305579537810940834009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-231459894555 : Int) * (-231459894555 : Int) * (3871305579537810940834009 : Int) = (53573682787411718648025 : Int) * 1967563360997 * 1967563360997 := rfl
  have hBridge6 : (q11EdgeS002G002082P03LogY * q11EdgeS002G002082P03LogY) = N3.frac (53573682787411718648025) (3871305579537810940834009) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G002082P03LogY ^ 2) = (q11EdgeS002G002082P03LogY * q11EdgeS002G002082P03LogY) := pow_two q11EdgeS002G002082P03LogY
  have hBridge8 : (q11EdgeS002G002082P03LogY ^ 2) = N3.frac (53573682787411718648025) (3871305579537810940834009) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G002082P03LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G002082P03LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (3871305579537810940834009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (53573682787411718648025 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 3871305579537810940834009 * 1 := rfl
  have hBridge23 : ((q11EdgeS002G002082P03LogY ^ 2) * q11EdgeS002G002082P03LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS002G002082P03LogY ^ 2) * q11EdgeS002G002082P03LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS002G002082P03LogY ^ 2) * q11EdgeS002G002082P03LogH6)) = q11EdgeS002G002082P03LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G002082P03LogY ^ 2) 5 0 q11EdgeS002G002082P03LogH6 q11EdgeS002G002082P03LogH5 q11EdgeS002G002082P03LogH6_exact hBridge32
theorem q11EdgeS002G002082P03LogH4_exact : hsum (q11EdgeS002G002082P03LogY ^ 2) 4 2 = q11EdgeS002G002082P03LogH4 := by
  have hBridge1 : q11EdgeS002G002082P03LogY = N3.frac (-231459894555) (1967563360997) := rfl
  have hInt2 : (1967563360997 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1967563360997 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3871305579537810940834009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-231459894555 : Int) * (-231459894555 : Int) * (3871305579537810940834009 : Int) = (53573682787411718648025 : Int) * 1967563360997 * 1967563360997 := rfl
  have hBridge6 : (q11EdgeS002G002082P03LogY * q11EdgeS002G002082P03LogY) = N3.frac (53573682787411718648025) (3871305579537810940834009) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G002082P03LogY ^ 2) = (q11EdgeS002G002082P03LogY * q11EdgeS002G002082P03LogY) := pow_two q11EdgeS002G002082P03LogY
  have hBridge8 : (q11EdgeS002G002082P03LogY ^ 2) = N3.frac (53573682787411718648025) (3871305579537810940834009) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G002082P03LogH4 = N3.frac (43066524520002625817006324) (383259252374243283142566891) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G002082P03LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (3871305579537810940834009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (42584361374915920349174099 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (53573682787411718648025 : Int) * (1 : Int) * (42584361374915920349174099 : Int) = (53573682787411718648025 : Int) * 3871305579537810940834009 * 11 := rfl
  have hBridge23 : ((q11EdgeS002G002082P03LogY ^ 2) * q11EdgeS002G002082P03LogH5) = N3.frac (53573682787411718648025) (42584361374915920349174099) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (42584361374915920349174099 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (383259252374243283142566891 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 42584361374915920349174099 + (53573682787411718648025 : Int) * 9) * (383259252374243283142566891 : Int) = (43066524520002625817006324 : Int) * 9 * 42584361374915920349174099 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS002G002082P03LogY ^ 2) * q11EdgeS002G002082P03LogH5)) = N3.frac (43066524520002625817006324) (383259252374243283142566891) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (383259252374243283142566891 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (383259252374243283142566891 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (43066524520002625817006324 : Int) * 383259252374243283142566891 = (43066524520002625817006324 : Int) * 383259252374243283142566891 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS002G002082P03LogY ^ 2) * q11EdgeS002G002082P03LogH5)) = q11EdgeS002G002082P03LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G002082P03LogY ^ 2) 4 1 q11EdgeS002G002082P03LogH5 q11EdgeS002G002082P03LogH4 q11EdgeS002G002082P03LogH5_exact hBridge32
theorem q11EdgeS002G002082P03LogH3_exact : hsum (q11EdgeS002G002082P03LogY ^ 2) 3 3 = q11EdgeS002G002082P03LogH3 := by
  have hBridge1 : q11EdgeS002G002082P03LogY = N3.frac (-231459894555) (1967563360997) := rfl
  have hInt2 : (1967563360997 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1967563360997 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3871305579537810940834009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-231459894555 : Int) * (-231459894555 : Int) * (3871305579537810940834009 : Int) = (53573682787411718648025 : Int) * 1967563360997 * 1967563360997 := rfl
  have hBridge6 : (q11EdgeS002G002082P03LogY * q11EdgeS002G002082P03LogY) = N3.frac (53573682787411718648025) (3871305579537810940834009) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G002082P03LogY ^ 2) = (q11EdgeS002G002082P03LogY * q11EdgeS002G002082P03LogY) := pow_two q11EdgeS002G002082P03LogY
  have hBridge8 : (q11EdgeS002G002082P03LogY ^ 2) = N3.frac (53573682787411718648025) (3871305579537810940834009) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G002082P03LogH3 = N3.frac (166651589821070489206452398528200402060158632885191) (1153999530542365139916753971836195162549361807930237) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G002082P03LogH4 = N3.frac (43066524520002625817006324) (383259252374243283142566891) := rfl
  have hInt19 : (3871305579537810940834009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (383259252374243283142566891 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (164857075791766448559536281690885023221337401132891 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (53573682787411718648025 : Int) * (43066524520002625817006324 : Int) * (164857075791766448559536281690885023221337401132891 : Int) = (256359147043434378130873833902196976974461678900 : Int) * 3871305579537810940834009 * 383259252374243283142566891 := rfl
  have hBridge23 : ((q11EdgeS002G002082P03LogY ^ 2) * q11EdgeS002G002082P03LogH4) = N3.frac (256359147043434378130873833902196976974461678900) (164857075791766448559536281690885023221337401132891) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (164857075791766448559536281690885023221337401132891 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1153999530542365139916753971836195162549361807930237 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 164857075791766448559536281690885023221337401132891 + (256359147043434378130873833902196976974461678900 : Int) * 7) * (1153999530542365139916753971836195162549361807930237 : Int) = (166651589821070489206452398528200402060158632885191 : Int) * 7 * 164857075791766448559536281690885023221337401132891 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS002G002082P03LogY ^ 2) * q11EdgeS002G002082P03LogH4)) = N3.frac (166651589821070489206452398528200402060158632885191) (1153999530542365139916753971836195162549361807930237) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1153999530542365139916753971836195162549361807930237 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1153999530542365139916753971836195162549361807930237 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (166651589821070489206452398528200402060158632885191 : Int) * 1153999530542365139916753971836195162549361807930237 = (166651589821070489206452398528200402060158632885191 : Int) * 1153999530542365139916753971836195162549361807930237 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS002G002082P03LogY ^ 2) * q11EdgeS002G002082P03LogH4)) = q11EdgeS002G002082P03LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G002082P03LogY ^ 2) 3 2 q11EdgeS002G002082P03LogH4 q11EdgeS002G002082P03LogH3 q11EdgeS002G002082P03LogH4_exact hBridge32
theorem q11EdgeS002G002082P03LogH2_exact : hsum (q11EdgeS002G002082P03LogY ^ 2) 2 4 = q11EdgeS002G002082P03LogH2 := by
  have hBridge1 : q11EdgeS002G002082P03LogY = N3.frac (-231459894555) (1967563360997) := rfl
  have hInt2 : (1967563360997 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1967563360997 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3871305579537810940834009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-231459894555 : Int) * (-231459894555 : Int) * (3871305579537810940834009 : Int) = (53573682787411718648025 : Int) * 1967563360997 * 1967563360997 := rfl
  have hBridge6 : (q11EdgeS002G002082P03LogY * q11EdgeS002G002082P03LogY) = N3.frac (53573682787411718648025) (3871305579537810940834009) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G002082P03LogY ^ 2) = (q11EdgeS002G002082P03LogY * q11EdgeS002G002082P03LogY) := pow_two q11EdgeS002G002082P03LogY
  have hBridge8 : (q11EdgeS002G002082P03LogY ^ 2) = N3.frac (53573682787411718648025) (3871305579537810940834009) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G002082P03LogH2 = N3.frac (4512125518418132045481668027659036689981772684913427698342693108180688519008) (22337424106863363176289196734649197951144729698105556512689569537314345150665) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G002082P03LogH3 = N3.frac (166651589821070489206452398528200402060158632885191) (1153999530542365139916753971836195162549361807930237) := rfl
  have hInt19 : (3871305579537810940834009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1153999530542365139916753971836195162549361807930237 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (4467484821372672635257839346929839590228945939621111302537913907462869030133 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (53573682787411718648025 : Int) * (166651589821070489206452398528200402060158632885191 : Int) * (4467484821372672635257839346929839590228945939621111302537913907462869030133 : Int) = (8928139409091882044765736145839419950565349058463279160955840143563897775 : Int) * 3871305579537810940834009 * 1153999530542365139916753971836195162549361807930237 := rfl
  have hBridge23 : ((q11EdgeS002G002082P03LogY ^ 2) * q11EdgeS002G002082P03LogH3) = N3.frac (8928139409091882044765736145839419950565349058463279160955840143563897775) (4467484821372672635257839346929839590228945939621111302537913907462869030133) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (4467484821372672635257839346929839590228945939621111302537913907462869030133 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (22337424106863363176289196734649197951144729698105556512689569537314345150665 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 4467484821372672635257839346929839590228945939621111302537913907462869030133 + (8928139409091882044765736145839419950565349058463279160955840143563897775 : Int) * 5) * (22337424106863363176289196734649197951144729698105556512689569537314345150665 : Int) = (4512125518418132045481668027659036689981772684913427698342693108180688519008 : Int) * 5 * 4467484821372672635257839346929839590228945939621111302537913907462869030133 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS002G002082P03LogY ^ 2) * q11EdgeS002G002082P03LogH3)) = N3.frac (4512125518418132045481668027659036689981772684913427698342693108180688519008) (22337424106863363176289196734649197951144729698105556512689569537314345150665) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (22337424106863363176289196734649197951144729698105556512689569537314345150665 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (22337424106863363176289196734649197951144729698105556512689569537314345150665 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (4512125518418132045481668027659036689981772684913427698342693108180688519008 : Int) * 22337424106863363176289196734649197951144729698105556512689569537314345150665 = (4512125518418132045481668027659036689981772684913427698342693108180688519008 : Int) * 22337424106863363176289196734649197951144729698105556512689569537314345150665 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS002G002082P03LogY ^ 2) * q11EdgeS002G002082P03LogH3)) = q11EdgeS002G002082P03LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G002082P03LogY ^ 2) 2 3 q11EdgeS002G002082P03LogH3 q11EdgeS002G002082P03LogH2 q11EdgeS002G002082P03LogH3_exact hBridge32
theorem q11EdgeS002G002082P03LogH1_exact : hsum (q11EdgeS002G002082P03LogY ^ 2) 1 5 = q11EdgeS002G002082P03LogH1 := by
  have hBridge1 : q11EdgeS002G002082P03LogY = N3.frac (-231459894555) (1967563360997) := rfl
  have hInt2 : (1967563360997 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1967563360997 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3871305579537810940834009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-231459894555 : Int) * (-231459894555 : Int) * (3871305579537810940834009 : Int) = (53573682787411718648025 : Int) * 1967563360997 * 1967563360997 := rfl
  have hBridge6 : (q11EdgeS002G002082P03LogY * q11EdgeS002G002082P03LogY) = N3.frac (53573682787411718648025) (3871305579537810940834009) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G002082P03LogY ^ 2) = (q11EdgeS002G002082P03LogY * q11EdgeS002G002082P03LogY) := pow_two q11EdgeS002G002082P03LogY
  have hBridge8 : (q11EdgeS002G002082P03LogY ^ 2) = N3.frac (53573682787411718648025) (3871305579537810940834009) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G002082P03LogH1 = N3.frac (17440037624212939421029523208983615669024479341823558015046806894780554005751958690284770359936688717) (51884996746441524677875191827771104741885412349925374448497147169808093676690670980746750975916579591) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G002082P03LogH2 = N3.frac (4512125518418132045481668027659036689981772684913427698342693108180688519008) (22337424106863363176289196734649197951144729698105556512689569537314345150665) := rfl
  have hInt19 : (3871305579537810940834009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (22337424106863363176289196734649197951144729698105556512689569537314345150665 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (17294998915480508225958397275923701580628470783308458149499049056602697892230223660248916991972193197 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (53573682787411718648025 : Int) * (4512125518418132045481668027659036689981772684913427698342693108180688519008 : Int) * (17294998915480508225958397275923701580628470783308458149499049056602697892230223660248916991972193197 : Int) = (48346236244143731690375311019971362798669519505033288515919279392618704507245010011951122654831840 : Int) * 3871305579537810940834009 * 22337424106863363176289196734649197951144729698105556512689569537314345150665 := rfl
  have hBridge23 : ((q11EdgeS002G002082P03LogY ^ 2) * q11EdgeS002G002082P03LogH2) = N3.frac (48346236244143731690375311019971362798669519505033288515919279392618704507245010011951122654831840) (17294998915480508225958397275923701580628470783308458149499049056602697892230223660248916991972193197) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (17294998915480508225958397275923701580628470783308458149499049056602697892230223660248916991972193197 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (51884996746441524677875191827771104741885412349925374448497147169808093676690670980746750975916579591 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 17294998915480508225958397275923701580628470783308458149499049056602697892230223660248916991972193197 + (48346236244143731690375311019971362798669519505033288515919279392618704507245010011951122654831840 : Int) * 3) * (51884996746441524677875191827771104741885412349925374448497147169808093676690670980746750975916579591 : Int) = (17440037624212939421029523208983615669024479341823558015046806894780554005751958690284770359936688717 : Int) * 3 * 17294998915480508225958397275923701580628470783308458149499049056602697892230223660248916991972193197 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS002G002082P03LogY ^ 2) * q11EdgeS002G002082P03LogH2)) = N3.frac (17440037624212939421029523208983615669024479341823558015046806894780554005751958690284770359936688717) (51884996746441524677875191827771104741885412349925374448497147169808093676690670980746750975916579591) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (51884996746441524677875191827771104741885412349925374448497147169808093676690670980746750975916579591 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (51884996746441524677875191827771104741885412349925374448497147169808093676690670980746750975916579591 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (17440037624212939421029523208983615669024479341823558015046806894780554005751958690284770359936688717 : Int) * 51884996746441524677875191827771104741885412349925374448497147169808093676690670980746750975916579591 = (17440037624212939421029523208983615669024479341823558015046806894780554005751958690284770359936688717 : Int) * 51884996746441524677875191827771104741885412349925374448497147169808093676690670980746750975916579591 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS002G002082P03LogY ^ 2) * q11EdgeS002G002082P03LogH2)) = q11EdgeS002G002082P03LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G002082P03LogY ^ 2) 1 4 q11EdgeS002G002082P03LogH2 q11EdgeS002G002082P03LogH1 q11EdgeS002G002082P03LogH2_exact hBridge32
theorem q11EdgeS002G002082P03LogH0_exact : hsum (q11EdgeS002G002082P03LogY ^ 2) 0 6 = q11EdgeS002G002082P03LogH0 := by
  have hBridge1 : q11EdgeS002G002082P03LogY = N3.frac (-231459894555) (1967563360997) := rfl
  have hInt2 : (1967563360997 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1967563360997 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3871305579537810940834009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-231459894555 : Int) * (-231459894555 : Int) * (3871305579537810940834009 : Int) = (53573682787411718648025 : Int) * 1967563360997 * 1967563360997 := rfl
  have hBridge6 : (q11EdgeS002G002082P03LogY * q11EdgeS002G002082P03LogY) = N3.frac (53573682787411718648025) (3871305579537810940834009) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G002082P03LogY ^ 2) = (q11EdgeS002G002082P03LogY * q11EdgeS002G002082P03LogY) := pow_two q11EdgeS002G002082P03LogY
  have hBridge8 : (q11EdgeS002G002082P03LogY ^ 2) = N3.frac (53573682787411718648025) (3871305579537810940834009) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G002082P03LogH0 = N3.frac (67265668147426783771297616493290922877660037315971773807578064525763848481759598141744465282748212912534542998491964893314748) (66954225799600080599365873427363229532299419538713668206335713144869759111685568172943947629259597022507022751697912056036773) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G002082P03LogH1 = N3.frac (17440037624212939421029523208983615669024479341823558015046806894780554005751958690284770359936688717) (51884996746441524677875191827771104741885412349925374448497147169808093676690670980746750975916579591) := rfl
  have hInt19 : (3871305579537810940834009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (51884996746441524677875191827771104741885412349925374448497147169808093676690670980746750975916579591 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (66954225799600080599365873427363229532299419538713668206335713144869759111685568172943947629259597022507022751697912056036773 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (53573682787411718648025 : Int) * (17440037624212939421029523208983615669024479341823558015046806894780554005751958690284770359936688717 : Int) * (66954225799600080599365873427363229532299419538713668206335713144869759111685568172943947629259597022507022751697912056036773 : Int) = (311442347826703171931743065927693345360617777258105601242351380894089370074029968800517653488615890027520246794052837277975 : Int) * 3871305579537810940834009 * 51884996746441524677875191827771104741885412349925374448497147169808093676690670980746750975916579591 := rfl
  have hBridge23 : ((q11EdgeS002G002082P03LogY ^ 2) * q11EdgeS002G002082P03LogH1) = N3.frac (311442347826703171931743065927693345360617777258105601242351380894089370074029968800517653488615890027520246794052837277975) (66954225799600080599365873427363229532299419538713668206335713144869759111685568172943947629259597022507022751697912056036773) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (66954225799600080599365873427363229532299419538713668206335713144869759111685568172943947629259597022507022751697912056036773 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (66954225799600080599365873427363229532299419538713668206335713144869759111685568172943947629259597022507022751697912056036773 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 66954225799600080599365873427363229532299419538713668206335713144869759111685568172943947629259597022507022751697912056036773 + (311442347826703171931743065927693345360617777258105601242351380894089370074029968800517653488615890027520246794052837277975 : Int) * 1) * (66954225799600080599365873427363229532299419538713668206335713144869759111685568172943947629259597022507022751697912056036773 : Int) = (67265668147426783771297616493290922877660037315971773807578064525763848481759598141744465282748212912534542998491964893314748 : Int) * 1 * 66954225799600080599365873427363229532299419538713668206335713144869759111685568172943947629259597022507022751697912056036773 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS002G002082P03LogY ^ 2) * q11EdgeS002G002082P03LogH1)) = N3.frac (67265668147426783771297616493290922877660037315971773807578064525763848481759598141744465282748212912534542998491964893314748) (66954225799600080599365873427363229532299419538713668206335713144869759111685568172943947629259597022507022751697912056036773) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (66954225799600080599365873427363229532299419538713668206335713144869759111685568172943947629259597022507022751697912056036773 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (66954225799600080599365873427363229532299419538713668206335713144869759111685568172943947629259597022507022751697912056036773 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (67265668147426783771297616493290922877660037315971773807578064525763848481759598141744465282748212912534542998491964893314748 : Int) * 66954225799600080599365873427363229532299419538713668206335713144869759111685568172943947629259597022507022751697912056036773 = (67265668147426783771297616493290922877660037315971773807578064525763848481759598141744465282748212912534542998491964893314748 : Int) * 66954225799600080599365873427363229532299419538713668206335713144869759111685568172943947629259597022507022751697912056036773 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS002G002082P03LogY ^ 2) * q11EdgeS002G002082P03LogH1)) = q11EdgeS002G002082P03LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G002082P03LogY ^ 2) 0 5 q11EdgeS002G002082P03LogH1 q11EdgeS002G002082P03LogH0 q11EdgeS002G002082P03LogH1_exact hBridge32
theorem q11EdgeS002G002082P03LogP0_exact : (q11EdgeS002G002082P03LogY ^ 2) ^ (0 : Nat) = q11EdgeS002G002082P03LogP0 := by
  have hBridge1 : q11EdgeS002G002082P03LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS002G002082P03LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS002G002082P03LogP1_exact : (q11EdgeS002G002082P03LogY ^ 2) ^ (1 : Nat) = q11EdgeS002G002082P03LogP1 := by
  have hBridge1 : q11EdgeS002G002082P03LogP1 = N3.frac (53573682787411718648025) (3871305579537810940834009) := rfl
  have hBridge2 : q11EdgeS002G002082P03LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS002G002082P03LogY = N3.frac (-231459894555) (1967563360997) := rfl
  have hInt4 : (1967563360997 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1967563360997 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3871305579537810940834009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-231459894555 : Int) * (-231459894555 : Int) * (3871305579537810940834009 : Int) = (53573682787411718648025 : Int) * 1967563360997 * 1967563360997 := rfl
  have hBridge8 : (q11EdgeS002G002082P03LogY * q11EdgeS002G002082P03LogY) = N3.frac (53573682787411718648025) (3871305579537810940834009) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G002082P03LogY ^ 2) = (q11EdgeS002G002082P03LogY * q11EdgeS002G002082P03LogY) := pow_two q11EdgeS002G002082P03LogY
  have hBridge10 : (q11EdgeS002G002082P03LogY ^ 2) = N3.frac (53573682787411718648025) (3871305579537810940834009) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3871305579537810940834009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (3871305579537810940834009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (53573682787411718648025 : Int) * (3871305579537810940834009 : Int) = (53573682787411718648025 : Int) * 1 * 3871305579537810940834009 := rfl
  have hBridge15 : (q11EdgeS002G002082P03LogP0 * (q11EdgeS002G002082P03LogY ^ 2)) = N3.frac (53573682787411718648025) (3871305579537810940834009) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (3871305579537810940834009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (3871305579537810940834009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (53573682787411718648025 : Int) * 3871305579537810940834009 = (53573682787411718648025 : Int) * 3871305579537810940834009 := rfl
  have hBridge19 : (q11EdgeS002G002082P03LogP0 * (q11EdgeS002G002082P03LogY ^ 2)) = q11EdgeS002G002082P03LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G002082P03LogY ^ 2) 0 q11EdgeS002G002082P03LogP0 q11EdgeS002G002082P03LogP1 q11EdgeS002G002082P03LogP0_exact hBridge19
theorem q11EdgeS002G002082P03LogP2_exact : (q11EdgeS002G002082P03LogY ^ 2) ^ (2 : Nat) = q11EdgeS002G002082P03LogP2 := by
  have hBridge1 : q11EdgeS002G002082P03LogP2 = N3.frac (2870139487406214655862737220336481533836400625) (14987006890160586232685116517353183929212491012081) := rfl
  have hBridge2 : q11EdgeS002G002082P03LogP1 = N3.frac (53573682787411718648025) (3871305579537810940834009) := rfl
  have hBridge3 : q11EdgeS002G002082P03LogY = N3.frac (-231459894555) (1967563360997) := rfl
  have hInt4 : (1967563360997 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1967563360997 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3871305579537810940834009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-231459894555 : Int) * (-231459894555 : Int) * (3871305579537810940834009 : Int) = (53573682787411718648025 : Int) * 1967563360997 * 1967563360997 := rfl
  have hBridge8 : (q11EdgeS002G002082P03LogY * q11EdgeS002G002082P03LogY) = N3.frac (53573682787411718648025) (3871305579537810940834009) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G002082P03LogY ^ 2) = (q11EdgeS002G002082P03LogY * q11EdgeS002G002082P03LogY) := pow_two q11EdgeS002G002082P03LogY
  have hBridge10 : (q11EdgeS002G002082P03LogY ^ 2) = N3.frac (53573682787411718648025) (3871305579537810940834009) := hBridge9.trans hBridge8
  have hInt11 : (3871305579537810940834009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3871305579537810940834009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (14987006890160586232685116517353183929212491012081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (53573682787411718648025 : Int) * (53573682787411718648025 : Int) * (14987006890160586232685116517353183929212491012081 : Int) = (2870139487406214655862737220336481533836400625 : Int) * 3871305579537810940834009 * 3871305579537810940834009 := rfl
  have hBridge15 : (q11EdgeS002G002082P03LogP1 * (q11EdgeS002G002082P03LogY ^ 2)) = N3.frac (2870139487406214655862737220336481533836400625) (14987006890160586232685116517353183929212491012081) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (14987006890160586232685116517353183929212491012081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (14987006890160586232685116517353183929212491012081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (2870139487406214655862737220336481533836400625 : Int) * 14987006890160586232685116517353183929212491012081 = (2870139487406214655862737220336481533836400625 : Int) * 14987006890160586232685116517353183929212491012081 := rfl
  have hBridge19 : (q11EdgeS002G002082P03LogP1 * (q11EdgeS002G002082P03LogY ^ 2)) = q11EdgeS002G002082P03LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G002082P03LogY ^ 2) 1 q11EdgeS002G002082P03LogP1 q11EdgeS002G002082P03LogP2 q11EdgeS002G002082P03LogP1_exact hBridge19
theorem q11EdgeS002G002082P03LogP3_exact : (q11EdgeS002G002082P03LogY ^ 2) ^ (3 : Nat) = q11EdgeS002G002082P03LogP3 := by
  have hBridge1 : q11EdgeS002G002082P03LogP3 = N3.frac (153763942453925015335018706867939533905767316950295043031857265015625) (58019283394450293964387523986101812860116181034040406526466414382634662729) := rfl
  have hBridge2 : q11EdgeS002G002082P03LogP2 = N3.frac (2870139487406214655862737220336481533836400625) (14987006890160586232685116517353183929212491012081) := rfl
  have hBridge3 : q11EdgeS002G002082P03LogY = N3.frac (-231459894555) (1967563360997) := rfl
  have hInt4 : (1967563360997 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1967563360997 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3871305579537810940834009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-231459894555 : Int) * (-231459894555 : Int) * (3871305579537810940834009 : Int) = (53573682787411718648025 : Int) * 1967563360997 * 1967563360997 := rfl
  have hBridge8 : (q11EdgeS002G002082P03LogY * q11EdgeS002G002082P03LogY) = N3.frac (53573682787411718648025) (3871305579537810940834009) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G002082P03LogY ^ 2) = (q11EdgeS002G002082P03LogY * q11EdgeS002G002082P03LogY) := pow_two q11EdgeS002G002082P03LogY
  have hBridge10 : (q11EdgeS002G002082P03LogY ^ 2) = N3.frac (53573682787411718648025) (3871305579537810940834009) := hBridge9.trans hBridge8
  have hInt11 : (14987006890160586232685116517353183929212491012081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3871305579537810940834009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (58019283394450293964387523986101812860116181034040406526466414382634662729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (2870139487406214655862737220336481533836400625 : Int) * (53573682787411718648025 : Int) * (58019283394450293964387523986101812860116181034040406526466414382634662729 : Int) = (153763942453925015335018706867939533905767316950295043031857265015625 : Int) * 14987006890160586232685116517353183929212491012081 * 3871305579537810940834009 := rfl
  have hBridge15 : (q11EdgeS002G002082P03LogP2 * (q11EdgeS002G002082P03LogY ^ 2)) = N3.frac (153763942453925015335018706867939533905767316950295043031857265015625) (58019283394450293964387523986101812860116181034040406526466414382634662729) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (58019283394450293964387523986101812860116181034040406526466414382634662729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (58019283394450293964387523986101812860116181034040406526466414382634662729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (153763942453925015335018706867939533905767316950295043031857265015625 : Int) * 58019283394450293964387523986101812860116181034040406526466414382634662729 = (153763942453925015335018706867939533905767316950295043031857265015625 : Int) * 58019283394450293964387523986101812860116181034040406526466414382634662729 := rfl
  have hBridge19 : (q11EdgeS002G002082P03LogP2 * (q11EdgeS002G002082P03LogY ^ 2)) = q11EdgeS002G002082P03LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G002082P03LogY ^ 2) 2 q11EdgeS002G002082P03LogP2 q11EdgeS002G002082P03LogP3 q11EdgeS002G002082P03LogP2_exact hBridge19
theorem q11EdgeS002G002082P03LogP4_exact : (q11EdgeS002G002082P03LogY ^ 2) ^ (4 : Nat) = q11EdgeS002G002082P03LogP4 := by
  have hBridge1 : q11EdgeS002G002082P03LogP4 = N3.frac (8237700677168408617144526642622392184193961235244326048932242992650421818703882255500390625) (224610375525720886051407756830177942605564555627382573370117520215619453145847060522713207687950561) := rfl
  have hBridge2 : q11EdgeS002G002082P03LogP3 = N3.frac (153763942453925015335018706867939533905767316950295043031857265015625) (58019283394450293964387523986101812860116181034040406526466414382634662729) := rfl
  have hBridge3 : q11EdgeS002G002082P03LogY = N3.frac (-231459894555) (1967563360997) := rfl
  have hInt4 : (1967563360997 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1967563360997 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3871305579537810940834009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-231459894555 : Int) * (-231459894555 : Int) * (3871305579537810940834009 : Int) = (53573682787411718648025 : Int) * 1967563360997 * 1967563360997 := rfl
  have hBridge8 : (q11EdgeS002G002082P03LogY * q11EdgeS002G002082P03LogY) = N3.frac (53573682787411718648025) (3871305579537810940834009) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G002082P03LogY ^ 2) = (q11EdgeS002G002082P03LogY * q11EdgeS002G002082P03LogY) := pow_two q11EdgeS002G002082P03LogY
  have hBridge10 : (q11EdgeS002G002082P03LogY ^ 2) = N3.frac (53573682787411718648025) (3871305579537810940834009) := hBridge9.trans hBridge8
  have hInt11 : (58019283394450293964387523986101812860116181034040406526466414382634662729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3871305579537810940834009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (224610375525720886051407756830177942605564555627382573370117520215619453145847060522713207687950561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (153763942453925015335018706867939533905767316950295043031857265015625 : Int) * (53573682787411718648025 : Int) * (224610375525720886051407756830177942605564555627382573370117520215619453145847060522713207687950561 : Int) = (8237700677168408617144526642622392184193961235244326048932242992650421818703882255500390625 : Int) * 58019283394450293964387523986101812860116181034040406526466414382634662729 * 3871305579537810940834009 := rfl
  have hBridge15 : (q11EdgeS002G002082P03LogP3 * (q11EdgeS002G002082P03LogY ^ 2)) = N3.frac (8237700677168408617144526642622392184193961235244326048932242992650421818703882255500390625) (224610375525720886051407756830177942605564555627382573370117520215619453145847060522713207687950561) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (224610375525720886051407756830177942605564555627382573370117520215619453145847060522713207687950561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (224610375525720886051407756830177942605564555627382573370117520215619453145847060522713207687950561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (8237700677168408617144526642622392184193961235244326048932242992650421818703882255500390625 : Int) * 224610375525720886051407756830177942605564555627382573370117520215619453145847060522713207687950561 = (8237700677168408617144526642622392184193961235244326048932242992650421818703882255500390625 : Int) * 224610375525720886051407756830177942605564555627382573370117520215619453145847060522713207687950561 := rfl
  have hBridge19 : (q11EdgeS002G002082P03LogP3 * (q11EdgeS002G002082P03LogY ^ 2)) = q11EdgeS002G002082P03LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G002082P03LogY ^ 2) 3 q11EdgeS002G002082P03LogP3 q11EdgeS002G002082P03LogP4 q11EdgeS002G002082P03LogP3_exact hBridge19
theorem q11EdgeS002G002082P03LogP5_exact : (q11EdgeS002G002082P03LogY ^ 2) ^ (5 : Nat) = q11EdgeS002G002082P03LogP5 := by
  have hBridge1 : q11EdgeS002G002082P03LogP5 = N3.frac (441323962976267031618136604266213657044444438148621872681241079046075943976750223124218737358392080322984384765625) (869535399994806241550206148407314669250641812191086600082281988894412455995916469778492826354020740552039256515557299429049) := rfl
  have hBridge2 : q11EdgeS002G002082P03LogP4 = N3.frac (8237700677168408617144526642622392184193961235244326048932242992650421818703882255500390625) (224610375525720886051407756830177942605564555627382573370117520215619453145847060522713207687950561) := rfl
  have hBridge3 : q11EdgeS002G002082P03LogY = N3.frac (-231459894555) (1967563360997) := rfl
  have hInt4 : (1967563360997 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1967563360997 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3871305579537810940834009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-231459894555 : Int) * (-231459894555 : Int) * (3871305579537810940834009 : Int) = (53573682787411718648025 : Int) * 1967563360997 * 1967563360997 := rfl
  have hBridge8 : (q11EdgeS002G002082P03LogY * q11EdgeS002G002082P03LogY) = N3.frac (53573682787411718648025) (3871305579537810940834009) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G002082P03LogY ^ 2) = (q11EdgeS002G002082P03LogY * q11EdgeS002G002082P03LogY) := pow_two q11EdgeS002G002082P03LogY
  have hBridge10 : (q11EdgeS002G002082P03LogY ^ 2) = N3.frac (53573682787411718648025) (3871305579537810940834009) := hBridge9.trans hBridge8
  have hInt11 : (224610375525720886051407756830177942605564555627382573370117520215619453145847060522713207687950561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3871305579537810940834009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (869535399994806241550206148407314669250641812191086600082281988894412455995916469778492826354020740552039256515557299429049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (8237700677168408617144526642622392184193961235244326048932242992650421818703882255500390625 : Int) * (53573682787411718648025 : Int) * (869535399994806241550206148407314669250641812191086600082281988894412455995916469778492826354020740552039256515557299429049 : Int) = (441323962976267031618136604266213657044444438148621872681241079046075943976750223124218737358392080322984384765625 : Int) * 224610375525720886051407756830177942605564555627382573370117520215619453145847060522713207687950561 * 3871305579537810940834009 := rfl
  have hBridge15 : (q11EdgeS002G002082P03LogP4 * (q11EdgeS002G002082P03LogY ^ 2)) = N3.frac (441323962976267031618136604266213657044444438148621872681241079046075943976750223124218737358392080322984384765625) (869535399994806241550206148407314669250641812191086600082281988894412455995916469778492826354020740552039256515557299429049) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (869535399994806241550206148407314669250641812191086600082281988894412455995916469778492826354020740552039256515557299429049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (869535399994806241550206148407314669250641812191086600082281988894412455995916469778492826354020740552039256515557299429049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (441323962976267031618136604266213657044444438148621872681241079046075943976750223124218737358392080322984384765625 : Int) * 869535399994806241550206148407314669250641812191086600082281988894412455995916469778492826354020740552039256515557299429049 = (441323962976267031618136604266213657044444438148621872681241079046075943976750223124218737358392080322984384765625 : Int) * 869535399994806241550206148407314669250641812191086600082281988894412455995916469778492826354020740552039256515557299429049 := rfl
  have hBridge19 : (q11EdgeS002G002082P03LogP4 * (q11EdgeS002G002082P03LogY ^ 2)) = q11EdgeS002G002082P03LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G002082P03LogY ^ 2) 4 q11EdgeS002G002082P03LogP4 q11EdgeS002G002082P03LogP5 q11EdgeS002G002082P03LogP4_exact hBridge19
theorem q11EdgeS002G002082P03LogP6_exact : (q11EdgeS002G002082P03LogY ^ 2) ^ (6 : Nat) = q11EdgeS002G002082P03LogP6 := by
  have hBridge1 : q11EdgeS002G002082P03LogP6 = N3.frac (23643349998973963666693773570410680494844524224084839449646492065725329438565942301123949976337984073776159681786395428025764531494140625) (3366237245605535625497017760229591028056312681638536637575530393813487080864480873654176683661549839749024804446167908844449612481452733735581727441) := rfl
  have hBridge2 : q11EdgeS002G002082P03LogP5 = N3.frac (441323962976267031618136604266213657044444438148621872681241079046075943976750223124218737358392080322984384765625) (869535399994806241550206148407314669250641812191086600082281988894412455995916469778492826354020740552039256515557299429049) := rfl
  have hBridge3 : q11EdgeS002G002082P03LogY = N3.frac (-231459894555) (1967563360997) := rfl
  have hInt4 : (1967563360997 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1967563360997 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3871305579537810940834009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-231459894555 : Int) * (-231459894555 : Int) * (3871305579537810940834009 : Int) = (53573682787411718648025 : Int) * 1967563360997 * 1967563360997 := rfl
  have hBridge8 : (q11EdgeS002G002082P03LogY * q11EdgeS002G002082P03LogY) = N3.frac (53573682787411718648025) (3871305579537810940834009) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G002082P03LogY ^ 2) = (q11EdgeS002G002082P03LogY * q11EdgeS002G002082P03LogY) := pow_two q11EdgeS002G002082P03LogY
  have hBridge10 : (q11EdgeS002G002082P03LogY ^ 2) = N3.frac (53573682787411718648025) (3871305579537810940834009) := hBridge9.trans hBridge8
  have hInt11 : (869535399994806241550206148407314669250641812191086600082281988894412455995916469778492826354020740552039256515557299429049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3871305579537810940834009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (3366237245605535625497017760229591028056312681638536637575530393813487080864480873654176683661549839749024804446167908844449612481452733735581727441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (441323962976267031618136604266213657044444438148621872681241079046075943976750223124218737358392080322984384765625 : Int) * (53573682787411718648025 : Int) * (3366237245605535625497017760229591028056312681638536637575530393813487080864480873654176683661549839749024804446167908844449612481452733735581727441 : Int) = (23643349998973963666693773570410680494844524224084839449646492065725329438565942301123949976337984073776159681786395428025764531494140625 : Int) * 869535399994806241550206148407314669250641812191086600082281988894412455995916469778492826354020740552039256515557299429049 * 3871305579537810940834009 := rfl
  have hBridge15 : (q11EdgeS002G002082P03LogP5 * (q11EdgeS002G002082P03LogY ^ 2)) = N3.frac (23643349998973963666693773570410680494844524224084839449646492065725329438565942301123949976337984073776159681786395428025764531494140625) (3366237245605535625497017760229591028056312681638536637575530393813487080864480873654176683661549839749024804446167908844449612481452733735581727441) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (3366237245605535625497017760229591028056312681638536637575530393813487080864480873654176683661549839749024804446167908844449612481452733735581727441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (3366237245605535625497017760229591028056312681638536637575530393813487080864480873654176683661549839749024804446167908844449612481452733735581727441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (23643349998973963666693773570410680494844524224084839449646492065725329438565942301123949976337984073776159681786395428025764531494140625 : Int) * 3366237245605535625497017760229591028056312681638536637575530393813487080864480873654176683661549839749024804446167908844449612481452733735581727441 = (23643349998973963666693773570410680494844524224084839449646492065725329438565942301123949976337984073776159681786395428025764531494140625 : Int) * 3366237245605535625497017760229591028056312681638536637575530393813487080864480873654176683661549839749024804446167908844449612481452733735581727441 := rfl
  have hBridge19 : (q11EdgeS002G002082P03LogP5 * (q11EdgeS002G002082P03LogY ^ 2)) = q11EdgeS002G002082P03LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G002082P03LogY ^ 2) 5 q11EdgeS002G002082P03LogP5 q11EdgeS002G002082P03LogP6 q11EdgeS002G002082P03LogP5_exact hBridge19
def q11EdgeS002G002082P03LogPositive : QI := ⟨((1264355126857 : Rat) / 1099511627776), ((1264355126863 : Rat) / 1099511627776)⟩
theorem q11EdgeS002G002082P03LogPositive_exact : logPos q11EdgeS002G002082P03LogArgument q11EdgeS002G002082P03LogK = q11EdgeS002G002082P03LogPositive := by
  refine q11LogPos082_exact q11EdgeS002G002082P03LogArgument q11EdgeS002G002082P03LogK q11EdgeS002G002082P03LogDown q11EdgeS002G002082P03LogUp q11EdgeS002G002082P03LogY q11EdgeS002G002082P03LogH0 q11EdgeS002G002082P03LogP6 q11EdgeS002G002082P03LogPositive
    q11EdgeS002G002082P03LogDown_exact q11EdgeS002G002082P03LogUp_exact q11EdgeS002G002082P03LogY_exact q11EdgeS002G002082P03LogH0_exact q11EdgeS002G002082P03LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G002082P03LogDown = N3.frac (868051733221) (1099511627776) := rfl
  have hBridge5 : q11EdgeS002G002082P03LogUp = N3.frac (434025866611) (549755813888) := rfl
  have hBridge6 : q11EdgeS002G002082P03LogY = N3.frac (-231459894555) (1967563360997) := rfl
  have hBridge7 : q11EdgeS002G002082P03LogH0 = N3.frac (67265668147426783771297616493290922877660037315971773807578064525763848481759598141744465282748212912534542998491964893314748) (66954225799600080599365873427363229532299419538713668206335713144869759111685568172943947629259597022507022751697912056036773) := rfl
  have hBridge8 : q11EdgeS002G002082P03LogP6 = N3.frac (23643349998973963666693773570410680494844524224084839449646492065725329438565942301123949976337984073776159681786395428025764531494140625) (3366237245605535625497017760229591028056312681638536637575530393813487080864480873654176683661549839749024804446167908844449612481452733735581727441) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt11 : (0 : Int) * 1099511627776 < (868051733221 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 868051733220 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS002G002082P03LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1967563360997 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1967563360996 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-231459894555 : Int) * 1 < (0 : Int) * 1967563360997 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 231459894554 rfl
  have hBridge16 : q11EdgeS002G002082P03LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS002G002082P03LogY) = N3.frac (231459894555) (1967563360997) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-231459894555) (1967563360997))
  have hInt18 : (1967563360997 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (66954225799600080599365873427363229532299419538713668206335713144869759111685568172943947629259597022507022751697912056036773 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (131736681547213184362560412147645287646103414277343636374080596245032816005613821612217166157515162816221731540366691233403039687305942681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-231459894555 : Int) * (67265668147426783771297616493290922877660037315971773807578064525763848481759598141744465282748212912534542998491964893314748 : Int) * (131736681547213184362560412147645287646103414277343636374080596245032816005613821612217166157515162816221731540366691233403039687305942681 : Int) = (-15569304456575025566287331549059945874201829402292191982858329675064286450419073426747347878099759621349934760226063718221393396506397140 : Int) * 1967563360997 * 66954225799600080599365873427363229532299419538713668206335713144869759111685568172943947629259597022507022751697912056036773 := rfl
  have hBridge22 : (q11EdgeS002G002082P03LogY * q11EdgeS002G002082P03LogH0) = N3.frac (-15569304456575025566287331549059945874201829402292191982858329675064286450419073426747347878099759621349934760226063718221393396506397140) (131736681547213184362560412147645287646103414277343636374080596245032816005613821612217166157515162816221731540366691233403039687305942681) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (131736681547213184362560412147645287646103414277343636374080596245032816005613821612217166157515162816221731540366691233403039687305942681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (131736681547213184362560412147645287646103414277343636374080596245032816005613821612217166157515162816221731540366691233403039687305942681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-15569304456575025566287331549059945874201829402292191982858329675064286450419073426747347878099759621349934760226063718221393396506397140 : Int) * (131736681547213184362560412147645287646103414277343636374080596245032816005613821612217166157515162816221731540366691233403039687305942681 : Int) = (-31138608913150051132574663098119891748403658804584383965716659350128572900838146853494695756199519242699869520452127436442786793012794280 : Int) * 1 * 131736681547213184362560412147645287646103414277343636374080596245032816005613821612217166157515162816221731540366691233403039687305942681 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS002G002082P03LogY * q11EdgeS002G002082P03LogH0)) = N3.frac (-31138608913150051132574663098119891748403658804584383965716659350128572900838146853494695756199519242699869520452127436442786793012794280) (131736681547213184362560412147645287646103414277343636374080596245032816005613821612217166157515162816221731540366691233403039687305942681) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (1967563360997 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (3366237245605535625497017760229591028056312681638536637575530393813487080864480873654176683661549839749024804446167908844449612481452733735581727441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (6623285068876911443771332952917535201537235104067473195704833863096591656774356312044634784771990259114617991189222799882988402002621342113974910732793144018677 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (231459894555 : Int) * (23643349998973963666693773570410680494844524224084839449646492065725329438565942301123949976337984073776159681786395428025764531494140625 : Int) * (6623285068876911443771332952917535201537235104067473195704833863096591656774356312044634784771990259114617991189222799882988402002621342113974910732793144018677 : Int) = (5472487297689472988483341996082301975382508798025820130389281285558428881443110355432363519508284538757499260619121439804377550282892765662841796875 : Int) * 1967563360997 * 3366237245605535625497017760229591028056312681638536637575530393813487080864480873654176683661549839749024804446167908844449612481452733735581727441 := rfl
  have hBridge32 : ((-q11EdgeS002G002082P03LogY) * q11EdgeS002G002082P03LogP6) = N3.frac (5472487297689472988483341996082301975382508798025820130389281285558428881443110355432363519508284538757499260619121439804377550282892765662841796875) (6623285068876911443771332952917535201537235104067473195704833863096591656774356312044634784771990259114617991189222799882988402002621342113974910732793144018677) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (1967563360997 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1967563360997 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (3871305579537810940834009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-231459894555 : Int) * (-231459894555 : Int) * (3871305579537810940834009 : Int) = (53573682787411718648025 : Int) * 1967563360997 * 1967563360997 := rfl
  have hBridge37 : (q11EdgeS002G002082P03LogY * q11EdgeS002G002082P03LogY) = N3.frac (53573682787411718648025) (3871305579537810940834009) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS002G002082P03LogY ^ 2) = (q11EdgeS002G002082P03LogY * q11EdgeS002G002082P03LogY) := pow_two q11EdgeS002G002082P03LogY
  have hBridge39 : (q11EdgeS002G002082P03LogY ^ 2) = N3.frac (53573682787411718648025) (3871305579537810940834009) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (3871305579537810940834009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (3871305579537810940834009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 3871305579537810940834009 - (53573682787411718648025 : Int) * 1) * (3871305579537810940834009 : Int) = (3817731896750399222185984 : Int) * 1 * 3871305579537810940834009 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS002G002082P03LogY ^ 2)) = N3.frac (3817731896750399222185984) (3871305579537810940834009) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (6623285068876911443771332952917535201537235104067473195704833863096591656774356312044634784771990259114617991189222799882988402002621342113974910732793144018677 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (3871305579537810940834009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (6531627676816175418429438421787741195126007447734889160010240705481533408912947453695241053772987342409007737287565519822630837047340049087586841207829904228352 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (3817731896750399222185984 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (5472487297689472988483341996082301975382508798025820130389281285558428881443110355432363519508284538757499260619121439804377550282892765662841796875 : Int) * 3871305579537810940834009 * (6531627676816175418429438421787741195126007447734889160010240705481533408912947453695241053772987342409007737287565519822630837047340049087586841207829904228352 : Int) = (5472487297689472988483341996082301975382508798025820130389281285558428881443110355432363519508284538757499260619121439804377550282892765662841796875 : Int) * 6623285068876911443771332952917535201537235104067473195704833863096591656774356312044634784771990259114617991189222799882988402002621342113974910732793144018677 * (3817731896750399222185984 : Int) := rfl
  have hBridge50 : (((-q11EdgeS002G002082P03LogY) * q11EdgeS002G002082P03LogP6) / ((1 : Rat) - (q11EdgeS002G002082P03LogY ^ 2))) = N3.frac (5472487297689472988483341996082301975382508798025820130389281285558428881443110355432363519508284538757499260619121439804377550282892765662841796875) (6531627676816175418429438421787741195126007447734889160010240705481533408912947453695241053772987342409007737287565519822630837047340049087586841207829904228352) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (6531627676816175418429438421787741195126007447734889160010240705481533408912947453695241053772987342409007737287565519822630837047340049087586841207829904228352 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (3265813838408087709214719210893870597563003723867444580005120352740766704456473726847620526886493671204503868643782759911315418523670024543793420603914952114176 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (5472487297689472988483341996082301975382508798025820130389281285558428881443110355432363519508284538757499260619121439804377550282892765662841796875 : Int) * (3265813838408087709214719210893870597563003723867444580005120352740766704456473726847620526886493671204503868643782759911315418523670024543793420603914952114176 : Int) = (5472487297689472988483341996082301975382508798025820130389281285558428881443110355432363519508284538757499260619121439804377550282892765662841796875 : Int) * 1 * 6531627676816175418429438421787741195126007447734889160010240705481533408912947453695241053772987342409007737287565519822630837047340049087586841207829904228352 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS002G002082P03LogY) * q11EdgeS002G002082P03LogP6) / ((1 : Rat) - (q11EdgeS002G002082P03LogY ^ 2)))) = N3.frac (5472487297689472988483341996082301975382508798025820130389281285558428881443110355432363519508284538757499260619121439804377550282892765662841796875) (3265813838408087709214719210893870597563003723867444580005120352740766704456473726847620526886493671204503868643782759911315418523670024543793420603914952114176) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge61 : (q11EdgeS002G002082P03LogK : Rat) = (2 : Rat) := by simp only [q11EdgeS002G002082P03LogK, Int.cast_ofNat]
  have hBridge62 : (q11EdgeS002G002082P03LogK : Rat) = N3.frac (2) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (2 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS002G002082P03LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((434025866611 : Int) * 1099511627776 - (868051733221 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := rfl
  have hBridge71 : (q11EdgeS002G002082P03LogUp - q11EdgeS002G002082P03LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (868051733221 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (868051733221 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 1099511627776 * (868051733221 : Int) = (1 : Int) * 1099511627776 * (868051733221 : Int) := rfl
  have hBridge77 : ((q11EdgeS002G002082P03LogUp - q11EdgeS002G002082P03LogDown) / q11EdgeS002G002082P03LogDown) = N3.frac (1) (868051733221) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (131736681547213184362560412147645287646103414277343636374080596245032816005613821612217166157515162816221731540366691233403039687305942681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (3265813838408087709214719210893870597563003723867444580005120352740766704456473726847620526886493671204503868643782759911315418523670024543793420603914952114176 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (251467665557422753609533379238828036012351286737793232660394267161039036243148476967266780570260012682746797885571272513171287226322591889872093386501451312791552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-31138608913150051132574663098119891748403658804584383965716659350128572900838146853494695756199519242699869520452127436442786793012794280 : Int) * 3265813838408087709214719210893870597563003723867444580005120352740766704456473726847620526886493671204503868643782759911315418523670024543793420603914952114176 - (5472487297689472988483341996082301975382508798025820130389281285558428881443110355432363519508284538757499260619121439804377550282892765662841796875 : Int) * 131736681547213184362560412147645287646103414277343636374080596245032816005613821612217166157515162816221731540366691233403039687305942681) * (251467665557422753609533379238828036012351286737793232660394267161039036243148476967266780570260012682746797885571272513171287226322591889872093386501451312791552 : Int) = (-59439430234505997497543370865310234091463286188969497650086057519983655849361195150597259549584488957852255627126994397891383334992829463856985744290909664045135 : Int) * 131736681547213184362560412147645287646103414277343636374080596245032816005613821612217166157515162816221731540366691233403039687305942681 * 3265813838408087709214719210893870597563003723867444580005120352740766704456473726847620526886493671204503868643782759911315418523670024543793420603914952114176 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS002G002082P03LogY * q11EdgeS002G002082P03LogH0)) - ((2 : Rat) * (((-q11EdgeS002G002082P03LogY) * q11EdgeS002G002082P03LogP6) / ((1 : Rat) - (q11EdgeS002G002082P03LogY ^ 2))))) = N3.frac (-59439430234505997497543370865310234091463286188969497650086057519983655849361195150597259549584488957852255627126994397891383334992829463856985744290909664045135) (251467665557422753609533379238828036012351286737793232660394267161039036243148476967266780570260012682746797885571272513171287226322591889872093386501451312791552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (2 : Int) * (693147180559945309417 : Int) * (500000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS002G002082P03LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (251467665557422753609533379238828036012351286737793232660394267161039036243148476967266780570260012682746797885571272513171287226322591889872093386501451312791552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (119909127024375321202055635089315431600738185280701271372029431896705167886327970965989485058908468572019003813539158112130778897439285225807234471560216576000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-59439430234505997497543370865310234091463286188969497650086057519983655849361195150597259549584488957852255627126994397891383334992829463856985744290909664045135 : Int) * 500000000000000000000 + (693147180559945309417 : Int) * 251467665557422753609533379238828036012351286737793232660394267161039036243148476967266780570260012682746797885571272513171287226322591889872093386501451312791552) * (119909127024375321202055635089315431600738185280701271372029431896705167886327970965989485058908468572019003813539158112130778897439285225807234471560216576000000000000000000000 : Int) = (137886417642465449125702815106940655002635254900530328657803416653291820453526047584764998118277330785831199936516945869515100934594378700914957658993263560489911292156206545509 : Int) * 251467665557422753609533379238828036012351286737793232660394267161039036243148476967266780570260012682746797885571272513171287226322591889872093386501451312791552 * 500000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS002G002082P03LogY * q11EdgeS002G002082P03LogH0)) - ((2 : Rat) * (((-q11EdgeS002G002082P03LogY) * q11EdgeS002G002082P03LogP6) / ((1 : Rat) - (q11EdgeS002G002082P03LogY ^ 2))))) + ((q11EdgeS002G002082P03LogK : Rat) * L2.lo)) = N3.frac (137886417642465449125702815106940655002635254900530328657803416653291820453526047584764998118277330785831199936516945869515100934594378700914957658993263560489911292156206545509) (119909127024375321202055635089315431600738185280701271372029431896705167886327970965989485058908468572019003813539158112130778897439285225807234471560216576000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (131736681547213184362560412147645287646103414277343636374080596245032816005613821612217166157515162816221731540366691233403039687305942681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (3265813838408087709214719210893870597563003723867444580005120352740766704456473726847620526886493671204503868643782759911315418523670024543793420603914952114176 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (251467665557422753609533379238828036012351286737793232660394267161039036243148476967266780570260012682746797885571272513171287226322591889872093386501451312791552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-31138608913150051132574663098119891748403658804584383965716659350128572900838146853494695756199519242699869520452127436442786793012794280 : Int) * 3265813838408087709214719210893870597563003723867444580005120352740766704456473726847620526886493671204503868643782759911315418523670024543793420603914952114176 + (5472487297689472988483341996082301975382508798025820130389281285558428881443110355432363519508284538757499260619121439804377550282892765662841796875 : Int) * 131736681547213184362560412147645287646103414277343636374080596245032816005613821612217166157515162816221731540366691233403039687305942681) * (251467665557422753609533379238828036012351286737793232660394267161039036243148476967266780570260012682746797885571272513171287226322591889872093386501451312791552 : Int) = (-59439430233663234453699192025083799424066611684760591295190081219903706531385197102855020554847904975847979808158339511756038633262955321113420258378832027326385 : Int) * 131736681547213184362560412147645287646103414277343636374080596245032816005613821612217166157515162816221731540366691233403039687305942681 * 3265813838408087709214719210893870597563003723867444580005120352740766704456473726847620526886493671204503868643782759911315418523670024543793420603914952114176 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS002G002082P03LogY * q11EdgeS002G002082P03LogH0)) + ((2 : Rat) * (((-q11EdgeS002G002082P03LogY) * q11EdgeS002G002082P03LogP6) / ((1 : Rat) - (q11EdgeS002G002082P03LogY ^ 2))))) = N3.frac (-59439430233663234453699192025083799424066611684760591295190081219903706531385197102855020554847904975847979808158339511756038633262955321113420258378832027326385) (251467665557422753609533379238828036012351286737793232660394267161039036243148476967266780570260012682746797885571272513171287226322591889872093386501451312791552) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (251467665557422753609533379238828036012351286737793232660394267161039036243148476967266780570260012682746797885571272513171287226322591889872093386501451312791552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (868051733221 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (251467665557422753609533379238828036012351286737793232660394267161039036243148476967266780570260012682746797885571272513171287226322591889872093386501451312791552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-59439430233663234453699192025083799424066611684760591295190081219903706531385197102855020554847904975847979808158339511756038633262955321113420258378832027326385 : Int) * 868051733221 + (1 : Int) * 251467665557422753609533379238828036012351286737793232660394267161039036243148476967266780570260012682746797885571272513171287226322591889872093386501451312791552) * (251467665557422753609533379238828036012351286737793232660394267161039036243148476967266780570260012682746797885571272513171287226322591889872093386501451312791552 : Int) = (-59439430233373542427367622204013865048643421856230145478278654459209745733719611773093281436138119005827461096391408262987850912203014990492508084216223100311473 : Int) * 251467665557422753609533379238828036012351286737793232660394267161039036243148476967266780570260012682746797885571272513171287226322591889872093386501451312791552 * 868051733221 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS002G002082P03LogY * q11EdgeS002G002082P03LogH0)) + ((2 : Rat) * (((-q11EdgeS002G002082P03LogY) * q11EdgeS002G002082P03LogP6) / ((1 : Rat) - (q11EdgeS002G002082P03LogY ^ 2))))) + ((q11EdgeS002G002082P03LogUp - q11EdgeS002G002082P03LogDown) / q11EdgeS002G002082P03LogDown)) = N3.frac (-59439430233373542427367622204013865048643421856230145478278654459209745733719611773093281436138119005827461096391408262987850912203014990492508084216223100311473) (251467665557422753609533379238828036012351286737793232660394267161039036243148476967266780570260012682746797885571272513171287226322591889872093386501451312791552) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (2 : Int) * (693147180559945309418 : Int) * (250000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS002G002082P03LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (250000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (251467665557422753609533379238828036012351286737793232660394267161039036243148476967266780570260012682746797885571272513171287226322591889872093386501451312791552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (119909127024375321202055635089315431600738185280701271372029431896705167886327970965989485058908468572019003813539158112130778897439285225807234471560216576000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-59439430233373542427367622204013865048643421856230145478278654459209745733719611773093281436138119005827461096391408262987850912203014990492508084216223100311473 : Int) * 250000000000000000000 + (346573590279972654709 : Int) * 251467665557422753609533379238828036012351286737793232660394267161039036243148476967266780570260012682746797885571272513171287226322591889872093386501451312791552) * (119909127024375321202055635089315431600738185280701271372029431896705167886327970965989485058908468572019003813539158112130778897439285225807234471560216576000000000000000000000 : Int) = (137886417643005445783397957849293719801962595546900743507958343732611534323079790905147143134915450915397072172709699737746409880517686605344784507274805264435741726370323072411 : Int) * 251467665557422753609533379238828036012351286737793232660394267161039036243148476967266780570260012682746797885571272513171287226322591889872093386501451312791552 * 250000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS002G002082P03LogY * q11EdgeS002G002082P03LogH0)) + ((2 : Rat) * (((-q11EdgeS002G002082P03LogY) * q11EdgeS002G002082P03LogP6) / ((1 : Rat) - (q11EdgeS002G002082P03LogY ^ 2))))) + ((q11EdgeS002G002082P03LogUp - q11EdgeS002G002082P03LogDown) / q11EdgeS002G002082P03LogDown)) + ((q11EdgeS002G002082P03LogK : Rat) * L2.hi)) = N3.frac (137886417643005445783397957849293719801962595546900743507958343732611534323079790905147143134915450915397072172709699737746409880517686605344784507274805264435741726370323072411) (119909127024375321202055635089315431600738185280701271372029431896705167886327970965989485058908468572019003813539158112130778897439285225807234471560216576000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (119909127024375321202055635089315431600738185280701271372029431896705167886327970965989485058908468572019003813539158112130778897439285225807234471560216576000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (1264355126857 : Int) * 119909127024375321202055635089315431600738185280701271372029431896705167886327970965989485058908468572019003813539158112130778897439285225807234471560216576000000000000000000000 ≤ (137886417642465449125702815106940655002635254900530328657803416653291820453526047584764998118277330785831199936516945869515100934594378700914957658993263560489911292156206545509 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 52364180435244045734770050540091859861756508694241121778931072357070852129548205272362050002974672084985987798536740962738171611477525667940555149973623232514159713866412457984 rfl
  have hInt115 : (137886417642465449125702815106940655002635254900530328657803416653291820453526047584764998118277330785831199936516945869515100934594378700914957658993263560489911292156206545509 : Int) * 1099511627776 < ((1264355126857 : Int)+1) * 119909127024375321202055635089315431600738185280701271372029431896705167886327970965989485058908468572019003813539158112130778897439285225807234471560216576000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 67544946589131275467285584549223571738981676586460149593098359539634315756779765693627435055933796487033016015002417149392607285961759557866679321586593343485840286133587542015 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS002G002082P03LogY * q11EdgeS002G002082P03LogH0)) - ((2 : Rat) * (((-q11EdgeS002G002082P03LogY) * q11EdgeS002G002082P03LogP6) / ((1 : Rat) - (q11EdgeS002G002082P03LogY ^ 2))))) + ((q11EdgeS002G002082P03LogK : Rat) * L2.lo))) = N3.frac (1264355126857) 1099511627776 := root129_rdn_cert (1264355126857 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (119909127024375321202055635089315431600738185280701271372029431896705167886327970965989485058908468572019003813539158112130778897439285225807234471560216576000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((1264355126863 : Int)-1) * 119909127024375321202055635089315431600738185280701271372029431896705167886327970965989485058908468572019003813539158112130778897439285225807234471560216576000000000000000000000 < (137886417643005445783397957849293719801962595546900743507958343732611534323079790905147143134915450915397072172709699737746409880517686605344784507274805264435741726370323072411 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 46551149409353312737782729104325805810048400432981763688183976313145057605367696052680691500036535858430915285968063621371310382367458658770090032481243203358305525628126887935 rfl
  have hInt119 : (137886417643005445783397957849293719801962595546900743507958343732611534323079790905147143134915450915397072172709699737746409880517686605344784507274805264435741726370323072411 : Int) * 1099511627776 ≤ (1264355126863 : Int) * 119909127024375321202055635089315431600738185280701271372029431896705167886327970965989485058908468572019003813539158112130778897439285225807234471560216576000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 73357977615022008464272905984989625790689784847719507683845455583560110280960274913308793558871932713588088527571094490759468515071826567037144439078973372641694474371873112064 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS002G002082P03LogY * q11EdgeS002G002082P03LogH0)) + ((2 : Rat) * (((-q11EdgeS002G002082P03LogY) * q11EdgeS002G002082P03LogP6) / ((1 : Rat) - (q11EdgeS002G002082P03LogY ^ 2))))) + ((q11EdgeS002G002082P03LogUp - q11EdgeS002G002082P03LogDown) / q11EdgeS002G002082P03LogDown)) + ((q11EdgeS002G002082P03LogK : Rat) * L2.hi))) = N3.frac (1264355126863) 1099511627776 := root129_rup_cert (1264355126863 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS002G002082P03LogPositive.lo = N3.frac (1264355126857) (1099511627776) := rfl
  have hBridge122 : q11EdgeS002G002082P03LogPositive.hi = N3.frac (1264355126863) (1099511627776) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (1264355126857 : Int) * 1099511627776 = (1264355126857 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS002G002082P03LogY * q11EdgeS002G002082P03LogH0)) - ((2 : Rat) * (((-q11EdgeS002G002082P03LogY) * q11EdgeS002G002082P03LogP6) / ((1 : Rat) - (q11EdgeS002G002082P03LogY ^ 2))))) + ((q11EdgeS002G002082P03LogK : Rat) * L2.lo))) = q11EdgeS002G002082P03LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (1264355126863 : Int) * 1099511627776 = (1264355126863 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS002G002082P03LogY * q11EdgeS002G002082P03LogH0)) + ((2 : Rat) * (((-q11EdgeS002G002082P03LogY) * q11EdgeS002G002082P03LogP6) / ((1 : Rat) - (q11EdgeS002G002082P03LogY ^ 2))))) + ((q11EdgeS002G002082P03LogUp - q11EdgeS002G002082P03LogDown) / q11EdgeS002G002082P03LogDown)) + ((q11EdgeS002G002082P03LogK : Rat) * L2.hi))) = q11EdgeS002G002082P03LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS002G002082P03LogValue : QI := ⟨((1264355126857 : Rat) / 1099511627776), ((1264355126863 : Rat) / 1099511627776)⟩
theorem q11EdgeS002G002082P03LogValue_exact : logI q11EdgeS002G002082P03LogArgument = q11EdgeS002G002082P03LogValue := by
  refine q11LogI082_exact q11EdgeS002G002082P03LogArgument q11EdgeS002G002082P03LogK q11EdgeS002G002082P03LogPositive q11EdgeS002G002082P03LogValue q11EdgeS002G002082P03LogK_exact q11EdgeS002G002082P03LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G002082P03LogArgument = N3.frac (7958402222442234909951478380564109689121) (2520113562131294273442547767832126562500) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (2520113562131294273442547767832126562500 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2520113562131294273442547767832126562499 rfl
  have hInt7 : (0 : Int) * 2520113562131294273442547767832126562500 < (7958402222442234909951478380564109689121 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7958402222442234909951478380564109689120 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS002G002082P03LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS002G002082P03LogPositive.lo = N3.frac (1264355126857) (1099511627776) := rfl
  have hBridge10 : q11EdgeS002G002082P03LogPositive.hi = N3.frac (1264355126863) (1099511627776) := rfl
  have hBridge11 : q11EdgeS002G002082P03LogValue.lo = N3.frac (1264355126857) (1099511627776) := rfl
  have hBridge12 : q11EdgeS002G002082P03LogValue.hi = N3.frac (1264355126863) (1099511627776) := rfl
  have hInt13 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1264355126857 : Int) * 1099511627776 = (1264355126857 : Int) * 1099511627776 := rfl
  have hBridge16 : q11EdgeS002G002082P03LogPositive.lo = q11EdgeS002G002082P03LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1264355126863 : Int) * 1099511627776 = (1264355126863 : Int) * 1099511627776 := rfl
  have hBridge20 : q11EdgeS002G002082P03LogPositive.hi = q11EdgeS002G002082P03LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS002G002082P03AtanMagnitude : Rat := ((88914392022429974511 : Rat) / 7254868277500000000)
def q11EdgeS002G002082P03AtanReduced : Rat := ((7254868277500000000 : Rat) / 88914392022429974511)
def q11EdgeS002G002082P03AtanRatio : Rat := ((7254868277500000000 : Rat) / 88914392022429974511)
def q11EdgeS002G002082P03AtanDown : Rat := ((44856697817 : Rat) / 549755813888)
def q11EdgeS002G002082P03AtanUp : Rat := ((89713395635 : Rat) / 1099511627776)
def q11EdgeS002G002082P03AtanIndex : Nat := 0
theorem q11EdgeS002G002082P03AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS002G002082P03AtanArgument = q11EdgeS002G002082P03AtanMagnitude := by
  have hBridge1 : q11EdgeS002G002082P03AtanArgument = N3.frac (88914392022429974511) (7254868277500000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (7254868277500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7254868277499999999 rfl
  have hInt5 : (0 : Int) * 7254868277500000000 ≤ (88914392022429974511 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 88914392022429974511 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS002G002082P03AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS002G002082P03AtanMagnitude = N3.frac (88914392022429974511) (7254868277500000000) := rfl
  have hInt8 : (7254868277500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (7254868277500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (88914392022429974511 : Int) * 7254868277500000000 = (88914392022429974511 : Int) * 7254868277500000000 := rfl
  have hBridge11 : q11EdgeS002G002082P03AtanArgument = q11EdgeS002G002082P03AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS002G002082P03AtanReduced_exact : q11AtanPArg082 q11EdgeS002G002082P03AtanMagnitude = q11EdgeS002G002082P03AtanReduced := by
  have hBridge1 : q11EdgeS002G002082P03AtanMagnitude = N3.frac (88914392022429974511) (7254868277500000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (7254868277500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7254868277499999999 rfl
  have hInt5 : (1 : Int) * 7254868277500000000 < (88914392022429974511 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 81659523744929974510 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS002G002082P03AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (7254868277500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (88914392022429974511 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (88914392022429974511 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 7254868277500000000 * (88914392022429974511 : Int) = (7254868277500000000 : Int) * 1 * (88914392022429974511 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS002G002082P03AtanMagnitude) = N3.frac (7254868277500000000) (88914392022429974511) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS002G002082P03AtanReduced = N3.frac (7254868277500000000) (88914392022429974511) := rfl
  have hInt14 : (88914392022429974511 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (88914392022429974511 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7254868277500000000 : Int) * 88914392022429974511 = (7254868277500000000 : Int) * 88914392022429974511 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS002G002082P03AtanMagnitude) = q11EdgeS002G002082P03AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS002G002082P03AtanIndex_exact : atIdx q11EdgeS002G002082P03AtanReduced = q11EdgeS002G002082P03AtanIndex := by
  have hBridge1 : q11EdgeS002G002082P03AtanReduced = N3.frac (7254868277500000000) (88914392022429974511) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (88914392022429974511 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 88914392022429974510 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (7254868277500000000 : Int) * 8 < (1 : Int) * 88914392022429974511 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 30875445802429974510 rfl
  have hBridge13 : q11EdgeS002G002082P03AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS002G002082P03AtanIndex]
theorem q11EdgeS002G002082P03AtanRatio_exact : (q11EdgeS002G002082P03AtanReduced - (q11EdgeS002G002082P03AtanIndex : Rat) / 4) / (1 + q11EdgeS002G002082P03AtanReduced * ((q11EdgeS002G002082P03AtanIndex : Rat) / 4)) = q11EdgeS002G002082P03AtanRatio := by
  have hBridge1 : q11EdgeS002G002082P03AtanReduced = N3.frac (7254868277500000000) (88914392022429974511) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS002G002082P03AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS002G002082P03AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS002G002082P03AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS002G002082P03AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (88914392022429974511 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (88914392022429974511 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((7254868277500000000 : Int) * 1 - (0 : Int) * 88914392022429974511) * (88914392022429974511 : Int) = (7254868277500000000 : Int) * 88914392022429974511 * 1 := rfl
  have hBridge16 : (q11EdgeS002G002082P03AtanReduced - ((q11EdgeS002G002082P03AtanIndex : Rat) / (4 : Rat))) = N3.frac (7254868277500000000) (88914392022429974511) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (88914392022429974511 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (7254868277500000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 88914392022429974511 * 1 := rfl
  have hBridge22 : (q11EdgeS002G002082P03AtanReduced * ((q11EdgeS002G002082P03AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS002G002082P03AtanReduced * ((q11EdgeS002G002082P03AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (88914392022429974511 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (88914392022429974511 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (7254868277500000000 : Int) * 1 * (88914392022429974511 : Int) = (7254868277500000000 : Int) * 88914392022429974511 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS002G002082P03AtanReduced - ((q11EdgeS002G002082P03AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS002G002082P03AtanReduced * ((q11EdgeS002G002082P03AtanIndex : Rat) / (4 : Rat))))) = N3.frac (7254868277500000000) (88914392022429974511) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS002G002082P03AtanRatio = N3.frac (7254868277500000000) (88914392022429974511) := rfl
  have hInt35 : (88914392022429974511 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (88914392022429974511 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (7254868277500000000 : Int) * 88914392022429974511 = (7254868277500000000 : Int) * 88914392022429974511 := rfl
  have hBridge38 : ((q11EdgeS002G002082P03AtanReduced - ((q11EdgeS002G002082P03AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS002G002082P03AtanReduced * ((q11EdgeS002G002082P03AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS002G002082P03AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS002G002082P03AtanDown_exact : rdn q11EdgeS002G002082P03AtanRatio = q11EdgeS002G002082P03AtanDown := by
  have hBridge1 : q11EdgeS002G002082P03AtanRatio = N3.frac (7254868277500000000) (88914392022429974511) := rfl
  have hInt2 : 0 < (88914392022429974511 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (89713395634 : Int) * 88914392022429974511 ≤ (7254868277500000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 29656570474121315026 rfl
  have hInt4 : (7254868277500000000 : Int) * 1099511627776 < ((89713395634 : Int)+1) * 88914392022429974511 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 59257821548308659484 rfl
  have hBridge5 : (rdn q11EdgeS002G002082P03AtanRatio) = N3.frac (89713395634) 1099511627776 := root129_rdn_cert (89713395634 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS002G002082P03AtanDown = N3.frac (44856697817) (549755813888) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (89713395634 : Int) * 549755813888 = (44856697817 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS002G002082P03AtanRatio) = q11EdgeS002G002082P03AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS002G002082P03AtanUp_exact : rup q11EdgeS002G002082P03AtanRatio = q11EdgeS002G002082P03AtanUp := by
  have hBridge1 : q11EdgeS002G002082P03AtanRatio = N3.frac (7254868277500000000) (88914392022429974511) := rfl
  have hInt2 : 0 < (88914392022429974511 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((89713395635 : Int)-1) * 88914392022429974511 < (7254868277500000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 29656570474121315025 rfl
  have hInt4 : (7254868277500000000 : Int) * 1099511627776 ≤ (89713395635 : Int) * 88914392022429974511 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 59257821548308659485 rfl
  have hBridge5 : (rup q11EdgeS002G002082P03AtanRatio) = N3.frac (89713395635) 1099511627776 := root129_rup_cert (89713395635 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS002G002082P03AtanUp = N3.frac (89713395635) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (89713395635 : Int) * 1099511627776 = (89713395635 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS002G002082P03AtanRatio) = q11EdgeS002G002082P03AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS002G002082P03AtanH0 : Rat := ((8718475206995094805397123404473230281277224811727871762326556053034982029323661205358140500969390419237194664104061227317 : Rat) / (3465 * 2 ^ 390))
def q11EdgeS002G002082P03AtanH1 : Rat := ((9598659655975841389177121823244370631199151444192002004182452351328385474130509389755060297841787 : Rat) / (3465 * 2 ^ 312))
def q11EdgeS002G002082P03AtanH2 : Rat := ((19041130830291944720754513939085575156644451832825016973904912071591054037 : Rat) / (3465 * 2 ^ 234))
def q11EdgeS002G002082P03AtanH3 : Rat := ((8996470669082034655796876572401183717297586953055 : Rat) / (693 * 2 ^ 156))
def q11EdgeS002G002082P03AtanH4 : Rat := ((3306436893888819357352583 : Rat) / (99 * 2 ^ 78))
def q11EdgeS002G002082P03AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS002G002082P03AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS002G002082P03AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS002G002082P03AtanP1 : Rat := ((2012123339045652565489 : Rat) / (1 * 2 ^ 78))
def q11EdgeS002G002082P03AtanP2 : Rat := ((4048640331532226106013369852277727433809121 : Rat) / (1 * 2 ^ 156))
def q11EdgeS002G002082P03AtanP3 : Rat := ((8146363702477520596411271349825728503338597242663081809178025169 : Rat) / (1 * 2 ^ 234))
def q11EdgeS002G002082P03AtanP4 : Rat := ((16391488534109373717316886246224393807920799430719232687675520015530383686287462792641 : Rat) / (1 * 2 ^ 312))
def q11EdgeS002G002082P03AtanP5 : Rat := ((32981696641180681939052116068754787934765846115393512029979755170856263639494989286474609174719694079766449 : Rat) / (1 * 2 ^ 390))
def q11EdgeS002G002082P03AtanP6 : Rat := ((66363241573043257711352370695782693706950825651739977574363031635740180787646652076878412636645160718122770779247794402797478561 : Rat) / (1 * 2 ^ 468))
theorem q11EdgeS002G002082P03AtanH6_exact : hsum (-q11EdgeS002G002082P03AtanDown ^ 2) 6 0 = q11EdgeS002G002082P03AtanH6 := by
  have hBridge1 : q11EdgeS002G002082P03AtanDown = N3.frac (44856697817) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (44856697817 : Int) * (44856697817 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (2012123339045652565489 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS002G002082P03AtanDown * q11EdgeS002G002082P03AtanDown) = N3.frac (2012123339045652565489) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G002082P03AtanDown ^ 2) = (q11EdgeS002G002082P03AtanDown * q11EdgeS002G002082P03AtanDown) := pow_two q11EdgeS002G002082P03AtanDown
  have hBridge8 : (q11EdgeS002G002082P03AtanDown ^ 2) = N3.frac (2012123339045652565489) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G002082P03AtanDown ^ 2)) = N3.frac (-2012123339045652565489) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2012123339045652565489) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G002082P03AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS002G002082P03AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS002G002082P03AtanH5_exact : hsum (-q11EdgeS002G002082P03AtanDown ^ 2) 5 1 = q11EdgeS002G002082P03AtanH5 := by
  have hBridge1 : q11EdgeS002G002082P03AtanDown = N3.frac (44856697817) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (44856697817 : Int) * (44856697817 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (2012123339045652565489 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS002G002082P03AtanDown * q11EdgeS002G002082P03AtanDown) = N3.frac (2012123339045652565489) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G002082P03AtanDown ^ 2) = (q11EdgeS002G002082P03AtanDown * q11EdgeS002G002082P03AtanDown) := pow_two q11EdgeS002G002082P03AtanDown
  have hBridge8 : (q11EdgeS002G002082P03AtanDown ^ 2) = N3.frac (2012123339045652565489) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G002082P03AtanDown ^ 2)) = N3.frac (-2012123339045652565489) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2012123339045652565489) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G002082P03AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G002082P03AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-2012123339045652565489 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS002G002082P03AtanDown ^ 2)) * q11EdgeS002G002082P03AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS002G002082P03AtanDown ^ 2)) * q11EdgeS002G002082P03AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS002G002082P03AtanDown ^ 2)) * q11EdgeS002G002082P03AtanH6)) = q11EdgeS002G002082P03AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G002082P03AtanDown ^ 2) 5 0 q11EdgeS002G002082P03AtanH6 q11EdgeS002G002082P03AtanH5 q11EdgeS002G002082P03AtanH6_exact hBridge33
private theorem root158SharedFracBridge_432b5a6998d7e78b : q11EdgeS002G002082P03AtanH4 = N3.frac (3306436893888819357352583) (((99 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS002G002082P03AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G002082P03AtanH4_exact : hsum (-q11EdgeS002G002082P03AtanDown ^ 2) 4 2 = q11EdgeS002G002082P03AtanH4 := by
  have hBridge1 : q11EdgeS002G002082P03AtanDown = N3.frac (44856697817) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (44856697817 : Int) * (44856697817 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (2012123339045652565489 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS002G002082P03AtanDown * q11EdgeS002G002082P03AtanDown) = N3.frac (2012123339045652565489) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G002082P03AtanDown ^ 2) = (q11EdgeS002G002082P03AtanDown * q11EdgeS002G002082P03AtanDown) := pow_two q11EdgeS002G002082P03AtanDown
  have hBridge8 : (q11EdgeS002G002082P03AtanDown ^ 2) = N3.frac (2012123339045652565489) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G002082P03AtanDown ^ 2)) = N3.frac (-2012123339045652565489) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2012123339045652565489) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G002082P03AtanH4 = N3.frac (3306436893888819357352583) (((99 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_432b5a6998d7e78b
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G002082P03AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-2012123339045652565489 : Int) * (1 : Int) * (((11 * 2 ^ 78 : Nat) : Int) : Int) = (-2012123339045652565489 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS002G002082P03AtanDown ^ 2)) * q11EdgeS002G002082P03AtanH5) = N3.frac (-2012123339045652565489) (((11 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 78 : Nat) : Int) + (-2012123339045652565489 : Int) * 9) * (((99 * 2 ^ 78 : Nat) : Int) : Int) = (3306436893888819357352583 : Int) * 9 * ((11 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS002G002082P03AtanDown ^ 2)) * q11EdgeS002G002082P03AtanH5)) = N3.frac (3306436893888819357352583) (((99 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (3306436893888819357352583 : Int) * ((99 * 2 ^ 78 : Nat) : Int) = (3306436893888819357352583 : Int) * ((99 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS002G002082P03AtanDown ^ 2)) * q11EdgeS002G002082P03AtanH5)) = q11EdgeS002G002082P03AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G002082P03AtanDown ^ 2) 4 1 q11EdgeS002G002082P03AtanH5 q11EdgeS002G002082P03AtanH4 q11EdgeS002G002082P03AtanH5_exact hBridge33
private theorem root158SharedFracBridge_778edb1fda86ffc7 : q11EdgeS002G002082P03AtanH3 = N3.frac (8996470669082034655796876572401183717297586953055) (((693 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS002G002082P03AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G002082P03AtanH3_exact : hsum (-q11EdgeS002G002082P03AtanDown ^ 2) 3 3 = q11EdgeS002G002082P03AtanH3 := by
  have hBridge1 : q11EdgeS002G002082P03AtanDown = N3.frac (44856697817) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (44856697817 : Int) * (44856697817 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (2012123339045652565489 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS002G002082P03AtanDown * q11EdgeS002G002082P03AtanDown) = N3.frac (2012123339045652565489) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G002082P03AtanDown ^ 2) = (q11EdgeS002G002082P03AtanDown * q11EdgeS002G002082P03AtanDown) := pow_two q11EdgeS002G002082P03AtanDown
  have hBridge8 : (q11EdgeS002G002082P03AtanDown ^ 2) = N3.frac (2012123339045652565489) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G002082P03AtanDown ^ 2)) = N3.frac (-2012123339045652565489) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2012123339045652565489) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G002082P03AtanH3 = N3.frac (8996470669082034655796876572401183717297586953055) (((693 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_778edb1fda86ffc7
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G002082P03AtanH4 = N3.frac (3306436893888819357352583) (((99 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_432b5a6998d7e78b
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-2012123339045652565489 : Int) * (3306436893888819357352583 : Int) * (((99 * 2 ^ 156 : Nat) : Int) : Int) = (-6652958843275307226917618575831066689070808087 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((99 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G002082P03AtanDown ^ 2)) * q11EdgeS002G002082P03AtanH4) = N3.frac (-6652958843275307226917618575831066689070808087) (((99 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 156 : Nat) : Int) + (-6652958843275307226917618575831066689070808087 : Int) * 7) * (((693 * 2 ^ 156 : Nat) : Int) : Int) = (8996470669082034655796876572401183717297586953055 : Int) * 7 * ((99 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS002G002082P03AtanDown ^ 2)) * q11EdgeS002G002082P03AtanH4)) = N3.frac (8996470669082034655796876572401183717297586953055) (((693 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (8996470669082034655796876572401183717297586953055 : Int) * ((693 * 2 ^ 156 : Nat) : Int) = (8996470669082034655796876572401183717297586953055 : Int) * ((693 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS002G002082P03AtanDown ^ 2)) * q11EdgeS002G002082P03AtanH4)) = q11EdgeS002G002082P03AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G002082P03AtanDown ^ 2) 3 2 q11EdgeS002G002082P03AtanH4 q11EdgeS002G002082P03AtanH3 q11EdgeS002G002082P03AtanH4_exact hBridge33
private theorem root158SharedFracBridge_87f29833f77697a2 : q11EdgeS002G002082P03AtanH2 = N3.frac (19041130830291944720754513939085575156644451832825016973904912071591054037) (((3465 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS002G002082P03AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G002082P03AtanH2_exact : hsum (-q11EdgeS002G002082P03AtanDown ^ 2) 2 4 = q11EdgeS002G002082P03AtanH2 := by
  have hBridge1 : q11EdgeS002G002082P03AtanDown = N3.frac (44856697817) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (44856697817 : Int) * (44856697817 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (2012123339045652565489 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS002G002082P03AtanDown * q11EdgeS002G002082P03AtanDown) = N3.frac (2012123339045652565489) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G002082P03AtanDown ^ 2) = (q11EdgeS002G002082P03AtanDown * q11EdgeS002G002082P03AtanDown) := pow_two q11EdgeS002G002082P03AtanDown
  have hBridge8 : (q11EdgeS002G002082P03AtanDown ^ 2) = N3.frac (2012123339045652565489) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G002082P03AtanDown ^ 2)) = N3.frac (-2012123339045652565489) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2012123339045652565489) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G002082P03AtanH2 = N3.frac (19041130830291944720754513939085575156644451832825016973904912071591054037) (((3465 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_87f29833f77697a2
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G002082P03AtanH3 = N3.frac (8996470669082034655796876572401183717297586953055) (((693 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_778edb1fda86ffc7
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-2012123339045652565489 : Int) * (8996470669082034655796876572401183717297586953055 : Int) * (((693 * 2 ^ 234 : Nat) : Int) : Int) = (-18102008602299619602925862229267879510004447606258911401121015356118895 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((693 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G002082P03AtanDown ^ 2)) * q11EdgeS002G002082P03AtanH3) = N3.frac (-18102008602299619602925862229267879510004447606258911401121015356118895) (((693 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 234 : Nat) : Int) + (-18102008602299619602925862229267879510004447606258911401121015356118895 : Int) * 5) * (((3465 * 2 ^ 234 : Nat) : Int) : Int) = (19041130830291944720754513939085575156644451832825016973904912071591054037 : Int) * 5 * ((693 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS002G002082P03AtanDown ^ 2)) * q11EdgeS002G002082P03AtanH3)) = N3.frac (19041130830291944720754513939085575156644451832825016973904912071591054037) (((3465 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (19041130830291944720754513939085575156644451832825016973904912071591054037 : Int) * ((3465 * 2 ^ 234 : Nat) : Int) = (19041130830291944720754513939085575156644451832825016973904912071591054037 : Int) * ((3465 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS002G002082P03AtanDown ^ 2)) * q11EdgeS002G002082P03AtanH3)) = q11EdgeS002G002082P03AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G002082P03AtanDown ^ 2) 2 3 q11EdgeS002G002082P03AtanH3 q11EdgeS002G002082P03AtanH2 q11EdgeS002G002082P03AtanH3_exact hBridge33
private theorem root158SharedFracBridge_5f05808787b8baa8 : q11EdgeS002G002082P03AtanH1 = N3.frac (9598659655975841389177121823244370631199151444192002004182452351328385474130509389755060297841787) (((3465 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS002G002082P03AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G002082P03AtanH1_exact : hsum (-q11EdgeS002G002082P03AtanDown ^ 2) 1 5 = q11EdgeS002G002082P03AtanH1 := by
  have hBridge1 : q11EdgeS002G002082P03AtanDown = N3.frac (44856697817) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (44856697817 : Int) * (44856697817 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (2012123339045652565489 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS002G002082P03AtanDown * q11EdgeS002G002082P03AtanDown) = N3.frac (2012123339045652565489) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G002082P03AtanDown ^ 2) = (q11EdgeS002G002082P03AtanDown * q11EdgeS002G002082P03AtanDown) := pow_two q11EdgeS002G002082P03AtanDown
  have hBridge8 : (q11EdgeS002G002082P03AtanDown ^ 2) = N3.frac (2012123339045652565489) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G002082P03AtanDown ^ 2)) = N3.frac (-2012123339045652565489) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2012123339045652565489) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G002082P03AtanH1 = N3.frac (9598659655975841389177121823244370631199151444192002004182452351328385474130509389755060297841787) (((3465 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_5f05808787b8baa8
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G002082P03AtanH2 = N3.frac (19041130830291944720754513939085575156644451832825016973904912071591054037) (((3465 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_87f29833f77697a2
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-2012123339045652565489 : Int) * (19041130830291944720754513939085575156644451832825016973904912071591054037 : Int) * (((3465 * 2 ^ 312 : Nat) : Int) : Int) = (-38313103745452146628542515137788323356019350034302485227051777713269929293864966793850680329093 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((3465 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G002082P03AtanDown ^ 2)) * q11EdgeS002G002082P03AtanH2) = N3.frac (-38313103745452146628542515137788323356019350034302485227051777713269929293864966793850680329093) (((3465 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 312 : Nat) : Int) + (-38313103745452146628542515137788323356019350034302485227051777713269929293864966793850680329093 : Int) * 3) * (((3465 * 2 ^ 312 : Nat) : Int) : Int) = (9598659655975841389177121823244370631199151444192002004182452351328385474130509389755060297841787 : Int) * 3 * ((3465 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS002G002082P03AtanDown ^ 2)) * q11EdgeS002G002082P03AtanH2)) = N3.frac (9598659655975841389177121823244370631199151444192002004182452351328385474130509389755060297841787) (((3465 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (9598659655975841389177121823244370631199151444192002004182452351328385474130509389755060297841787 : Int) * ((3465 * 2 ^ 312 : Nat) : Int) = (9598659655975841389177121823244370631199151444192002004182452351328385474130509389755060297841787 : Int) * ((3465 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS002G002082P03AtanDown ^ 2)) * q11EdgeS002G002082P03AtanH2)) = q11EdgeS002G002082P03AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G002082P03AtanDown ^ 2) 1 4 q11EdgeS002G002082P03AtanH2 q11EdgeS002G002082P03AtanH1 q11EdgeS002G002082P03AtanH2_exact hBridge33
private theorem root158SharedFracBridge_c30ab67265e4b3cb : q11EdgeS002G002082P03AtanH0 = N3.frac (8718475206995094805397123404473230281277224811727871762326556053034982029323661205358140500969390419237194664104061227317) (((3465 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS002G002082P03AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G002082P03AtanH0_exact : hsum (-q11EdgeS002G002082P03AtanDown ^ 2) 0 6 = q11EdgeS002G002082P03AtanH0 := by
  have hBridge1 : q11EdgeS002G002082P03AtanDown = N3.frac (44856697817) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (44856697817 : Int) * (44856697817 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (2012123339045652565489 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS002G002082P03AtanDown * q11EdgeS002G002082P03AtanDown) = N3.frac (2012123339045652565489) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G002082P03AtanDown ^ 2) = (q11EdgeS002G002082P03AtanDown * q11EdgeS002G002082P03AtanDown) := pow_two q11EdgeS002G002082P03AtanDown
  have hBridge8 : (q11EdgeS002G002082P03AtanDown ^ 2) = N3.frac (2012123339045652565489) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G002082P03AtanDown ^ 2)) = N3.frac (-2012123339045652565489) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2012123339045652565489) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G002082P03AtanH0 = N3.frac (8718475206995094805397123404473230281277224811727871762326556053034982029323661205358140500969390419237194664104061227317) (((3465 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_c30ab67265e4b3cb
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G002082P03AtanH1 = N3.frac (9598659655975841389177121823244370631199151444192002004182452351328385474130509389755060297841787) (((3465 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_5f05808787b8baa8
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-2012123339045652565489 : Int) * (9598659655975841389177121823244370631199151444192002004182452351328385474130509389755060297841787 : Int) * (((3465 * 2 ^ 390 : Nat) : Int) : Int) = (-19313687117344904717876528134617516137258168890545690757657492290549230723560219829087183713888473268083159026378288843 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((3465 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G002082P03AtanDown ^ 2)) * q11EdgeS002G002082P03AtanH1) = N3.frac (-19313687117344904717876528134617516137258168890545690757657492290549230723560219829087183713888473268083159026378288843) (((3465 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 390 : Nat) : Int) + (-19313687117344904717876528134617516137258168890545690757657492290549230723560219829087183713888473268083159026378288843 : Int) * 1) * (((3465 * 2 ^ 390 : Nat) : Int) : Int) = (8718475206995094805397123404473230281277224811727871762326556053034982029323661205358140500969390419237194664104061227317 : Int) * 1 * ((3465 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS002G002082P03AtanDown ^ 2)) * q11EdgeS002G002082P03AtanH1)) = N3.frac (8718475206995094805397123404473230281277224811727871762326556053034982029323661205358140500969390419237194664104061227317) (((3465 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (8718475206995094805397123404473230281277224811727871762326556053034982029323661205358140500969390419237194664104061227317 : Int) * ((3465 * 2 ^ 390 : Nat) : Int) = (8718475206995094805397123404473230281277224811727871762326556053034982029323661205358140500969390419237194664104061227317 : Int) * ((3465 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS002G002082P03AtanDown ^ 2)) * q11EdgeS002G002082P03AtanH1)) = q11EdgeS002G002082P03AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G002082P03AtanDown ^ 2) 0 5 q11EdgeS002G002082P03AtanH1 q11EdgeS002G002082P03AtanH0 q11EdgeS002G002082P03AtanH1_exact hBridge33
theorem q11EdgeS002G002082P03AtanP0_exact : (q11EdgeS002G002082P03AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS002G002082P03AtanP0 := by
  have hBridge1 : q11EdgeS002G002082P03AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS002G002082P03AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_baf86e4b1a8bd37c : q11EdgeS002G002082P03AtanP1 = N3.frac (2012123339045652565489) (((1 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS002G002082P03AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G002082P03AtanP1_exact : (q11EdgeS002G002082P03AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS002G002082P03AtanP1 := by
  have hBridge1 : q11EdgeS002G002082P03AtanP1 = N3.frac (2012123339045652565489) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_baf86e4b1a8bd37c
  have hBridge2 : q11EdgeS002G002082P03AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS002G002082P03AtanDown = N3.frac (44856697817) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (44856697817 : Int) * (44856697817 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (2012123339045652565489 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS002G002082P03AtanDown * q11EdgeS002G002082P03AtanDown) = N3.frac (2012123339045652565489) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G002082P03AtanDown ^ 2) = (q11EdgeS002G002082P03AtanDown * q11EdgeS002G002082P03AtanDown) := pow_two q11EdgeS002G002082P03AtanDown
  have hBridge10 : (q11EdgeS002G002082P03AtanDown ^ 2) = N3.frac (2012123339045652565489) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (2012123339045652565489 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (2012123339045652565489 : Int) * 1 * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G002082P03AtanP0 * (q11EdgeS002G002082P03AtanDown ^ 2)) = N3.frac (2012123339045652565489) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (2012123339045652565489 : Int) * ((1 * 2 ^ 78 : Nat) : Int) = (2012123339045652565489 : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G002082P03AtanP0 * (q11EdgeS002G002082P03AtanDown ^ 2)) = q11EdgeS002G002082P03AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G002082P03AtanDown ^ 2) 0 q11EdgeS002G002082P03AtanP0 q11EdgeS002G002082P03AtanP1 q11EdgeS002G002082P03AtanP0_exact hBridge19
private theorem root158SharedFracBridge_7adf1c6b38b68cac : q11EdgeS002G002082P03AtanP2 = N3.frac (4048640331532226106013369852277727433809121) (((1 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS002G002082P03AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G002082P03AtanP2_exact : (q11EdgeS002G002082P03AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS002G002082P03AtanP2 := by
  have hBridge1 : q11EdgeS002G002082P03AtanP2 = N3.frac (4048640331532226106013369852277727433809121) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_7adf1c6b38b68cac
  have hBridge2 : q11EdgeS002G002082P03AtanP1 = N3.frac (2012123339045652565489) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_baf86e4b1a8bd37c
  have hBridge3 : q11EdgeS002G002082P03AtanDown = N3.frac (44856697817) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (44856697817 : Int) * (44856697817 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (2012123339045652565489 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS002G002082P03AtanDown * q11EdgeS002G002082P03AtanDown) = N3.frac (2012123339045652565489) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G002082P03AtanDown ^ 2) = (q11EdgeS002G002082P03AtanDown * q11EdgeS002G002082P03AtanDown) := pow_two q11EdgeS002G002082P03AtanDown
  have hBridge10 : (q11EdgeS002G002082P03AtanDown ^ 2) = N3.frac (2012123339045652565489) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (2012123339045652565489 : Int) * (2012123339045652565489 : Int) * (((1 * 2 ^ 156 : Nat) : Int) : Int) = (4048640331532226106013369852277727433809121 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G002082P03AtanP1 * (q11EdgeS002G002082P03AtanDown ^ 2)) = N3.frac (4048640331532226106013369852277727433809121) (((1 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (4048640331532226106013369852277727433809121 : Int) * ((1 * 2 ^ 156 : Nat) : Int) = (4048640331532226106013369852277727433809121 : Int) * ((1 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G002082P03AtanP1 * (q11EdgeS002G002082P03AtanDown ^ 2)) = q11EdgeS002G002082P03AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G002082P03AtanDown ^ 2) 1 q11EdgeS002G002082P03AtanP1 q11EdgeS002G002082P03AtanP2 q11EdgeS002G002082P03AtanP1_exact hBridge19
private theorem root158SharedFracBridge_b0bf9cc4b01fad1c : q11EdgeS002G002082P03AtanP3 = N3.frac (8146363702477520596411271349825728503338597242663081809178025169) (((1 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS002G002082P03AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G002082P03AtanP3_exact : (q11EdgeS002G002082P03AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS002G002082P03AtanP3 := by
  have hBridge1 : q11EdgeS002G002082P03AtanP3 = N3.frac (8146363702477520596411271349825728503338597242663081809178025169) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_b0bf9cc4b01fad1c
  have hBridge2 : q11EdgeS002G002082P03AtanP2 = N3.frac (4048640331532226106013369852277727433809121) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_7adf1c6b38b68cac
  have hBridge3 : q11EdgeS002G002082P03AtanDown = N3.frac (44856697817) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (44856697817 : Int) * (44856697817 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (2012123339045652565489 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS002G002082P03AtanDown * q11EdgeS002G002082P03AtanDown) = N3.frac (2012123339045652565489) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G002082P03AtanDown ^ 2) = (q11EdgeS002G002082P03AtanDown * q11EdgeS002G002082P03AtanDown) := pow_two q11EdgeS002G002082P03AtanDown
  have hBridge10 : (q11EdgeS002G002082P03AtanDown ^ 2) = N3.frac (2012123339045652565489) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (4048640331532226106013369852277727433809121 : Int) * (2012123339045652565489 : Int) * (((1 * 2 ^ 234 : Nat) : Int) : Int) = (8146363702477520596411271349825728503338597242663081809178025169 : Int) * ((1 * 2 ^ 156 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G002082P03AtanP2 * (q11EdgeS002G002082P03AtanDown ^ 2)) = N3.frac (8146363702477520596411271349825728503338597242663081809178025169) (((1 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (8146363702477520596411271349825728503338597242663081809178025169 : Int) * ((1 * 2 ^ 234 : Nat) : Int) = (8146363702477520596411271349825728503338597242663081809178025169 : Int) * ((1 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G002082P03AtanP2 * (q11EdgeS002G002082P03AtanDown ^ 2)) = q11EdgeS002G002082P03AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G002082P03AtanDown ^ 2) 2 q11EdgeS002G002082P03AtanP2 q11EdgeS002G002082P03AtanP3 q11EdgeS002G002082P03AtanP2_exact hBridge19
private theorem root158SharedFracBridge_4fd1c489685c221c : q11EdgeS002G002082P03AtanP4 = N3.frac (16391488534109373717316886246224393807920799430719232687675520015530383686287462792641) (((1 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS002G002082P03AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G002082P03AtanP4_exact : (q11EdgeS002G002082P03AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS002G002082P03AtanP4 := by
  have hBridge1 : q11EdgeS002G002082P03AtanP4 = N3.frac (16391488534109373717316886246224393807920799430719232687675520015530383686287462792641) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_4fd1c489685c221c
  have hBridge2 : q11EdgeS002G002082P03AtanP3 = N3.frac (8146363702477520596411271349825728503338597242663081809178025169) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_b0bf9cc4b01fad1c
  have hBridge3 : q11EdgeS002G002082P03AtanDown = N3.frac (44856697817) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (44856697817 : Int) * (44856697817 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (2012123339045652565489 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS002G002082P03AtanDown * q11EdgeS002G002082P03AtanDown) = N3.frac (2012123339045652565489) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G002082P03AtanDown ^ 2) = (q11EdgeS002G002082P03AtanDown * q11EdgeS002G002082P03AtanDown) := pow_two q11EdgeS002G002082P03AtanDown
  have hBridge10 : (q11EdgeS002G002082P03AtanDown ^ 2) = N3.frac (2012123339045652565489) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (8146363702477520596411271349825728503338597242663081809178025169 : Int) * (2012123339045652565489 : Int) * (((1 * 2 ^ 312 : Nat) : Int) : Int) = (16391488534109373717316886246224393807920799430719232687675520015530383686287462792641 : Int) * ((1 * 2 ^ 234 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G002082P03AtanP3 * (q11EdgeS002G002082P03AtanDown ^ 2)) = N3.frac (16391488534109373717316886246224393807920799430719232687675520015530383686287462792641) (((1 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (16391488534109373717316886246224393807920799430719232687675520015530383686287462792641 : Int) * ((1 * 2 ^ 312 : Nat) : Int) = (16391488534109373717316886246224393807920799430719232687675520015530383686287462792641 : Int) * ((1 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G002082P03AtanP3 * (q11EdgeS002G002082P03AtanDown ^ 2)) = q11EdgeS002G002082P03AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G002082P03AtanDown ^ 2) 3 q11EdgeS002G002082P03AtanP3 q11EdgeS002G002082P03AtanP4 q11EdgeS002G002082P03AtanP3_exact hBridge19
private theorem root158SharedFracBridge_51a83c2fcb140a2c : q11EdgeS002G002082P03AtanP5 = N3.frac (32981696641180681939052116068754787934765846115393512029979755170856263639494989286474609174719694079766449) (((1 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS002G002082P03AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G002082P03AtanP5_exact : (q11EdgeS002G002082P03AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS002G002082P03AtanP5 := by
  have hBridge1 : q11EdgeS002G002082P03AtanP5 = N3.frac (32981696641180681939052116068754787934765846115393512029979755170856263639494989286474609174719694079766449) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_51a83c2fcb140a2c
  have hBridge2 : q11EdgeS002G002082P03AtanP4 = N3.frac (16391488534109373717316886246224393807920799430719232687675520015530383686287462792641) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_4fd1c489685c221c
  have hBridge3 : q11EdgeS002G002082P03AtanDown = N3.frac (44856697817) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (44856697817 : Int) * (44856697817 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (2012123339045652565489 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS002G002082P03AtanDown * q11EdgeS002G002082P03AtanDown) = N3.frac (2012123339045652565489) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G002082P03AtanDown ^ 2) = (q11EdgeS002G002082P03AtanDown * q11EdgeS002G002082P03AtanDown) := pow_two q11EdgeS002G002082P03AtanDown
  have hBridge10 : (q11EdgeS002G002082P03AtanDown ^ 2) = N3.frac (2012123339045652565489) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (16391488534109373717316886246224393807920799430719232687675520015530383686287462792641 : Int) * (2012123339045652565489 : Int) * (((1 * 2 ^ 390 : Nat) : Int) : Int) = (32981696641180681939052116068754787934765846115393512029979755170856263639494989286474609174719694079766449 : Int) * ((1 * 2 ^ 312 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G002082P03AtanP4 * (q11EdgeS002G002082P03AtanDown ^ 2)) = N3.frac (32981696641180681939052116068754787934765846115393512029979755170856263639494989286474609174719694079766449) (((1 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (32981696641180681939052116068754787934765846115393512029979755170856263639494989286474609174719694079766449 : Int) * ((1 * 2 ^ 390 : Nat) : Int) = (32981696641180681939052116068754787934765846115393512029979755170856263639494989286474609174719694079766449 : Int) * ((1 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G002082P03AtanP4 * (q11EdgeS002G002082P03AtanDown ^ 2)) = q11EdgeS002G002082P03AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G002082P03AtanDown ^ 2) 4 q11EdgeS002G002082P03AtanP4 q11EdgeS002G002082P03AtanP5 q11EdgeS002G002082P03AtanP4_exact hBridge19
private theorem root158SharedFracBridge_188d76aaa2fe61de : q11EdgeS002G002082P03AtanP6 = N3.frac (66363241573043257711352370695782693706950825651739977574363031635740180787646652076878412636645160718122770779247794402797478561) (((1 * 2 ^ 468 : Nat) : Int)) := by simp only [q11EdgeS002G002082P03AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G002082P03AtanP6_exact : (q11EdgeS002G002082P03AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS002G002082P03AtanP6 := by
  have hBridge1 : q11EdgeS002G002082P03AtanP6 = N3.frac (66363241573043257711352370695782693706950825651739977574363031635740180787646652076878412636645160718122770779247794402797478561) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_188d76aaa2fe61de
  have hBridge2 : q11EdgeS002G002082P03AtanP5 = N3.frac (32981696641180681939052116068754787934765846115393512029979755170856263639494989286474609174719694079766449) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_51a83c2fcb140a2c
  have hBridge3 : q11EdgeS002G002082P03AtanDown = N3.frac (44856697817) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (44856697817 : Int) * (44856697817 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (2012123339045652565489 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS002G002082P03AtanDown * q11EdgeS002G002082P03AtanDown) = N3.frac (2012123339045652565489) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G002082P03AtanDown ^ 2) = (q11EdgeS002G002082P03AtanDown * q11EdgeS002G002082P03AtanDown) := pow_two q11EdgeS002G002082P03AtanDown
  have hBridge10 : (q11EdgeS002G002082P03AtanDown ^ 2) = N3.frac (2012123339045652565489) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (32981696641180681939052116068754787934765846115393512029979755170856263639494989286474609174719694079766449 : Int) * (2012123339045652565489 : Int) * (((1 * 2 ^ 468 : Nat) : Int) : Int) = (66363241573043257711352370695782693706950825651739977574363031635740180787646652076878412636645160718122770779247794402797478561 : Int) * ((1 * 2 ^ 390 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G002082P03AtanP5 * (q11EdgeS002G002082P03AtanDown ^ 2)) = N3.frac (66363241573043257711352370695782693706950825651739977574363031635740180787646652076878412636645160718122770779247794402797478561) (((1 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (66363241573043257711352370695782693706950825651739977574363031635740180787646652076878412636645160718122770779247794402797478561 : Int) * ((1 * 2 ^ 468 : Nat) : Int) = (66363241573043257711352370695782693706950825651739977574363031635740180787646652076878412636645160718122770779247794402797478561 : Int) * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G002082P03AtanP5 * (q11EdgeS002G002082P03AtanDown ^ 2)) = q11EdgeS002G002082P03AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G002082P03AtanDown ^ 2) 5 q11EdgeS002G002082P03AtanP5 q11EdgeS002G002082P03AtanP6 q11EdgeS002G002082P03AtanP5_exact hBridge19
def q11EdgeS002G002082P03AtanSeries : QI := ⟨((1536564694594270202070185058691582893081378374000792782918191308982229722538439758505367068775787587187435309933836860129558487229133762773641326808375645503 : Rat) / (45045 * 2 ^ 507)), ((1536564694611456256768493749629471418083492060357048116439629277506354387440063713890705374072961772485624420880352308765737372416339529964189561052331092673 : Rat) / (45045 * 2 ^ 507))⟩
def q11EdgeS002G002082P03AtanShifted : QI := ⟨((1536564694594270202070185058691582893081378374000792782918191308982229722538439758505367068775787587187435309933836860129558487229133762773641326808375645503 : Rat) / (45045 * 2 ^ 507)), ((1536564694611456256768493749629471418083492060357048116439629277506354387440063713890705374072961772485624420880352308765737372416339529964189561052331092673 : Rat) / (45045 * 2 ^ 507))⟩
def q11EdgeS002G002082P03AtanPositive : QI := ⟨((536155561786994549056947824364437839637492789105907781174788133633319770239188278225866513042123680828424871757448189775073166339342452090395036069494171825993741936819971 : Rat) / (859165191650390625 * 2 ^ 507)), ((536155561787322347038070348894749516039477002543715986282684196460260134525700269070171706509968935099093052753087236909507873355840681517077675319094877315901117223993597 : Rat) / (859165191650390625 * 2 ^ 507))⟩
def q11EdgeS002G002082P03AtanValue : QI := ⟨((1637593729733 : Rat) / 1099511627776), ((1637593729735 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_a95f4f9c79427756 : q11EdgeS002G002082P03AtanSeries.lo = N3.frac (1536564694594270202070185058691582893081378374000792782918191308982229722538439758505367068775787587187435309933836860129558487229133762773641326808375645503) (((45045 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS002G002082P03AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_985ebbd8474b0f69 : q11EdgeS002G002082P03AtanSeries.hi = N3.frac (1536564694611456256768493749629471418083492060357048116439629277506354387440063713890705374072961772485624420880352308765737372416339529964189561052331092673) (((45045 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS002G002082P03AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G002082P03AtanSeries_exact : atser q11EdgeS002G002082P03AtanRatio = q11EdgeS002G002082P03AtanSeries := by
  refine q11Atser082_exact q11EdgeS002G002082P03AtanRatio q11EdgeS002G002082P03AtanDown q11EdgeS002G002082P03AtanUp q11EdgeS002G002082P03AtanH0 q11EdgeS002G002082P03AtanP6 q11EdgeS002G002082P03AtanSeries
    q11EdgeS002G002082P03AtanDown_exact q11EdgeS002G002082P03AtanUp_exact q11EdgeS002G002082P03AtanH0_exact q11EdgeS002G002082P03AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G002082P03AtanDown = N3.frac (44856697817) (549755813888) := rfl
  have hBridge5 : q11EdgeS002G002082P03AtanUp = N3.frac (89713395635) (1099511627776) := rfl
  have hBridge6 : q11EdgeS002G002082P03AtanH0 = N3.frac (8718475206995094805397123404473230281277224811727871762326556053034982029323661205358140500969390419237194664104061227317) (((3465 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_c30ab67265e4b3cb
  have hBridge7 : q11EdgeS002G002082P03AtanP6 = N3.frac (66363241573043257711352370695782693706950825651739977574363031635740180787646652076878412636645160718122770779247794402797478561) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_188d76aaa2fe61de
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (549755813888 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 549755813887 rfl
  have hInt10 : (0 : Int) * 549755813888 ≤ (44856697817 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 44856697817 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS002G002082P03AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt14 : (((3465 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt15 : (44856697817 : Int) * (8718475206995094805397123404473230281277224811727871762326556053034982029323661205358140500969390419237194664104061227317 : Int) * (((3465 * 2 ^ 429 : Nat) : Int) : Int) = (391082007785185492286965185235513956793106386184051861279209569745302414619396903576836089713012941602417784694520691516224814666989 : Int) * 549755813888 * ((3465 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS002G002082P03AtanDown * q11EdgeS002G002082P03AtanH0) = N3.frac (391082007785185492286965185235513956793106386184051861279209569745302414619396903576836089713012941602417784694520691516224814666989) (((3465 * 2 ^ 429 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (44856697817 : Int) * (66363241573043257711352370695782693706950825651739977574363031635740180787646652076878412636645160718122770779247794402797478561 : Int) * (((1 * 2 ^ 507 : Nat) : Int) : Int) = (2976835873398573144227388302707290327910960738738752254311559156340408506716414918784270408292626194988231844351475928090030475260313001337 : Int) * 549755813888 * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS002G002082P03AtanDown * q11EdgeS002G002082P03AtanP6) = N3.frac (2976835873398573144227388302707290327910960738738752254311559156340408506716414918784270408292626194988231844351475928090030475260313001337) (((1 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (2976835873398573144227388302707290327910960738738752254311559156340408506716414918784270408292626194988231844351475928090030475260313001337 : Int) * 1 * (((13 * 2 ^ 507 : Nat) : Int) : Int) = (2976835873398573144227388302707290327910960738738752254311559156340408506716414918784270408292626194988231844351475928090030475260313001337 : Int) * ((1 * 2 ^ 507 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS002G002082P03AtanDown * q11EdgeS002G002082P03AtanP6) / (13 : Rat)) = N3.frac (2976835873398573144227388302707290327910960738738752254311559156340408506716414918784270408292626194988231844351475928090030475260313001337) (((13 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((3465 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt30 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : ((391082007785185492286965185235513956793106386184051861279209569745302414619396903576836089713012941602417784694520691516224814666989 : Int) * ((13 * 2 ^ 507 : Nat) : Int) - (2976835873398573144227388302707290327910960738738752254311559156340408506716414918784270408292626194988231844351475928090030475260313001337 : Int) * ((3465 * 2 ^ 429 : Nat) : Int)) * (((45045 * 2 ^ 507 : Nat) : Int) : Int) = (1536564694594270202070185058691582893081378374000792782918191308982229722538439758505367068775787587187435309933836860129558487229133762773641326808375645503 : Int) * ((3465 * 2 ^ 429 : Nat) : Int) * ((13 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS002G002082P03AtanDown * q11EdgeS002G002082P03AtanH0) - ((q11EdgeS002G002082P03AtanDown * q11EdgeS002G002082P03AtanP6) / (13 : Rat))) = N3.frac (1536564694594270202070185058691582893081378374000792782918191308982229722538439758505367068775787587187435309933836860129558487229133762773641326808375645503) (((45045 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((3465 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt35 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt37 : ((391082007785185492286965185235513956793106386184051861279209569745302414619396903576836089713012941602417784694520691516224814666989 : Int) * ((13 * 2 ^ 507 : Nat) : Int) + (2976835873398573144227388302707290327910960738738752254311559156340408506716414918784270408292626194988231844351475928090030475260313001337 : Int) * ((3465 * 2 ^ 429 : Nat) : Int)) * (((45045 * 2 ^ 507 : Nat) : Int) : Int) = (1536564694594290831542787710803472388882316135522765205876110768535352101643393197536318613531174762181364777833368128576239842957315426684834880777474910913 : Int) * ((3465 * 2 ^ 429 : Nat) : Int) * ((13 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS002G002082P03AtanDown * q11EdgeS002G002082P03AtanH0) + ((q11EdgeS002G002082P03AtanDown * q11EdgeS002G002082P03AtanP6) / (13 : Rat))) = N3.frac (1536564694594290831542787710803472388882316135522765205876110768535352101643393197536318613531174762181364777833368128576239842957315426684834880777474910913) (((45045 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((89713395635 : Int) * 549755813888 - (44856697817 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := rfl
  have hBridge43 : (q11EdgeS002G002082P03AtanUp - q11EdgeS002G002082P03AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt47 : ((1536564694594290831542787710803472388882316135522765205876110768535352101643393197536318613531174762181364777833368128576239842957315426684834880777474910913 : Int) * 1099511627776 + (1 : Int) * ((45045 * 2 ^ 507 : Nat) : Int)) * (((45045 * 2 ^ 507 : Nat) : Int) : Int) = (1536564694611456256768493749629471418083492060357048116439629277506354387440063713890705374072961772485624420880352308765737372416339529964189561052331092673 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS002G002082P03AtanDown * q11EdgeS002G002082P03AtanH0) + ((q11EdgeS002G002082P03AtanDown * q11EdgeS002G002082P03AtanP6) / (13 : Rat))) + (q11EdgeS002G002082P03AtanUp - q11EdgeS002G002082P03AtanDown)) = N3.frac (1536564694611456256768493749629471418083492060357048116439629277506354387440063713890705374072961772485624420880352308765737372416339529964189561052331092673) (((45045 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS002G002082P03AtanSeries.lo = N3.frac (1536564694594270202070185058691582893081378374000792782918191308982229722538439758505367068775787587187435309933836860129558487229133762773641326808375645503) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_a95f4f9c79427756
  have hBridge52 : q11EdgeS002G002082P03AtanSeries.hi = N3.frac (1536564694611456256768493749629471418083492060357048116439629277506354387440063713890705374072961772485624420880352308765737372416339529964189561052331092673) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_985ebbd8474b0f69
  have hInt53 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt54 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt55 : (1536564694594270202070185058691582893081378374000792782918191308982229722538439758505367068775787587187435309933836860129558487229133762773641326808375645503 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) = (1536564694594270202070185058691582893081378374000792782918191308982229722538439758505367068775787587187435309933836860129558487229133762773641326808375645503 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS002G002082P03AtanDown * q11EdgeS002G002082P03AtanH0) - ((q11EdgeS002G002082P03AtanDown * q11EdgeS002G002082P03AtanP6) / (13 : Rat))) = q11EdgeS002G002082P03AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt58 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt59 : (1536564694611456256768493749629471418083492060357048116439629277506354387440063713890705374072961772485624420880352308765737372416339529964189561052331092673 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) = (1536564694611456256768493749629471418083492060357048116439629277506354387440063713890705374072961772485624420880352308765737372416339529964189561052331092673 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS002G002082P03AtanDown * q11EdgeS002G002082P03AtanH0) + ((q11EdgeS002G002082P03AtanDown * q11EdgeS002G002082P03AtanP6) / (13 : Rat))) + (q11EdgeS002G002082P03AtanUp - q11EdgeS002G002082P03AtanDown)) = q11EdgeS002G002082P03AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_ec16266f2c66eb78 : q11EdgeS002G002082P03AtanShifted.lo = N3.frac (1536564694594270202070185058691582893081378374000792782918191308982229722538439758505367068775787587187435309933836860129558487229133762773641326808375645503) (((45045 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS002G002082P03AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_d58e2ef0eed8d430 : q11EdgeS002G002082P03AtanShifted.hi = N3.frac (1536564694611456256768493749629471418083492060357048116439629277506354387440063713890705374072961772485624420880352308765737372416339529964189561052331092673) (((45045 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS002G002082P03AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G002082P03AtanShifted_exact : atanS q11EdgeS002G002082P03AtanReduced = q11EdgeS002G002082P03AtanShifted := by
  refine q11AtanS082_exact q11EdgeS002G002082P03AtanReduced q11EdgeS002G002082P03AtanRatio q11EdgeS002G002082P03AtanIndex q11EdgeS002G002082P03AtanSeries q11EdgeS002G002082P03AtanShifted
    q11EdgeS002G002082P03AtanIndex_exact q11EdgeS002G002082P03AtanRatio_exact q11EdgeS002G002082P03AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G002082P03AtanSeries.lo = N3.frac (1536564694594270202070185058691582893081378374000792782918191308982229722538439758505367068775787587187435309933836860129558487229133762773641326808375645503) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_a95f4f9c79427756
  have hBridge5 : q11EdgeS002G002082P03AtanSeries.hi = N3.frac (1536564694611456256768493749629471418083492060357048116439629277506354387440063713890705374072961772485624420880352308765737372416339529964189561052331092673) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_985ebbd8474b0f69
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt8 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt9 : ((0 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) + (1536564694594270202070185058691582893081378374000792782918191308982229722538439758505367068775787587187435309933836860129558487229133762773641326808375645503 : Int) * 1) * (((45045 * 2 ^ 507 : Nat) : Int) : Int) = (1536564694594270202070185058691582893081378374000792782918191308982229722538439758505367068775787587187435309933836860129558487229133762773641326808375645503 : Int) * 1 * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS002G002082P03AtanSeries.lo) = N3.frac (1536564694594270202070185058691582893081378374000792782918191308982229722538439758505367068775787587187435309933836860129558487229133762773641326808375645503) (((45045 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt13 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt14 : ((0 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) + (1536564694611456256768493749629471418083492060357048116439629277506354387440063713890705374072961772485624420880352308765737372416339529964189561052331092673 : Int) * 1) * (((45045 * 2 ^ 507 : Nat) : Int) : Int) = (1536564694611456256768493749629471418083492060357048116439629277506354387440063713890705374072961772485624420880352308765737372416339529964189561052331092673 : Int) * 1 * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS002G002082P03AtanSeries.hi) = N3.frac (1536564694611456256768493749629471418083492060357048116439629277506354387440063713890705374072961772485624420880352308765737372416339529964189561052331092673) (((45045 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS002G002082P03AtanShifted.lo = N3.frac (1536564694594270202070185058691582893081378374000792782918191308982229722538439758505367068775787587187435309933836860129558487229133762773641326808375645503) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_ec16266f2c66eb78
  have hBridge17 : q11EdgeS002G002082P03AtanShifted.hi = N3.frac (1536564694611456256768493749629471418083492060357048116439629277506354387440063713890705374072961772485624420880352308765737372416339529964189561052331092673) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_d58e2ef0eed8d430
  have hInt18 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt19 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt20 : (1536564694594270202070185058691582893081378374000792782918191308982229722538439758505367068775787587187435309933836860129558487229133762773641326808375645503 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) = (1536564694594270202070185058691582893081378374000792782918191308982229722538439758505367068775787587187435309933836860129558487229133762773641326808375645503 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS002G002082P03AtanSeries.lo) = q11EdgeS002G002082P03AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt23 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt24 : (1536564694611456256768493749629471418083492060357048116439629277506354387440063713890705374072961772485624420880352308765737372416339529964189561052331092673 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) = (1536564694611456256768493749629471418083492060357048116439629277506354387440063713890705374072961772485624420880352308765737372416339529964189561052331092673 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS002G002082P03AtanSeries.hi) = q11EdgeS002G002082P03AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS002G002082P03AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_e89b018605bf1126 : q11EdgeS002G002082P03AtanPositive.lo = N3.frac (536155561786994549056947824364437839637492789105907781174788133633319770239188278225866513042123680828424871757448189775073166339342452090395036069494171825993741936819971) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS002G002082P03AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_26dd23ffe72ded38 : q11EdgeS002G002082P03AtanPositive.hi = N3.frac (536155561787322347038070348894749516039477002543715986282684196460260134525700269070171706509968935099093052753087236909507873355840681517077675319094877315901117223993597) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS002G002082P03AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G002082P03AtanPositive_exact : atanP q11EdgeS002G002082P03AtanMagnitude = q11EdgeS002G002082P03AtanPositive := by
  refine q11AtanP082_exact q11EdgeS002G002082P03AtanMagnitude q11EdgeS002G002082P03AtanReduced q11EdgeS002G002082P03AtanShifted q11EdgeS002G002082P03AtanPositive
    q11EdgeS002G002082P03AtanReduced_exact q11EdgeS002G002082P03AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G002082P03AtanMagnitude = N3.frac (88914392022429974511) (7254868277500000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (7254868277500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7254868277499999999 rfl
  have hInt7 : (1 : Int) * 7254868277500000000 < (88914392022429974511 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 81659523744929974510 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS002G002082P03AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS002G002082P03AtanShifted.lo = N3.frac (1536564694594270202070185058691582893081378374000792782918191308982229722538439758505367068775787587187435309933836860129558487229133762773641326808375645503) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_ec16266f2c66eb78
  have hBridge24 : q11EdgeS002G002082P03AtanShifted.hi = N3.frac (1536564694611456256768493749629471418083492060357048116439629277506354387440063713890705374072961772485624420880352308765737372416339529964189561052331092673) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_d58e2ef0eed8d430
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt33 : ((157079632679489661923 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) - (1536564694611456256768493749629471418083492060357048116439629277506354387440063713890705374072961772485624420880352308765737372416339529964189561052331092673 : Int) * 100000000000000000000) * (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) = (536155561786994549056947824364437839637492789105907781174788133633319770239188278225866513042123680828424871757448189775073166339342452090395036069494171825993741936819971 : Int) * 100000000000000000000 * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS002G002082P03AtanShifted.hi) = N3.frac (536155561786994549056947824364437839637492789105907781174788133633319770239188278225866513042123680828424871757448189775073166339342452090395036069494171825993741936819971) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt42 : (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt43 : ((314159265358979323847 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) - (1536564694594270202070185058691582893081378374000792782918191308982229722538439758505367068775787587187435309933836860129558487229133762773641326808375645503 : Int) * 200000000000000000000) * (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) = (536155561787322347038070348894749516039477002543715986282684196460260134525700269070171706509968935099093052753087236909507873355840681517077675319094877315901117223993597 : Int) * 200000000000000000000 * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS002G002082P03AtanShifted.lo) = N3.frac (536155561787322347038070348894749516039477002543715986282684196460260134525700269070171706509968935099093052753087236909507873355840681517077675319094877315901117223993597) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS002G002082P03AtanPositive.lo = N3.frac (536155561786994549056947824364437839637492789105907781174788133633319770239188278225866513042123680828424871757448189775073166339342452090395036069494171825993741936819971) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_e89b018605bf1126
  have hBridge46 : q11EdgeS002G002082P03AtanPositive.hi = N3.frac (536155561787322347038070348894749516039477002543715986282684196460260134525700269070171706509968935099093052753087236909507873355840681517077675319094877315901117223993597) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_26dd23ffe72ded38
  have hInt47 : (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt48 : (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt49 : (536155561786994549056947824364437839637492789105907781174788133633319770239188278225866513042123680828424871757448189775073166339342452090395036069494171825993741936819971 : Int) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) = (536155561786994549056947824364437839637492789105907781174788133633319770239188278225866513042123680828424871757448189775073166339342452090395036069494171825993741936819971 : Int) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS002G002082P03AtanShifted.hi) = q11EdgeS002G002082P03AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt52 : (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt53 : (536155561787322347038070348894749516039477002543715986282684196460260134525700269070171706509968935099093052753087236909507873355840681517077675319094877315901117223993597 : Int) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) = (536155561787322347038070348894749516039477002543715986282684196460260134525700269070171706509968935099093052753087236909507873355840681517077675319094877315901117223993597 : Int) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS002G002082P03AtanShifted.lo) = q11EdgeS002G002082P03AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS002G002082P03AtanValue_exact : atanI q11EdgeS002G002082P03AtanArgument = q11EdgeS002G002082P03AtanValue := by
  refine q11AtanI082_exact q11EdgeS002G002082P03AtanArgument q11EdgeS002G002082P03AtanMagnitude q11EdgeS002G002082P03AtanPositive q11EdgeS002G002082P03AtanValue
    q11EdgeS002G002082P03AtanMagnitude_exact q11EdgeS002G002082P03AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G002082P03AtanArgument = N3.frac (88914392022429974511) (7254868277500000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (7254868277500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7254868277499999999 rfl
  have hInt7 : (0 : Int) * 7254868277500000000 ≤ (88914392022429974511 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 88914392022429974511 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS002G002082P03AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS002G002082P03AtanPositive.lo = N3.frac (536155561786994549056947824364437839637492789105907781174788133633319770239188278225866513042123680828424871757448189775073166339342452090395036069494171825993741936819971) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_e89b018605bf1126
  have hBridge10 : q11EdgeS002G002082P03AtanPositive.hi = N3.frac (536155561787322347038070348894749516039477002543715986282684196460260134525700269070171706509968935099093052753087236909507873355840681517077675319094877315901117223993597) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_26dd23ffe72ded38
  have hInt11 : 0 < ((859165191650390625 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt12 : (1637593729733 : Int) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) ≤ (536155561786994549056947824364437839637492789105907781174788133633319770239188278225866513042123680828424871757448189775073166339342452090395036069494171825993741936819971 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 23159777900044057782544350360014416997053224799781982757473114047962621207154187337298982999324831101687852423613037420536418490237552962447936075295825742201263275114496 rfl
  have hInt13 : (536155561786994549056947824364437839637492789105907781174788133633319770239188278225866513042123680828424871757448189775073166339342452090395036069494171825993741936819971 : Int) * 1099511627776 < ((1637593729733 : Int)+1) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 336825280529354649577670810513030514183607519741257698498080742582629045929194849099998139336662358251001822104038191579976743914814711515303976828179374257798736724885503 rfl
  have hBridge14 : (rdn q11EdgeS002G002082P03AtanPositive.lo) = N3.frac (1637593729733) 1099511627776 := root129_rdn_cert (1637593729733 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((859165191650390625 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt16 : ((1637593729735 : Int)-1) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) < (536155561787322347038070348894749516039477002543715986282684196460260134525700269070171706509968935099093052753087236909507873355840681517077675319094877315901117223993597 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 23592411276358816443810362851998919075905020130420050972683379758586848635217000461139699082325019433075250023854821719639980438917217572954874417858367210190240871350271 rfl
  have hInt17 : (536155561787322347038070348894749516039477002543715986282684196460260134525700269070171706509968935099093052753087236909507873355840681517077675319094877315901117223993597 : Int) * 1099511627776 ≤ (1637593729735 : Int) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 336392647153039890916404798021046012104755724410619630282870476872004818501132035976157423253662169919614424503796407280873181966135046904797038485616832789809759128649728 rfl
  have hBridge18 : (rup q11EdgeS002G002082P03AtanPositive.hi) = N3.frac (1637593729735) 1099511627776 := root129_rup_cert (1637593729735 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS002G002082P03AtanValue.lo = N3.frac (1637593729733) (1099511627776) := rfl
  have hBridge20 : q11EdgeS002G002082P03AtanValue.hi = N3.frac (1637593729735) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1637593729733 : Int) * 1099511627776 = (1637593729733 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS002G002082P03AtanPositive.lo) = q11EdgeS002G002082P03AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1637593729735 : Int) * 1099511627776 = (1637593729735 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS002G002082P03AtanPositive.hi) = q11EdgeS002G002082P03AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS002G002082P03 : EV := ⟨⟨((-295535501321 : Rat) / 549755813888), ((-591071002635 : Rat) / 1099511627776)⟩, ⟨((1264355126857 : Rat) / 2199023255552), ((1264355126863 : Rat) / 2199023255552)⟩, ⟨((1637593729733 : Rat) / 1099511627776), ((1637593729735 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS002G002082P03AtU_exact : edge q11EdgeS002G002082P03U q11EdgeS002G002082Y = q11EdgeS002G002082P03 := by
  refine q11Edge082_exact q11EdgeS002G002082P03U q11EdgeS002G002082Y q11EdgeS002G002082P03LogArgument q11EdgeS002G002082P03AtanArgument q11EdgeS002G002082P03LogValue q11EdgeS002G002082P03AtanValue q11EdgeS002G002082P03
    q11EdgeS002G002082P03LogArgument_exact q11EdgeS002G002082P03AtanArgument_exact q11EdgeS002G002082P03LogValue_exact q11EdgeS002G002082P03AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G002082P03U = N3.frac (88914392022429974511) (50200732685203851250) := rfl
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
  have hInt17 : 0 < (50200732685203851250 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 50200732685203851249 rfl
  have hInt18 : (0 : Int) * 50200732685203851250 ≤ (88914392022429974511 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 88914392022429974511 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS002G002082P03U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (40160586148163081 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 40160586148163080 rfl
  have hInt22 : (0 : Int) * 40160586148163081 ≤ (5803894622000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5803894622000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS002G002082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS002G002082P03LogValue.lo = N3.frac (1264355126857) (1099511627776) := rfl
  have hBridge25 : q11EdgeS002G002082P03LogValue.hi = N3.frac (1264355126863) (1099511627776) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (1264355126857 : Int) * (2199023255552 : Int) = (1264355126857 : Int) * 2 * 1099511627776 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G002082P03LogValue.lo) = N3.frac (1264355126857) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (1264355126863 : Int) * (2199023255552 : Int) = (1264355126863 : Int) * 2 * 1099511627776 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G002082P03LogValue.hi) = N3.frac (1264355126863) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS002G002082P03AtanValue.lo = N3.frac (1637593729733) (1099511627776) := rfl
  have hBridge37 : q11EdgeS002G002082P03AtanValue.hi = N3.frac (1637593729735) (1099511627776) := rfl
  have hInt38 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((1264355126857 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-934668128695 : Int) * 2199023255552 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G002082P03LogValue.lo) - (1 : Rat)) = N3.frac (-934668128695) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (50200732685203851250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (22078515724102533551308668928000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (88914392022429974511 : Int) * (-934668128695 : Int) * (22078515724102533551308668928000 : Int) = (-16621089681131652148574583538629 : Int) * 50200732685203851250 * 2199023255552 := rfl
  have hBridge47 : (q11EdgeS002G002082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G002082P03LogValue.lo) - (1 : Rat))) = N3.frac (-16621089681131652148574583538629) (22078515724102533551308668928000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (40160586148163081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (344976808189102086739197952 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (5803894622000000 : Int) * (1637593729733 : Int) * (344976808189102086739197952 : Int) = (74253292507955314030671875 : Int) * 40160586148163081 * 1099511627776 := rfl
  have hBridge52 : (q11EdgeS002G002082Y * q11EdgeS002G002082P03AtanValue.lo) = N3.frac (74253292507955314030671875) (344976808189102086739197952) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (22078515724102533551308668928000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (344976808189102086739197952 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (22078515724102533551308668928000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-16621089681131652148574583538629 : Int) * 344976808189102086739197952 + (74253292507955314030671875 : Int) * 22078515724102533551308668928000) * (22078515724102533551308668928000 : Int) = (-11868878960622512050611583538629 : Int) * 22078515724102533551308668928000 * 344976808189102086739197952 := rfl
  have hBridge57 : ((q11EdgeS002G002082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G002082P03LogValue.lo) - (1 : Rat))) + (q11EdgeS002G002082Y * q11EdgeS002G002082P03AtanValue.lo)) = N3.frac (-11868878960622512050611583538629) (22078515724102533551308668928000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((1264355126863 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-934668128689 : Int) * 2199023255552 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G002082P03LogValue.hi) - (1 : Rat)) = N3.frac (-934668128689) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (50200732685203851250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (110392578620512667756543344640000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (88914392022429974511 : Int) * (-934668128689 : Int) * (110392578620512667756543344640000 : Int) = (-83105448405124774390738337846079 : Int) * 50200732685203851250 * 2199023255552 := rfl
  have hBridge67 : (q11EdgeS002G002082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G002082P03LogValue.hi) - (1 : Rat))) = N3.frac (-83105448405124774390738337846079) (110392578620512667756543344640000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (40160586148163081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (344976808189102086739197952 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (5803894622000000 : Int) * (1637593729735 : Int) * (344976808189102086739197952 : Int) = (74253292508045999884140625 : Int) * 40160586148163081 * 1099511627776 := rfl
  have hBridge72 : (q11EdgeS002G002082Y * q11EdgeS002G002082P03AtanValue.hi) = N3.frac (74253292508045999884140625) (344976808189102086739197952) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (110392578620512667756543344640000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (344976808189102086739197952 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (110392578620512667756543344640000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-83105448405124774390738337846079 : Int) * 344976808189102086739197952 + (74253292508045999884140625 : Int) * 110392578620512667756543344640000) * (110392578620512667756543344640000 : Int) = (-59344394802550054427813337846079 : Int) * 110392578620512667756543344640000 * 344976808189102086739197952 := rfl
  have hBridge77 : ((q11EdgeS002G002082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G002082P03LogValue.hi) - (1 : Rat))) + (q11EdgeS002G002082Y * q11EdgeS002G002082P03AtanValue.hi)) = N3.frac (-59344394802550054427813337846079) (110392578620512667756543344640000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (22078515724102533551308668928000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-591071002642 : Int) * 22078515724102533551308668928000 ≤ (-11868878960622512050611583538629 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 22069920746341981620413342416896 rfl
  have hInt80 : (-11868878960622512050611583538629 : Int) * 1099511627776 < ((-591071002642 : Int)+1) * 22078515724102533551308668928000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 8594977760551930895326511103 rfl
  have hBridge81 : (rdn ((q11EdgeS002G002082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G002082P03LogValue.lo) - (1 : Rat))) + (q11EdgeS002G002082Y * q11EdgeS002G002082P03AtanValue.lo))) = N3.frac (-591071002642) 1099511627776 := root129_rdn_cert (-591071002642 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (110392578620512667756543344640000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-591071002635 : Int)-1) * 110392578620512667756543344640000 < (-59344394802550054427813337846079 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 66475827556784082531549441949695 rfl
  have hInt84 : (-59344394802550054427813337846079 : Int) * 1099511627776 ≤ (-591071002635 : Int) * 110392578620512667756543344640000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 43916751063728585224993902690304 rfl
  have hBridge85 : (rup ((q11EdgeS002G002082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G002082P03LogValue.hi) - (1 : Rat))) + (q11EdgeS002G002082Y * q11EdgeS002G002082P03AtanValue.hi))) = N3.frac (-591071002635) 1099511627776 := root129_rup_cert (-591071002635 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS002G002082P03.g.lo = N3.frac (-295535501321) (549755813888) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-591071002642 : Int) * 549755813888 = (-295535501321 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS002G002082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G002082P03LogValue.lo) - (1 : Rat))) + (q11EdgeS002G002082Y * q11EdgeS002G002082P03AtanValue.lo))) = q11EdgeS002G002082P03.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS002G002082P03.g.hi = N3.frac (-591071002635) (1099511627776) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-591071002635 : Int) * 1099511627776 = (-591071002635 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS002G002082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G002082P03LogValue.hi) - (1 : Rat))) + (q11EdgeS002G002082Y * q11EdgeS002G002082P03AtanValue.hi))) = q11EdgeS002G002082P03.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS002G002082P03.l.lo = N3.frac (1264355126857) (2199023255552) := rfl
  have hInt97 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (1264355126857 : Int) * 2199023255552 = (1264355126857 : Int) * 2199023255552 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G002082P03LogValue.lo) = q11EdgeS002G002082P03.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS002G002082P03.l.hi = N3.frac (1264355126863) (2199023255552) := rfl
  have hInt102 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1264355126863 : Int) * 2199023255552 = (1264355126863 : Int) * 2199023255552 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G002082P03LogValue.hi) = q11EdgeS002G002082P03.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS002G002082P03.a.lo = N3.frac (1637593729733) (1099511627776) := rfl
  have hInt107 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (1637593729733 : Int) * 1099511627776 = (1637593729733 : Int) * 1099511627776 := rfl
  have hBridge110 : q11EdgeS002G002082P03AtanValue.lo = q11EdgeS002G002082P03.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS002G002082P03.a.hi = N3.frac (1637593729735) (1099511627776) := rfl
  have hInt112 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (1637593729735 : Int) * 1099511627776 = (1637593729735 : Int) * 1099511627776 := rfl
  have hBridge115 : q11EdgeS002G002082P03AtanValue.hi = q11EdgeS002G002082P03.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS002G002082P03_exact : edge (q11EdgeS002G002082X - pinnedEdge 3) q11EdgeS002G002082Y = q11EdgeS002G002082P03 := by
  rw [q11EdgeS002G002082P03U_exact]
  exact q11EdgeS002G002082P03AtU_exact

end Li2Lean.P0.Q11Data
end
