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
def q11EdgeS002G002082P01U : Rat := ((202929150387461874647 : Rat) / 100401465370407702500)
def q11EdgeS002G002082P01LogArgument : Rat := ((41390772531872621177196224404967541374609 : Rat) / 10080454248525177093770191071328506250000)
def q11EdgeS002G002082P01AtanArgument : Rat := ((202929150387461874647 : Rat) / 14509736555000000000)
theorem q11EdgeS002G002082P01U_exact : q11EdgeS002G002082X - pinnedEdge 1 = q11EdgeS002G002082P01U := by
  have hBridge1 : q11EdgeS002G002082X = N3.frac (481159399802729526169) (200802930740815405000) := rfl
  have hBridge2 : pinnedEdge 1 = N3.frac (12) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (200802930740815405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (100401465370407702500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((481159399802729526169 : Int) * 32 - (12 : Int) * 200802930740815405000) * (100401465370407702500 : Int) = (202929150387461874647 : Int) * 200802930740815405000 * 32 := rfl
  have hBridge7 : (q11EdgeS002G002082X - pinnedEdge 1) = N3.frac (202929150387461874647) (100401465370407702500) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS002G002082P01U = N3.frac (202929150387461874647) (100401465370407702500) := rfl
  have hInt9 : (100401465370407702500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (100401465370407702500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (202929150387461874647 : Int) * 100401465370407702500 = (202929150387461874647 : Int) * 100401465370407702500 := rfl
  have hBridge12 : (q11EdgeS002G002082X - pinnedEdge 1) = q11EdgeS002G002082P01U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS002G002082P01LogArgument_exact : q11EdgeS002G002082P01U ^ 2 + q11EdgeS002G002082Y ^ 2 = q11EdgeS002G002082P01LogArgument := by
  have hBridge1 : q11EdgeS002G002082P01U = N3.frac (202929150387461874647) (100401465370407702500) := rfl
  have hInt2 : (100401465370407702500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (100401465370407702500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (10080454248525177093770191071328506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (202929150387461874647 : Int) * (202929150387461874647 : Int) * (10080454248525177093770191071328506250000 : Int) = (41180240076977117909171224404967541374609 : Int) * 100401465370407702500 * 100401465370407702500 := rfl
  have hBridge6 : (q11EdgeS002G002082P01U * q11EdgeS002G002082P01U) = N3.frac (41180240076977117909171224404967541374609) (10080454248525177093770191071328506250000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G002082P01U ^ 2) = (q11EdgeS002G002082P01U * q11EdgeS002G002082P01U) := pow_two q11EdgeS002G002082P01U
  have hBridge8 : (q11EdgeS002G002082P01U ^ 2) = N3.frac (41180240076977117909171224404967541374609) (10080454248525177093770191071328506250000) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G002082Y = N3.frac (5803894622000000) (40160586148163081) := rfl
  have hInt10 : (40160586148163081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (40160586148163081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1612872679764028335003230571412561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (5803894622000000 : Int) * (5803894622000000 : Int) * (1612872679764028335003230571412561 : Int) = (33685192783280522884000000000000 : Int) * 40160586148163081 * 40160586148163081 := rfl
  have hBridge14 : (q11EdgeS002G002082Y * q11EdgeS002G002082Y) = N3.frac (33685192783280522884000000000000) (1612872679764028335003230571412561) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS002G002082Y ^ 2) = (q11EdgeS002G002082Y * q11EdgeS002G002082Y) := pow_two q11EdgeS002G002082Y
  have hBridge16 : (q11EdgeS002G002082Y ^ 2) = N3.frac (33685192783280522884000000000000) (1612872679764028335003230571412561) := hBridge15.trans hBridge14
  have hInt17 : (10080454248525177093770191071328506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1612872679764028335003230571412561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (10080454248525177093770191071328506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((41180240076977117909171224404967541374609 : Int) * 1612872679764028335003230571412561 + (33685192783280522884000000000000 : Int) * 10080454248525177093770191071328506250000) * (10080454248525177093770191071328506250000 : Int) = (41390772531872621177196224404967541374609 : Int) * 10080454248525177093770191071328506250000 * 1612872679764028335003230571412561 := rfl
  have hBridge21 : ((q11EdgeS002G002082P01U ^ 2) + (q11EdgeS002G002082Y ^ 2)) = N3.frac (41390772531872621177196224404967541374609) (10080454248525177093770191071328506250000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS002G002082P01LogArgument = N3.frac (41390772531872621177196224404967541374609) (10080454248525177093770191071328506250000) := rfl
  have hInt23 : (10080454248525177093770191071328506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (10080454248525177093770191071328506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (41390772531872621177196224404967541374609 : Int) * 10080454248525177093770191071328506250000 = (41390772531872621177196224404967541374609 : Int) * 10080454248525177093770191071328506250000 := rfl
  have hBridge26 : ((q11EdgeS002G002082P01U ^ 2) + (q11EdgeS002G002082Y ^ 2)) = q11EdgeS002G002082P01LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS002G002082P01AtanArgument_exact : q11EdgeS002G002082P01U / q11EdgeS002G002082Y = q11EdgeS002G002082P01AtanArgument := by
  have hBridge1 : q11EdgeS002G002082P01U = N3.frac (202929150387461874647) (100401465370407702500) := rfl
  have hBridge2 : q11EdgeS002G002082Y = N3.frac (5803894622000000) (40160586148163081) := rfl
  have hInt3 : (100401465370407702500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (40160586148163081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (14509736555000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5803894622000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (202929150387461874647 : Int) * 40160586148163081 * (14509736555000000000 : Int) = (202929150387461874647 : Int) * 100401465370407702500 * (5803894622000000 : Int) := rfl
  have hBridge8 : (q11EdgeS002G002082P01U / q11EdgeS002G002082Y) = N3.frac (202929150387461874647) (14509736555000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS002G002082P01AtanArgument = N3.frac (202929150387461874647) (14509736555000000000) := rfl
  have hInt10 : (14509736555000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (14509736555000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (202929150387461874647 : Int) * 14509736555000000000 = (202929150387461874647 : Int) * 14509736555000000000 := rfl
  have hBridge13 : (q11EdgeS002G002082P01U / q11EdgeS002G002082Y) = q11EdgeS002G002082P01AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS002G002082P01LogK : Int := 2
def q11EdgeS002G002082P01LogDown : Rat := ((1128660340085 : Rat) / 1099511627776)
def q11EdgeS002G002082P01LogUp : Rat := ((564330170043 : Rat) / 549755813888)
def q11EdgeS002G002082P01LogY : Rat := ((29148712309 : Rat) / 2228171967861)
theorem q11EdgeS002G002082P01LogK_exact : logRed q11EdgeS002G002082P01LogArgument = q11EdgeS002G002082P01LogK := by
  have hBridge1 : q11EdgeS002G002082P01LogArgument = N3.frac (41390772531872621177196224404967541374609) (10080454248525177093770191071328506250000) := rfl
  have hInt2 : (10080454248525177093770191071328506250000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (4627462485614369027683146113306904782289 : Int) * 41390772531872621177196224404967541374609 + (-19000557159401887757326770772183354665590 : Int) * 10080454248525177093770191071328506250000 = 1 := rfl
  have hBridge4 : q11EdgeS002G002082P01LogArgument.num = (41390772531872621177196224404967541374609 : Int) ∧ q11EdgeS002G002082P01LogArgument.den = (10080454248525177093770191071328506250000 : Nat) := N3.canonical hInt2 (4627462485614369027683146113306904782289) (-19000557159401887757326770772183354665590) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 134 ≤ 41390772531872621177196224404967541374609 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (41390772531872621177196224404967541374609 : Nat) < 2 ^ (134 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 41390772531872621177196224404967541374609 = 134 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 132 ≤ 10080454248525177093770191071328506250000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (10080454248525177093770191071328506250000 : Nat) < 2 ^ (132 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 10080454248525177093770191071328506250000 = 132 := N3.log2 hInt8 hInt9
  have hBridge11 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt12 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt13 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge14 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (2 : Int) = (4 : Rat) := hBridge14
  have hBridge16 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge15.trans hBridge11
  have hInt17 : (10080454248525177093770191071328506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (40321816994100708375080764285314025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (41390772531872621177196224404967541374609 : Int) * 1 * (40321816994100708375080764285314025000000 : Int) = (41390772531872621177196224404967541374609 : Int) * 10080454248525177093770191071328506250000 * (4 : Int) := rfl
  have hBridge22 : (q11EdgeS002G002082P01LogArgument / pow2z (2 : Int)) = N3.frac (41390772531872621177196224404967541374609) (40321816994100708375080764285314025000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (40321816994100708375080764285314025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 40321816994100708375080764285314024999999 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (41390772531872621177196224404967541374609 : Int) * 3 ≤ (4 : Int) * 40321816994100708375080764285314025000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 37114950380784969968734383926353475876173 rfl
  have hBridge42 : (q11EdgeS002G002082P01LogArgument / pow2z (2 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (40321816994100708375080764285314025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 40321816994100708375080764285314024999999 rfl
  have hInt45 : (2 : Int) * 40321816994100708375080764285314025000000 ≤ (41390772531872621177196224404967541374609 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 43528683607416446781427144644274574123827 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS002G002082P01LogArgument / pow2z (2 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (134 : Int) - 132 = 2 := rfl
  have he : (Nat.log2 q11EdgeS002G002082P01LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS002G002082P01LogArgument.den : Int) = 2 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 41390772531872621177196224404967541374609 : Int) - (Nat.log2 10080454248525177093770191071328506250000 : Int)) = 2
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS002G002082P01LogArgument (2) he hBridge42 hBridge46
theorem q11EdgeS002G002082P01LogDown_exact : rdn (q11EdgeS002G002082P01LogArgument / pow2z q11EdgeS002G002082P01LogK) = q11EdgeS002G002082P01LogDown := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS002G002082P01LogK = pow2z (2 : Int) := by simp only [q11EdgeS002G002082P01LogK]
  have hBridge8 : pow2z q11EdgeS002G002082P01LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G002082P01LogArgument = N3.frac (41390772531872621177196224404967541374609) (10080454248525177093770191071328506250000) := rfl
  have hInt10 : (10080454248525177093770191071328506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (40321816994100708375080764285314025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (41390772531872621177196224404967541374609 : Int) * 1 * (40321816994100708375080764285314025000000 : Int) = (41390772531872621177196224404967541374609 : Int) * 10080454248525177093770191071328506250000 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS002G002082P01LogArgument / pow2z q11EdgeS002G002082P01LogK) = N3.frac (41390772531872621177196224404967541374609) (40321816994100708375080764285314025000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (40321816994100708375080764285314025000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (1128660340085 : Int) * 40321816994100708375080764285314025000000 ≤ (41390772531872621177196224404967541374609 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 18576598668766869662989009720778060539584 rfl
  have hInt18 : (41390772531872621177196224404967541374609 : Int) * 1099511627776 < ((1128660340085 : Int)+1) * 40321816994100708375080764285314025000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 21745218325333838712091754564535964460415 rfl
  have hBridge19 : (rdn (q11EdgeS002G002082P01LogArgument / pow2z q11EdgeS002G002082P01LogK)) = N3.frac (1128660340085) 1099511627776 := root129_rdn_cert (1128660340085 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS002G002082P01LogDown = N3.frac (1128660340085) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1128660340085 : Int) * 1099511627776 = (1128660340085 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS002G002082P01LogArgument / pow2z q11EdgeS002G002082P01LogK)) = q11EdgeS002G002082P01LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS002G002082P01LogUp_exact : rup (q11EdgeS002G002082P01LogArgument / pow2z q11EdgeS002G002082P01LogK) = q11EdgeS002G002082P01LogUp := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS002G002082P01LogK = pow2z (2 : Int) := by simp only [q11EdgeS002G002082P01LogK]
  have hBridge8 : pow2z q11EdgeS002G002082P01LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G002082P01LogArgument = N3.frac (41390772531872621177196224404967541374609) (10080454248525177093770191071328506250000) := rfl
  have hInt10 : (10080454248525177093770191071328506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (40321816994100708375080764285314025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (41390772531872621177196224404967541374609 : Int) * 1 * (40321816994100708375080764285314025000000 : Int) = (41390772531872621177196224404967541374609 : Int) * 10080454248525177093770191071328506250000 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS002G002082P01LogArgument / pow2z q11EdgeS002G002082P01LogK) = N3.frac (41390772531872621177196224404967541374609) (40321816994100708375080764285314025000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (40321816994100708375080764285314025000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((1128660340086 : Int)-1) * 40321816994100708375080764285314025000000 < (41390772531872621177196224404967541374609 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 18576598668766869662989009720778060539583 rfl
  have hInt18 : (41390772531872621177196224404967541374609 : Int) * 1099511627776 ≤ (1128660340086 : Int) * 40321816994100708375080764285314025000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 21745218325333838712091754564535964460416 rfl
  have hBridge19 : (rup (q11EdgeS002G002082P01LogArgument / pow2z q11EdgeS002G002082P01LogK)) = N3.frac (1128660340086) 1099511627776 := root129_rup_cert (1128660340086 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS002G002082P01LogUp = N3.frac (564330170043) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1128660340086 : Int) * 549755813888 = (564330170043 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS002G002082P01LogArgument / pow2z q11EdgeS002G002082P01LogK)) = q11EdgeS002G002082P01LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS002G002082P01LogY_exact : logCoordinate q11EdgeS002G002082P01LogDown = q11EdgeS002G002082P01LogY := by
  have hBridge1 : q11EdgeS002G002082P01LogDown = N3.frac (1128660340085) (1099511627776) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((1128660340085 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (29148712309 : Int) * 1099511627776 * 1 := rfl
  have hBridge7 : (q11EdgeS002G002082P01LogDown - (1 : Rat)) = N3.frac (29148712309) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((1128660340085 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (2228171967861 : Int) * 1099511627776 * 1 := rfl
  have hBridge13 : (q11EdgeS002G002082P01LogDown + (1 : Rat)) = N3.frac (2228171967861) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (2228171967861 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2228171967861 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (29148712309 : Int) * 1099511627776 * (2228171967861 : Int) = (29148712309 : Int) * 1099511627776 * (2228171967861 : Int) := rfl
  have hBridge19 : ((q11EdgeS002G002082P01LogDown - (1 : Rat)) / (q11EdgeS002G002082P01LogDown + (1 : Rat))) = N3.frac (29148712309) (2228171967861) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS002G002082P01LogDown = ((q11EdgeS002G002082P01LogDown - (1 : Rat)) / (q11EdgeS002G002082P01LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS002G002082P01LogDown = N3.frac (29148712309) (2228171967861) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS002G002082P01LogY = N3.frac (29148712309) (2228171967861) := rfl
  have hInt23 : (2228171967861 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (2228171967861 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (29148712309 : Int) * 2228171967861 = (29148712309 : Int) * 2228171967861 := rfl
  have hBridge26 : logCoordinate q11EdgeS002G002082P01LogDown = q11EdgeS002G002082P01LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS002G002082P01LogH0 : Rat := ((55303583448004081152088593657749361723816336729898961513156991996225284505467065300891938921681812174377660288388940153362812 : Rat) / 55300428492966610142445876441280479846761651762344791479454791854155903904828932437534085178124907390364391911349257973477685)
def q11EdgeS002G002082P01LogH1 : Rat := ((3713252025220752877936073250929620308571475033948372322186816525302611459003900980705514641070443967 : Rat) / 11138612205420341131988069988575506990667306532003871426932479125357342089805945337272579970046307485)
def q11EdgeS002G002082P01LogH2 : Rat := ((448762707333188689239585157494538148641802410082524583186664011291744607712 : Rat) / 2243539249944847750263183388803947924327763354857965469140069843350599721285)
def q11EdgeS002G002082P01LogH3 : Rat := ((12912966562162761337082250298842181044418819994411 : Rat) / 90378734320127819343962581251145293949534443287817)
def q11EdgeS002G002082P01LogH4 : Rat := ((2022959271438541815521180 : Rat) / 18204084500659057795356177)
def q11EdgeS002G002082P01LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS002G002082P01LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS002G002082P01LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS002G002082P01LogP1 : Rat := ((849647429272848111481 : Rat) / 4964750318361561216915321)
def q11EdgeS002G002082P01LogP2 : Rat := ((721900754069959433929120156636748204013361 : Rat) / 24648745723671223457444340341221443804418484533041)
def q11EdgeS002G002082P01LogP3 : Rat := ((613361119885671576596870565420330628810587311288833053741497641 : Rat) / 122374868178809877287082730298397159508787092083161752862185627819123621161)
def q11EdgeS002G002082P01LogP4 : Rat := ((521140698726776052210584369661016193728402712050169637665301872122872801507466516321 : Rat) / 607560665750200425381167453922300381309125810836574805105407952292218659443960654760322543820707681)
def q11EdgeS002G002082P01LogP5 : Rat := ((442785854962661101682982403323342611110128349176207467869712725520749309665345854171416197608026913981401 : Rat) / 3016387008707269644133411442251662537096090096127897717061170464772140212990669042047313736988631312201694104255414071280601)
def q11EdgeS002G002082P01LogP6 : Rat := ((376211863387405180360315625400339764718396077383312872030349873913387440427015716814776774007999752795705566434474697608564881 : Rat) / 14975608361781094292178866666113490482303163280974972208569809963411835125890459646854261694151089732153021056710283322522423617378012637909446987921)
theorem q11EdgeS002G002082P01LogH6_exact : hsum (q11EdgeS002G002082P01LogY ^ 2) 6 0 = q11EdgeS002G002082P01LogH6 := by
  have hBridge1 : q11EdgeS002G002082P01LogY = N3.frac (29148712309) (2228171967861) := rfl
  have hInt2 : (2228171967861 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2228171967861 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4964750318361561216915321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (29148712309 : Int) * (29148712309 : Int) * (4964750318361561216915321 : Int) = (849647429272848111481 : Int) * 2228171967861 * 2228171967861 := rfl
  have hBridge6 : (q11EdgeS002G002082P01LogY * q11EdgeS002G002082P01LogY) = N3.frac (849647429272848111481) (4964750318361561216915321) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G002082P01LogY ^ 2) = (q11EdgeS002G002082P01LogY * q11EdgeS002G002082P01LogY) := pow_two q11EdgeS002G002082P01LogY
  have hBridge8 : (q11EdgeS002G002082P01LogY ^ 2) = N3.frac (849647429272848111481) (4964750318361561216915321) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G002082P01LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS002G002082P01LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS002G002082P01LogH5_exact : hsum (q11EdgeS002G002082P01LogY ^ 2) 5 1 = q11EdgeS002G002082P01LogH5 := by
  have hBridge1 : q11EdgeS002G002082P01LogY = N3.frac (29148712309) (2228171967861) := rfl
  have hInt2 : (2228171967861 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2228171967861 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4964750318361561216915321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (29148712309 : Int) * (29148712309 : Int) * (4964750318361561216915321 : Int) = (849647429272848111481 : Int) * 2228171967861 * 2228171967861 := rfl
  have hBridge6 : (q11EdgeS002G002082P01LogY * q11EdgeS002G002082P01LogY) = N3.frac (849647429272848111481) (4964750318361561216915321) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G002082P01LogY ^ 2) = (q11EdgeS002G002082P01LogY * q11EdgeS002G002082P01LogY) := pow_two q11EdgeS002G002082P01LogY
  have hBridge8 : (q11EdgeS002G002082P01LogY ^ 2) = N3.frac (849647429272848111481) (4964750318361561216915321) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G002082P01LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G002082P01LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (4964750318361561216915321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (849647429272848111481 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 4964750318361561216915321 * 1 := rfl
  have hBridge23 : ((q11EdgeS002G002082P01LogY ^ 2) * q11EdgeS002G002082P01LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS002G002082P01LogY ^ 2) * q11EdgeS002G002082P01LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS002G002082P01LogY ^ 2) * q11EdgeS002G002082P01LogH6)) = q11EdgeS002G002082P01LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G002082P01LogY ^ 2) 5 0 q11EdgeS002G002082P01LogH6 q11EdgeS002G002082P01LogH5 q11EdgeS002G002082P01LogH6_exact hBridge32
theorem q11EdgeS002G002082P01LogH4_exact : hsum (q11EdgeS002G002082P01LogY ^ 2) 4 2 = q11EdgeS002G002082P01LogH4 := by
  have hBridge1 : q11EdgeS002G002082P01LogY = N3.frac (29148712309) (2228171967861) := rfl
  have hInt2 : (2228171967861 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2228171967861 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4964750318361561216915321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (29148712309 : Int) * (29148712309 : Int) * (4964750318361561216915321 : Int) = (849647429272848111481 : Int) * 2228171967861 * 2228171967861 := rfl
  have hBridge6 : (q11EdgeS002G002082P01LogY * q11EdgeS002G002082P01LogY) = N3.frac (849647429272848111481) (4964750318361561216915321) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G002082P01LogY ^ 2) = (q11EdgeS002G002082P01LogY * q11EdgeS002G002082P01LogY) := pow_two q11EdgeS002G002082P01LogY
  have hBridge8 : (q11EdgeS002G002082P01LogY ^ 2) = N3.frac (849647429272848111481) (4964750318361561216915321) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G002082P01LogH4 = N3.frac (2022959271438541815521180) (18204084500659057795356177) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G002082P01LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (4964750318361561216915321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (54612253501977173386068531 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (849647429272848111481 : Int) * (1 : Int) * (54612253501977173386068531 : Int) = (849647429272848111481 : Int) * 4964750318361561216915321 * 11 := rfl
  have hBridge23 : ((q11EdgeS002G002082P01LogY ^ 2) * q11EdgeS002G002082P01LogH5) = N3.frac (849647429272848111481) (54612253501977173386068531) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (54612253501977173386068531 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (18204084500659057795356177 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 54612253501977173386068531 + (849647429272848111481 : Int) * 9) * (18204084500659057795356177 : Int) = (2022959271438541815521180 : Int) * 9 * 54612253501977173386068531 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS002G002082P01LogY ^ 2) * q11EdgeS002G002082P01LogH5)) = N3.frac (2022959271438541815521180) (18204084500659057795356177) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (18204084500659057795356177 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (18204084500659057795356177 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (2022959271438541815521180 : Int) * 18204084500659057795356177 = (2022959271438541815521180 : Int) * 18204084500659057795356177 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS002G002082P01LogY ^ 2) * q11EdgeS002G002082P01LogH5)) = q11EdgeS002G002082P01LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G002082P01LogY ^ 2) 4 1 q11EdgeS002G002082P01LogH5 q11EdgeS002G002082P01LogH4 q11EdgeS002G002082P01LogH5_exact hBridge32
theorem q11EdgeS002G002082P01LogH3_exact : hsum (q11EdgeS002G002082P01LogY ^ 2) 3 3 = q11EdgeS002G002082P01LogH3 := by
  have hBridge1 : q11EdgeS002G002082P01LogY = N3.frac (29148712309) (2228171967861) := rfl
  have hInt2 : (2228171967861 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2228171967861 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4964750318361561216915321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (29148712309 : Int) * (29148712309 : Int) * (4964750318361561216915321 : Int) = (849647429272848111481 : Int) * 2228171967861 * 2228171967861 := rfl
  have hBridge6 : (q11EdgeS002G002082P01LogY * q11EdgeS002G002082P01LogY) = N3.frac (849647429272848111481) (4964750318361561216915321) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G002082P01LogY ^ 2) = (q11EdgeS002G002082P01LogY * q11EdgeS002G002082P01LogY) := pow_two q11EdgeS002G002082P01LogY
  have hBridge8 : (q11EdgeS002G002082P01LogY ^ 2) = N3.frac (849647429272848111481) (4964750318361561216915321) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G002082P01LogH3 = N3.frac (12912966562162761337082250298842181044418819994411) (90378734320127819343962581251145293949534443287817) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G002082P01LogH4 = N3.frac (2022959271438541815521180) (18204084500659057795356177) := rfl
  have hInt19 : (4964750318361561216915321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (18204084500659057795356177 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (90378734320127819343962581251145293949534443287817 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (849647429272848111481 : Int) * (2022959271438541815521180 : Int) * (90378734320127819343962581251145293949534443287817 : Int) = (1718802144501430801881548678567623056756667580 : Int) * 4964750318361561216915321 * 18204084500659057795356177 := rfl
  have hBridge23 : ((q11EdgeS002G002082P01LogY ^ 2) * q11EdgeS002G002082P01LogH4) = N3.frac (1718802144501430801881548678567623056756667580) (90378734320127819343962581251145293949534443287817) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (90378734320127819343962581251145293949534443287817 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (90378734320127819343962581251145293949534443287817 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 90378734320127819343962581251145293949534443287817 + (1718802144501430801881548678567623056756667580 : Int) * 7) * (90378734320127819343962581251145293949534443287817 : Int) = (12912966562162761337082250298842181044418819994411 : Int) * 7 * 90378734320127819343962581251145293949534443287817 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS002G002082P01LogY ^ 2) * q11EdgeS002G002082P01LogH4)) = N3.frac (12912966562162761337082250298842181044418819994411) (90378734320127819343962581251145293949534443287817) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (90378734320127819343962581251145293949534443287817 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (90378734320127819343962581251145293949534443287817 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (12912966562162761337082250298842181044418819994411 : Int) * 90378734320127819343962581251145293949534443287817 = (12912966562162761337082250298842181044418819994411 : Int) * 90378734320127819343962581251145293949534443287817 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS002G002082P01LogY ^ 2) * q11EdgeS002G002082P01LogH4)) = q11EdgeS002G002082P01LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G002082P01LogY ^ 2) 3 2 q11EdgeS002G002082P01LogH4 q11EdgeS002G002082P01LogH3 q11EdgeS002G002082P01LogH4_exact hBridge32
theorem q11EdgeS002G002082P01LogH2_exact : hsum (q11EdgeS002G002082P01LogY ^ 2) 2 4 = q11EdgeS002G002082P01LogH2 := by
  have hBridge1 : q11EdgeS002G002082P01LogY = N3.frac (29148712309) (2228171967861) := rfl
  have hInt2 : (2228171967861 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2228171967861 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4964750318361561216915321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (29148712309 : Int) * (29148712309 : Int) * (4964750318361561216915321 : Int) = (849647429272848111481 : Int) * 2228171967861 * 2228171967861 := rfl
  have hBridge6 : (q11EdgeS002G002082P01LogY * q11EdgeS002G002082P01LogY) = N3.frac (849647429272848111481) (4964750318361561216915321) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G002082P01LogY ^ 2) = (q11EdgeS002G002082P01LogY * q11EdgeS002G002082P01LogY) := pow_two q11EdgeS002G002082P01LogY
  have hBridge8 : (q11EdgeS002G002082P01LogY ^ 2) = N3.frac (849647429272848111481) (4964750318361561216915321) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G002082P01LogH2 = N3.frac (448762707333188689239585157494538148641802410082524583186664011291744607712) (2243539249944847750263183388803947924327763354857965469140069843350599721285) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G002082P01LogH3 = N3.frac (12912966562162761337082250298842181044418819994411) (90378734320127819343962581251145293949534443287817) := rfl
  have hInt19 : (4964750318361561216915321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (90378734320127819343962581251145293949534443287817 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (448707849988969550052636677760789584865552670971593093828013968670119944257 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (849647429272848111481 : Int) * (12912966562162761337082250298842181044418819994411 : Int) * (448707849988969550052636677760789584865552670971593093828013968670119944257 : Int) = (10971468843827837389695946749712755249947822186297871730008524324932691 : Int) * 4964750318361561216915321 * 90378734320127819343962581251145293949534443287817 := rfl
  have hBridge23 : ((q11EdgeS002G002082P01LogY ^ 2) * q11EdgeS002G002082P01LogH3) = N3.frac (10971468843827837389695946749712755249947822186297871730008524324932691) (448707849988969550052636677760789584865552670971593093828013968670119944257) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (448707849988969550052636677760789584865552670971593093828013968670119944257 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2243539249944847750263183388803947924327763354857965469140069843350599721285 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 448707849988969550052636677760789584865552670971593093828013968670119944257 + (10971468843827837389695946749712755249947822186297871730008524324932691 : Int) * 5) * (2243539249944847750263183388803947924327763354857965469140069843350599721285 : Int) = (448762707333188689239585157494538148641802410082524583186664011291744607712 : Int) * 5 * 448707849988969550052636677760789584865552670971593093828013968670119944257 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS002G002082P01LogY ^ 2) * q11EdgeS002G002082P01LogH3)) = N3.frac (448762707333188689239585157494538148641802410082524583186664011291744607712) (2243539249944847750263183388803947924327763354857965469140069843350599721285) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (2243539249944847750263183388803947924327763354857965469140069843350599721285 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (2243539249944847750263183388803947924327763354857965469140069843350599721285 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (448762707333188689239585157494538148641802410082524583186664011291744607712 : Int) * 2243539249944847750263183388803947924327763354857965469140069843350599721285 = (448762707333188689239585157494538148641802410082524583186664011291744607712 : Int) * 2243539249944847750263183388803947924327763354857965469140069843350599721285 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS002G002082P01LogY ^ 2) * q11EdgeS002G002082P01LogH3)) = q11EdgeS002G002082P01LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G002082P01LogY ^ 2) 2 3 q11EdgeS002G002082P01LogH3 q11EdgeS002G002082P01LogH2 q11EdgeS002G002082P01LogH3_exact hBridge32
theorem q11EdgeS002G002082P01LogH1_exact : hsum (q11EdgeS002G002082P01LogY ^ 2) 1 5 = q11EdgeS002G002082P01LogH1 := by
  have hBridge1 : q11EdgeS002G002082P01LogY = N3.frac (29148712309) (2228171967861) := rfl
  have hInt2 : (2228171967861 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2228171967861 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4964750318361561216915321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (29148712309 : Int) * (29148712309 : Int) * (4964750318361561216915321 : Int) = (849647429272848111481 : Int) * 2228171967861 * 2228171967861 := rfl
  have hBridge6 : (q11EdgeS002G002082P01LogY * q11EdgeS002G002082P01LogY) = N3.frac (849647429272848111481) (4964750318361561216915321) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G002082P01LogY ^ 2) = (q11EdgeS002G002082P01LogY * q11EdgeS002G002082P01LogY) := pow_two q11EdgeS002G002082P01LogY
  have hBridge8 : (q11EdgeS002G002082P01LogY ^ 2) = N3.frac (849647429272848111481) (4964750318361561216915321) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G002082P01LogH1 = N3.frac (3713252025220752877936073250929620308571475033948372322186816525302611459003900980705514641070443967) (11138612205420341131988069988575506990667306532003871426932479125357342089805945337272579970046307485) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G002082P01LogH2 = N3.frac (448762707333188689239585157494538148641802410082524583186664011291744607712) (2243539249944847750263183388803947924327763354857965469140069843350599721285) := rfl
  have hInt19 : (4964750318361561216915321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (2243539249944847750263183388803947924327763354857965469140069843350599721285 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (11138612205420341131988069988575506990667306532003871426932479125357342089805945337272579970046307485 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (849647429272848111481 : Int) * (448762707333188689239585157494538148641802410082524583186664011291744607712 : Int) * (11138612205420341131988069988575506990667306532003871426932479125357342089805945337272579970046307485 : Int) = (381290080639167273383254737784645015706189947081846542656816850164095735252534947987984388341472 : Int) * 4964750318361561216915321 * 2243539249944847750263183388803947924327763354857965469140069843350599721285 := rfl
  have hBridge23 : ((q11EdgeS002G002082P01LogY ^ 2) * q11EdgeS002G002082P01LogH2) = N3.frac (381290080639167273383254737784645015706189947081846542656816850164095735252534947987984388341472) (11138612205420341131988069988575506990667306532003871426932479125357342089805945337272579970046307485) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (11138612205420341131988069988575506990667306532003871426932479125357342089805945337272579970046307485 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11138612205420341131988069988575506990667306532003871426932479125357342089805945337272579970046307485 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 11138612205420341131988069988575506990667306532003871426932479125357342089805945337272579970046307485 + (381290080639167273383254737784645015706189947081846542656816850164095735252534947987984388341472 : Int) * 3) * (11138612205420341131988069988575506990667306532003871426932479125357342089805945337272579970046307485 : Int) = (3713252025220752877936073250929620308571475033948372322186816525302611459003900980705514641070443967 : Int) * 3 * 11138612205420341131988069988575506990667306532003871426932479125357342089805945337272579970046307485 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS002G002082P01LogY ^ 2) * q11EdgeS002G002082P01LogH2)) = N3.frac (3713252025220752877936073250929620308571475033948372322186816525302611459003900980705514641070443967) (11138612205420341131988069988575506990667306532003871426932479125357342089805945337272579970046307485) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11138612205420341131988069988575506990667306532003871426932479125357342089805945337272579970046307485 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11138612205420341131988069988575506990667306532003871426932479125357342089805945337272579970046307485 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (3713252025220752877936073250929620308571475033948372322186816525302611459003900980705514641070443967 : Int) * 11138612205420341131988069988575506990667306532003871426932479125357342089805945337272579970046307485 = (3713252025220752877936073250929620308571475033948372322186816525302611459003900980705514641070443967 : Int) * 11138612205420341131988069988575506990667306532003871426932479125357342089805945337272579970046307485 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS002G002082P01LogY ^ 2) * q11EdgeS002G002082P01LogH2)) = q11EdgeS002G002082P01LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G002082P01LogY ^ 2) 1 4 q11EdgeS002G002082P01LogH2 q11EdgeS002G002082P01LogH1 q11EdgeS002G002082P01LogH2_exact hBridge32
theorem q11EdgeS002G002082P01LogH0_exact : hsum (q11EdgeS002G002082P01LogY ^ 2) 0 6 = q11EdgeS002G002082P01LogH0 := by
  have hBridge1 : q11EdgeS002G002082P01LogY = N3.frac (29148712309) (2228171967861) := rfl
  have hInt2 : (2228171967861 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2228171967861 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4964750318361561216915321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (29148712309 : Int) * (29148712309 : Int) * (4964750318361561216915321 : Int) = (849647429272848111481 : Int) * 2228171967861 * 2228171967861 := rfl
  have hBridge6 : (q11EdgeS002G002082P01LogY * q11EdgeS002G002082P01LogY) = N3.frac (849647429272848111481) (4964750318361561216915321) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G002082P01LogY ^ 2) = (q11EdgeS002G002082P01LogY * q11EdgeS002G002082P01LogY) := pow_two q11EdgeS002G002082P01LogY
  have hBridge8 : (q11EdgeS002G002082P01LogY ^ 2) = N3.frac (849647429272848111481) (4964750318361561216915321) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G002082P01LogH0 = N3.frac (55303583448004081152088593657749361723816336729898961513156991996225284505467065300891938921681812174377660288388940153362812) (55300428492966610142445876441280479846761651762344791479454791854155903904828932437534085178124907390364391911349257973477685) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G002082P01LogH1 = N3.frac (3713252025220752877936073250929620308571475033948372322186816525302611459003900980705514641070443967) (11138612205420341131988069988575506990667306532003871426932479125357342089805945337272579970046307485) := rfl
  have hInt19 : (4964750318361561216915321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11138612205420341131988069988575506990667306532003871426932479125357342089805945337272579970046307485 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (55300428492966610142445876441280479846761651762344791479454791854155903904828932437534085178124907390364391911349257973477685 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (849647429272848111481 : Int) * (3713252025220752877936073250929620308571475033948372322186816525302611459003900980705514641070443967 : Int) * (55300428492966610142445876441280479846761651762344791479454791854155903904828932437534085178124907390364391911349257973477685 : Int) = (3154955037471009642717216468881877054684967554170033702200142069380600638132863357853743556904784013268377039682179885127 : Int) * 4964750318361561216915321 * 11138612205420341131988069988575506990667306532003871426932479125357342089805945337272579970046307485 := rfl
  have hBridge23 : ((q11EdgeS002G002082P01LogY ^ 2) * q11EdgeS002G002082P01LogH1) = N3.frac (3154955037471009642717216468881877054684967554170033702200142069380600638132863357853743556904784013268377039682179885127) (55300428492966610142445876441280479846761651762344791479454791854155903904828932437534085178124907390364391911349257973477685) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (55300428492966610142445876441280479846761651762344791479454791854155903904828932437534085178124907390364391911349257973477685 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (55300428492966610142445876441280479846761651762344791479454791854155903904828932437534085178124907390364391911349257973477685 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 55300428492966610142445876441280479846761651762344791479454791854155903904828932437534085178124907390364391911349257973477685 + (3154955037471009642717216468881877054684967554170033702200142069380600638132863357853743556904784013268377039682179885127 : Int) * 1) * (55300428492966610142445876441280479846761651762344791479454791854155903904828932437534085178124907390364391911349257973477685 : Int) = (55303583448004081152088593657749361723816336729898961513156991996225284505467065300891938921681812174377660288388940153362812 : Int) * 1 * 55300428492966610142445876441280479846761651762344791479454791854155903904828932437534085178124907390364391911349257973477685 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS002G002082P01LogY ^ 2) * q11EdgeS002G002082P01LogH1)) = N3.frac (55303583448004081152088593657749361723816336729898961513156991996225284505467065300891938921681812174377660288388940153362812) (55300428492966610142445876441280479846761651762344791479454791854155903904828932437534085178124907390364391911349257973477685) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (55300428492966610142445876441280479846761651762344791479454791854155903904828932437534085178124907390364391911349257973477685 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (55300428492966610142445876441280479846761651762344791479454791854155903904828932437534085178124907390364391911349257973477685 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (55303583448004081152088593657749361723816336729898961513156991996225284505467065300891938921681812174377660288388940153362812 : Int) * 55300428492966610142445876441280479846761651762344791479454791854155903904828932437534085178124907390364391911349257973477685 = (55303583448004081152088593657749361723816336729898961513156991996225284505467065300891938921681812174377660288388940153362812 : Int) * 55300428492966610142445876441280479846761651762344791479454791854155903904828932437534085178124907390364391911349257973477685 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS002G002082P01LogY ^ 2) * q11EdgeS002G002082P01LogH1)) = q11EdgeS002G002082P01LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G002082P01LogY ^ 2) 0 5 q11EdgeS002G002082P01LogH1 q11EdgeS002G002082P01LogH0 q11EdgeS002G002082P01LogH1_exact hBridge32
theorem q11EdgeS002G002082P01LogP0_exact : (q11EdgeS002G002082P01LogY ^ 2) ^ (0 : Nat) = q11EdgeS002G002082P01LogP0 := by
  have hBridge1 : q11EdgeS002G002082P01LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS002G002082P01LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS002G002082P01LogP1_exact : (q11EdgeS002G002082P01LogY ^ 2) ^ (1 : Nat) = q11EdgeS002G002082P01LogP1 := by
  have hBridge1 : q11EdgeS002G002082P01LogP1 = N3.frac (849647429272848111481) (4964750318361561216915321) := rfl
  have hBridge2 : q11EdgeS002G002082P01LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS002G002082P01LogY = N3.frac (29148712309) (2228171967861) := rfl
  have hInt4 : (2228171967861 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2228171967861 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4964750318361561216915321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (29148712309 : Int) * (29148712309 : Int) * (4964750318361561216915321 : Int) = (849647429272848111481 : Int) * 2228171967861 * 2228171967861 := rfl
  have hBridge8 : (q11EdgeS002G002082P01LogY * q11EdgeS002G002082P01LogY) = N3.frac (849647429272848111481) (4964750318361561216915321) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G002082P01LogY ^ 2) = (q11EdgeS002G002082P01LogY * q11EdgeS002G002082P01LogY) := pow_two q11EdgeS002G002082P01LogY
  have hBridge10 : (q11EdgeS002G002082P01LogY ^ 2) = N3.frac (849647429272848111481) (4964750318361561216915321) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4964750318361561216915321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4964750318361561216915321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (849647429272848111481 : Int) * (4964750318361561216915321 : Int) = (849647429272848111481 : Int) * 1 * 4964750318361561216915321 := rfl
  have hBridge15 : (q11EdgeS002G002082P01LogP0 * (q11EdgeS002G002082P01LogY ^ 2)) = N3.frac (849647429272848111481) (4964750318361561216915321) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (4964750318361561216915321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (4964750318361561216915321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (849647429272848111481 : Int) * 4964750318361561216915321 = (849647429272848111481 : Int) * 4964750318361561216915321 := rfl
  have hBridge19 : (q11EdgeS002G002082P01LogP0 * (q11EdgeS002G002082P01LogY ^ 2)) = q11EdgeS002G002082P01LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G002082P01LogY ^ 2) 0 q11EdgeS002G002082P01LogP0 q11EdgeS002G002082P01LogP1 q11EdgeS002G002082P01LogP0_exact hBridge19
theorem q11EdgeS002G002082P01LogP2_exact : (q11EdgeS002G002082P01LogY ^ 2) ^ (2 : Nat) = q11EdgeS002G002082P01LogP2 := by
  have hBridge1 : q11EdgeS002G002082P01LogP2 = N3.frac (721900754069959433929120156636748204013361) (24648745723671223457444340341221443804418484533041) := rfl
  have hBridge2 : q11EdgeS002G002082P01LogP1 = N3.frac (849647429272848111481) (4964750318361561216915321) := rfl
  have hBridge3 : q11EdgeS002G002082P01LogY = N3.frac (29148712309) (2228171967861) := rfl
  have hInt4 : (2228171967861 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2228171967861 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4964750318361561216915321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (29148712309 : Int) * (29148712309 : Int) * (4964750318361561216915321 : Int) = (849647429272848111481 : Int) * 2228171967861 * 2228171967861 := rfl
  have hBridge8 : (q11EdgeS002G002082P01LogY * q11EdgeS002G002082P01LogY) = N3.frac (849647429272848111481) (4964750318361561216915321) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G002082P01LogY ^ 2) = (q11EdgeS002G002082P01LogY * q11EdgeS002G002082P01LogY) := pow_two q11EdgeS002G002082P01LogY
  have hBridge10 : (q11EdgeS002G002082P01LogY ^ 2) = N3.frac (849647429272848111481) (4964750318361561216915321) := hBridge9.trans hBridge8
  have hInt11 : (4964750318361561216915321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4964750318361561216915321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (24648745723671223457444340341221443804418484533041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (849647429272848111481 : Int) * (849647429272848111481 : Int) * (24648745723671223457444340341221443804418484533041 : Int) = (721900754069959433929120156636748204013361 : Int) * 4964750318361561216915321 * 4964750318361561216915321 := rfl
  have hBridge15 : (q11EdgeS002G002082P01LogP1 * (q11EdgeS002G002082P01LogY ^ 2)) = N3.frac (721900754069959433929120156636748204013361) (24648745723671223457444340341221443804418484533041) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (24648745723671223457444340341221443804418484533041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (24648745723671223457444340341221443804418484533041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (721900754069959433929120156636748204013361 : Int) * 24648745723671223457444340341221443804418484533041 = (721900754069959433929120156636748204013361 : Int) * 24648745723671223457444340341221443804418484533041 := rfl
  have hBridge19 : (q11EdgeS002G002082P01LogP1 * (q11EdgeS002G002082P01LogY ^ 2)) = q11EdgeS002G002082P01LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G002082P01LogY ^ 2) 1 q11EdgeS002G002082P01LogP1 q11EdgeS002G002082P01LogP2 q11EdgeS002G002082P01LogP1_exact hBridge19
theorem q11EdgeS002G002082P01LogP3_exact : (q11EdgeS002G002082P01LogY ^ 2) ^ (3 : Nat) = q11EdgeS002G002082P01LogP3 := by
  have hBridge1 : q11EdgeS002G002082P01LogP3 = N3.frac (613361119885671576596870565420330628810587311288833053741497641) (122374868178809877287082730298397159508787092083161752862185627819123621161) := rfl
  have hBridge2 : q11EdgeS002G002082P01LogP2 = N3.frac (721900754069959433929120156636748204013361) (24648745723671223457444340341221443804418484533041) := rfl
  have hBridge3 : q11EdgeS002G002082P01LogY = N3.frac (29148712309) (2228171967861) := rfl
  have hInt4 : (2228171967861 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2228171967861 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4964750318361561216915321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (29148712309 : Int) * (29148712309 : Int) * (4964750318361561216915321 : Int) = (849647429272848111481 : Int) * 2228171967861 * 2228171967861 := rfl
  have hBridge8 : (q11EdgeS002G002082P01LogY * q11EdgeS002G002082P01LogY) = N3.frac (849647429272848111481) (4964750318361561216915321) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G002082P01LogY ^ 2) = (q11EdgeS002G002082P01LogY * q11EdgeS002G002082P01LogY) := pow_two q11EdgeS002G002082P01LogY
  have hBridge10 : (q11EdgeS002G002082P01LogY ^ 2) = N3.frac (849647429272848111481) (4964750318361561216915321) := hBridge9.trans hBridge8
  have hInt11 : (24648745723671223457444340341221443804418484533041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4964750318361561216915321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (122374868178809877287082730298397159508787092083161752862185627819123621161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (721900754069959433929120156636748204013361 : Int) * (849647429272848111481 : Int) * (122374868178809877287082730298397159508787092083161752862185627819123621161 : Int) = (613361119885671576596870565420330628810587311288833053741497641 : Int) * 24648745723671223457444340341221443804418484533041 * 4964750318361561216915321 := rfl
  have hBridge15 : (q11EdgeS002G002082P01LogP2 * (q11EdgeS002G002082P01LogY ^ 2)) = N3.frac (613361119885671576596870565420330628810587311288833053741497641) (122374868178809877287082730298397159508787092083161752862185627819123621161) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (122374868178809877287082730298397159508787092083161752862185627819123621161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (122374868178809877287082730298397159508787092083161752862185627819123621161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (613361119885671576596870565420330628810587311288833053741497641 : Int) * 122374868178809877287082730298397159508787092083161752862185627819123621161 = (613361119885671576596870565420330628810587311288833053741497641 : Int) * 122374868178809877287082730298397159508787092083161752862185627819123621161 := rfl
  have hBridge19 : (q11EdgeS002G002082P01LogP2 * (q11EdgeS002G002082P01LogY ^ 2)) = q11EdgeS002G002082P01LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G002082P01LogY ^ 2) 2 q11EdgeS002G002082P01LogP2 q11EdgeS002G002082P01LogP3 q11EdgeS002G002082P01LogP2_exact hBridge19
theorem q11EdgeS002G002082P01LogP4_exact : (q11EdgeS002G002082P01LogY ^ 2) ^ (4 : Nat) = q11EdgeS002G002082P01LogP4 := by
  have hBridge1 : q11EdgeS002G002082P01LogP4 = N3.frac (521140698726776052210584369661016193728402712050169637665301872122872801507466516321) (607560665750200425381167453922300381309125810836574805105407952292218659443960654760322543820707681) := rfl
  have hBridge2 : q11EdgeS002G002082P01LogP3 = N3.frac (613361119885671576596870565420330628810587311288833053741497641) (122374868178809877287082730298397159508787092083161752862185627819123621161) := rfl
  have hBridge3 : q11EdgeS002G002082P01LogY = N3.frac (29148712309) (2228171967861) := rfl
  have hInt4 : (2228171967861 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2228171967861 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4964750318361561216915321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (29148712309 : Int) * (29148712309 : Int) * (4964750318361561216915321 : Int) = (849647429272848111481 : Int) * 2228171967861 * 2228171967861 := rfl
  have hBridge8 : (q11EdgeS002G002082P01LogY * q11EdgeS002G002082P01LogY) = N3.frac (849647429272848111481) (4964750318361561216915321) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G002082P01LogY ^ 2) = (q11EdgeS002G002082P01LogY * q11EdgeS002G002082P01LogY) := pow_two q11EdgeS002G002082P01LogY
  have hBridge10 : (q11EdgeS002G002082P01LogY ^ 2) = N3.frac (849647429272848111481) (4964750318361561216915321) := hBridge9.trans hBridge8
  have hInt11 : (122374868178809877287082730298397159508787092083161752862185627819123621161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4964750318361561216915321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (607560665750200425381167453922300381309125810836574805105407952292218659443960654760322543820707681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (613361119885671576596870565420330628810587311288833053741497641 : Int) * (849647429272848111481 : Int) * (607560665750200425381167453922300381309125810836574805105407952292218659443960654760322543820707681 : Int) = (521140698726776052210584369661016193728402712050169637665301872122872801507466516321 : Int) * 122374868178809877287082730298397159508787092083161752862185627819123621161 * 4964750318361561216915321 := rfl
  have hBridge15 : (q11EdgeS002G002082P01LogP3 * (q11EdgeS002G002082P01LogY ^ 2)) = N3.frac (521140698726776052210584369661016193728402712050169637665301872122872801507466516321) (607560665750200425381167453922300381309125810836574805105407952292218659443960654760322543820707681) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (607560665750200425381167453922300381309125810836574805105407952292218659443960654760322543820707681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (607560665750200425381167453922300381309125810836574805105407952292218659443960654760322543820707681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (521140698726776052210584369661016193728402712050169637665301872122872801507466516321 : Int) * 607560665750200425381167453922300381309125810836574805105407952292218659443960654760322543820707681 = (521140698726776052210584369661016193728402712050169637665301872122872801507466516321 : Int) * 607560665750200425381167453922300381309125810836574805105407952292218659443960654760322543820707681 := rfl
  have hBridge19 : (q11EdgeS002G002082P01LogP3 * (q11EdgeS002G002082P01LogY ^ 2)) = q11EdgeS002G002082P01LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G002082P01LogY ^ 2) 3 q11EdgeS002G002082P01LogP3 q11EdgeS002G002082P01LogP4 q11EdgeS002G002082P01LogP3_exact hBridge19
theorem q11EdgeS002G002082P01LogP5_exact : (q11EdgeS002G002082P01LogY ^ 2) ^ (5 : Nat) = q11EdgeS002G002082P01LogP5 := by
  have hBridge1 : q11EdgeS002G002082P01LogP5 = N3.frac (442785854962661101682982403323342611110128349176207467869712725520749309665345854171416197608026913981401) (3016387008707269644133411442251662537096090096127897717061170464772140212990669042047313736988631312201694104255414071280601) := rfl
  have hBridge2 : q11EdgeS002G002082P01LogP4 = N3.frac (521140698726776052210584369661016193728402712050169637665301872122872801507466516321) (607560665750200425381167453922300381309125810836574805105407952292218659443960654760322543820707681) := rfl
  have hBridge3 : q11EdgeS002G002082P01LogY = N3.frac (29148712309) (2228171967861) := rfl
  have hInt4 : (2228171967861 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2228171967861 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4964750318361561216915321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (29148712309 : Int) * (29148712309 : Int) * (4964750318361561216915321 : Int) = (849647429272848111481 : Int) * 2228171967861 * 2228171967861 := rfl
  have hBridge8 : (q11EdgeS002G002082P01LogY * q11EdgeS002G002082P01LogY) = N3.frac (849647429272848111481) (4964750318361561216915321) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G002082P01LogY ^ 2) = (q11EdgeS002G002082P01LogY * q11EdgeS002G002082P01LogY) := pow_two q11EdgeS002G002082P01LogY
  have hBridge10 : (q11EdgeS002G002082P01LogY ^ 2) = N3.frac (849647429272848111481) (4964750318361561216915321) := hBridge9.trans hBridge8
  have hInt11 : (607560665750200425381167453922300381309125810836574805105407952292218659443960654760322543820707681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4964750318361561216915321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (3016387008707269644133411442251662537096090096127897717061170464772140212990669042047313736988631312201694104255414071280601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (521140698726776052210584369661016193728402712050169637665301872122872801507466516321 : Int) * (849647429272848111481 : Int) * (3016387008707269644133411442251662537096090096127897717061170464772140212990669042047313736988631312201694104255414071280601 : Int) = (442785854962661101682982403323342611110128349176207467869712725520749309665345854171416197608026913981401 : Int) * 607560665750200425381167453922300381309125810836574805105407952292218659443960654760322543820707681 * 4964750318361561216915321 := rfl
  have hBridge15 : (q11EdgeS002G002082P01LogP4 * (q11EdgeS002G002082P01LogY ^ 2)) = N3.frac (442785854962661101682982403323342611110128349176207467869712725520749309665345854171416197608026913981401) (3016387008707269644133411442251662537096090096127897717061170464772140212990669042047313736988631312201694104255414071280601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (3016387008707269644133411442251662537096090096127897717061170464772140212990669042047313736988631312201694104255414071280601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (3016387008707269644133411442251662537096090096127897717061170464772140212990669042047313736988631312201694104255414071280601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (442785854962661101682982403323342611110128349176207467869712725520749309665345854171416197608026913981401 : Int) * 3016387008707269644133411442251662537096090096127897717061170464772140212990669042047313736988631312201694104255414071280601 = (442785854962661101682982403323342611110128349176207467869712725520749309665345854171416197608026913981401 : Int) * 3016387008707269644133411442251662537096090096127897717061170464772140212990669042047313736988631312201694104255414071280601 := rfl
  have hBridge19 : (q11EdgeS002G002082P01LogP4 * (q11EdgeS002G002082P01LogY ^ 2)) = q11EdgeS002G002082P01LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G002082P01LogY ^ 2) 4 q11EdgeS002G002082P01LogP4 q11EdgeS002G002082P01LogP5 q11EdgeS002G002082P01LogP4_exact hBridge19
theorem q11EdgeS002G002082P01LogP6_exact : (q11EdgeS002G002082P01LogY ^ 2) ^ (6 : Nat) = q11EdgeS002G002082P01LogP6 := by
  have hBridge1 : q11EdgeS002G002082P01LogP6 = N3.frac (376211863387405180360315625400339764718396077383312872030349873913387440427015716814776774007999752795705566434474697608564881) (14975608361781094292178866666113490482303163280974972208569809963411835125890459646854261694151089732153021056710283322522423617378012637909446987921) := rfl
  have hBridge2 : q11EdgeS002G002082P01LogP5 = N3.frac (442785854962661101682982403323342611110128349176207467869712725520749309665345854171416197608026913981401) (3016387008707269644133411442251662537096090096127897717061170464772140212990669042047313736988631312201694104255414071280601) := rfl
  have hBridge3 : q11EdgeS002G002082P01LogY = N3.frac (29148712309) (2228171967861) := rfl
  have hInt4 : (2228171967861 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2228171967861 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4964750318361561216915321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (29148712309 : Int) * (29148712309 : Int) * (4964750318361561216915321 : Int) = (849647429272848111481 : Int) * 2228171967861 * 2228171967861 := rfl
  have hBridge8 : (q11EdgeS002G002082P01LogY * q11EdgeS002G002082P01LogY) = N3.frac (849647429272848111481) (4964750318361561216915321) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G002082P01LogY ^ 2) = (q11EdgeS002G002082P01LogY * q11EdgeS002G002082P01LogY) := pow_two q11EdgeS002G002082P01LogY
  have hBridge10 : (q11EdgeS002G002082P01LogY ^ 2) = N3.frac (849647429272848111481) (4964750318361561216915321) := hBridge9.trans hBridge8
  have hInt11 : (3016387008707269644133411442251662537096090096127897717061170464772140212990669042047313736988631312201694104255414071280601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4964750318361561216915321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (14975608361781094292178866666113490482303163280974972208569809963411835125890459646854261694151089732153021056710283322522423617378012637909446987921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (442785854962661101682982403323342611110128349176207467869712725520749309665345854171416197608026913981401 : Int) * (849647429272848111481 : Int) * (14975608361781094292178866666113490482303163280974972208569809963411835125890459646854261694151089732153021056710283322522423617378012637909446987921 : Int) = (376211863387405180360315625400339764718396077383312872030349873913387440427015716814776774007999752795705566434474697608564881 : Int) * 3016387008707269644133411442251662537096090096127897717061170464772140212990669042047313736988631312201694104255414071280601 * 4964750318361561216915321 := rfl
  have hBridge15 : (q11EdgeS002G002082P01LogP5 * (q11EdgeS002G002082P01LogY ^ 2)) = N3.frac (376211863387405180360315625400339764718396077383312872030349873913387440427015716814776774007999752795705566434474697608564881) (14975608361781094292178866666113490482303163280974972208569809963411835125890459646854261694151089732153021056710283322522423617378012637909446987921) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (14975608361781094292178866666113490482303163280974972208569809963411835125890459646854261694151089732153021056710283322522423617378012637909446987921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (14975608361781094292178866666113490482303163280974972208569809963411835125890459646854261694151089732153021056710283322522423617378012637909446987921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (376211863387405180360315625400339764718396077383312872030349873913387440427015716814776774007999752795705566434474697608564881 : Int) * 14975608361781094292178866666113490482303163280974972208569809963411835125890459646854261694151089732153021056710283322522423617378012637909446987921 = (376211863387405180360315625400339764718396077383312872030349873913387440427015716814776774007999752795705566434474697608564881 : Int) * 14975608361781094292178866666113490482303163280974972208569809963411835125890459646854261694151089732153021056710283322522423617378012637909446987921 := rfl
  have hBridge19 : (q11EdgeS002G002082P01LogP5 * (q11EdgeS002G002082P01LogY ^ 2)) = q11EdgeS002G002082P01LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G002082P01LogY ^ 2) 5 q11EdgeS002G002082P01LogP5 q11EdgeS002G002082P01LogP6 q11EdgeS002G002082P01LogP5_exact hBridge19
def q11EdgeS002G002082P01LogPositive : QI := ⟨((1553015802693 : Rat) / 1099511627776), ((776507901347 : Rat) / 549755813888)⟩
theorem q11EdgeS002G002082P01LogPositive_exact : logPos q11EdgeS002G002082P01LogArgument q11EdgeS002G002082P01LogK = q11EdgeS002G002082P01LogPositive := by
  refine q11LogPos082_exact q11EdgeS002G002082P01LogArgument q11EdgeS002G002082P01LogK q11EdgeS002G002082P01LogDown q11EdgeS002G002082P01LogUp q11EdgeS002G002082P01LogY q11EdgeS002G002082P01LogH0 q11EdgeS002G002082P01LogP6 q11EdgeS002G002082P01LogPositive
    q11EdgeS002G002082P01LogDown_exact q11EdgeS002G002082P01LogUp_exact q11EdgeS002G002082P01LogY_exact q11EdgeS002G002082P01LogH0_exact q11EdgeS002G002082P01LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G002082P01LogDown = N3.frac (1128660340085) (1099511627776) := rfl
  have hBridge5 : q11EdgeS002G002082P01LogUp = N3.frac (564330170043) (549755813888) := rfl
  have hBridge6 : q11EdgeS002G002082P01LogY = N3.frac (29148712309) (2228171967861) := rfl
  have hBridge7 : q11EdgeS002G002082P01LogH0 = N3.frac (55303583448004081152088593657749361723816336729898961513156991996225284505467065300891938921681812174377660288388940153362812) (55300428492966610142445876441280479846761651762344791479454791854155903904828932437534085178124907390364391911349257973477685) := rfl
  have hBridge8 : q11EdgeS002G002082P01LogP6 = N3.frac (376211863387405180360315625400339764718396077383312872030349873913387440427015716814776774007999752795705566434474697608564881) (14975608361781094292178866666113490482303163280974972208569809963411835125890459646854261694151089732153021056710283322522423617378012637909446987921) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt11 : (0 : Int) * 1099511627776 < (1128660340085 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1128660340084 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS002G002082P01LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt14 : 0 < (2228171967861 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2228171967860 rfl
  have hInt15 : (0 : Int) * 2228171967861 ≤ (29148712309 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 29148712309 rfl
  have hBridge16 : (0 : Rat) ≤ q11EdgeS002G002082P01LogY := by simpa only [hBridge1, hBridge6] using N3.le hInt13 hInt14 hInt15
  have hInt17 : (2228171967861 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (55300428492966610142445876441280479846761651762344791479454791854155903904828932437534085178124907390364391911349257973477685 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (123218864578729926318860030033852786394805261335534592730360489117060713314713896449908138029604967610046609234973707198425918332220681785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (29148712309 : Int) * (55303583448004081152088593657749361723816336729898961513156991996225284505467065300891938921681812174377660288388940153362812 : Int) * (123218864578729926318860030033852786394805261335534592730360489117060713314713896449908138029604967610046609234973707198425918332220681785 : Int) = (1612028243582645221760119691010138153315898712894094667784876478049786432001534824130215648725302825508708160862783189627790945887252908 : Int) * 2228171967861 * 55300428492966610142445876441280479846761651762344791479454791854155903904828932437534085178124907390364391911349257973477685 := rfl
  have hBridge21 : (q11EdgeS002G002082P01LogY * q11EdgeS002G002082P01LogH0) = N3.frac (1612028243582645221760119691010138153315898712894094667784876478049786432001534824130215648725302825508708160862783189627790945887252908) (123218864578729926318860030033852786394805261335534592730360489117060713314713896449908138029604967610046609234973707198425918332220681785) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (123218864578729926318860030033852786394805261335534592730360489117060713314713896449908138029604967610046609234973707198425918332220681785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (123218864578729926318860030033852786394805261335534592730360489117060713314713896449908138029604967610046609234973707198425918332220681785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2 : Int) * (1612028243582645221760119691010138153315898712894094667784876478049786432001534824130215648725302825508708160862783189627790945887252908 : Int) * (123218864578729926318860030033852786394805261335534592730360489117060713314713896449908138029604967610046609234973707198425918332220681785 : Int) = (3224056487165290443520239382020276306631797425788189335569752956099572864003069648260431297450605651017416321725566379255581891774505816 : Int) * 1 * 123218864578729926318860030033852786394805261335534592730360489117060713314713896449908138029604967610046609234973707198425918332220681785 := rfl
  have hBridge26 : ((2 : Rat) * (q11EdgeS002G002082P01LogY * q11EdgeS002G002082P01LogH0)) = N3.frac (3224056487165290443520239382020276306631797425788189335569752956099572864003069648260431297450605651017416321725566379255581891774505816) (123218864578729926318860030033852786394805261335534592730360489117060713314713896449908138029604967610046609234973707198425918332220681785) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge21).trans (N3.mul hInt22 hInt23 hInt24 hInt25)
  have hInt27 : (2228171967861 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (14975608361781094292178866666113490482303163280974972208569809963411835125890459646854261694151089732153021056710283322522423617378012637909446987921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (33368230753385427291910180240830832532712933323355201088658778794570153082032628141257071397330905322348988332306321669699637973832228536524020144198193667206981 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (29148712309 : Int) * (376211863387405180360315625400339764718396077383312872030349873913387440427015716814776774007999752795705566434474697608564881 : Int) * (33368230753385427291910180240830832532712933323355201088658778794570153082032628141257071397330905322348988332306321669699637973832228536524020144198193667206981 : Int) = (10966091373112283816339097125231916752629275659560288424149201191315754484660957240855342025614293658785140006668389860131828010629820229 : Int) * 2228171967861 * 14975608361781094292178866666113490482303163280974972208569809963411835125890459646854261694151089732153021056710283322522423617378012637909446987921 := rfl
  have hBridge31 : (q11EdgeS002G002082P01LogY * q11EdgeS002G002082P01LogP6) = N3.frac (10966091373112283816339097125231916752629275659560288424149201191315754484660957240855342025614293658785140006668389860131828010629820229) (33368230753385427291910180240830832532712933323355201088658778794570153082032628141257071397330905322348988332306321669699637973832228536524020144198193667206981) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge8).trans (N3.mul hInt27 hInt28 hInt29 hInt30)
  have hInt32 : (2228171967861 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2228171967861 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (4964750318361561216915321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (29148712309 : Int) * (29148712309 : Int) * (4964750318361561216915321 : Int) = (849647429272848111481 : Int) * 2228171967861 * 2228171967861 := rfl
  have hBridge36 : (q11EdgeS002G002082P01LogY * q11EdgeS002G002082P01LogY) = N3.frac (849647429272848111481) (4964750318361561216915321) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt32 hInt33 hInt34 hInt35)
  have hBridge37 : (q11EdgeS002G002082P01LogY ^ 2) = (q11EdgeS002G002082P01LogY * q11EdgeS002G002082P01LogY) := pow_two q11EdgeS002G002082P01LogY
  have hBridge38 : (q11EdgeS002G002082P01LogY ^ 2) = N3.frac (849647429272848111481) (4964750318361561216915321) := hBridge37.trans hBridge36
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (4964750318361561216915321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (4964750318361561216915321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((1 : Int) * 4964750318361561216915321 - (849647429272848111481 : Int) * 1) * (4964750318361561216915321 : Int) = (4963900670932288368803840 : Int) * 1 * 4964750318361561216915321 := rfl
  have hBridge43 : ((1 : Rat) - (q11EdgeS002G002082P01LogY ^ 2)) = N3.frac (4963900670932288368803840) (4964750318361561216915321) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge38).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (33368230753385427291910180240830832532712933323355201088658778794570153082032628141257071397330905322348988332306321669699637973832228536524020144198193667206981 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (4964750318361561216915321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (33362520248393032541847562873352645348693714551945259140709065549406942984977390930415901845602584481673016595870638735595498436129844069035361129783122712330240 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (4963900670932288368803840 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (10966091373112283816339097125231916752629275659560288424149201191315754484660957240855342025614293658785140006668389860131828010629820229 : Int) * 4964750318361561216915321 * (33362520248393032541847562873352645348693714551945259140709065549406942984977390930415901845602584481673016595870638735595498436129844069035361129783122712330240 : Int) = (10966091373112283816339097125231916752629275659560288424149201191315754484660957240855342025614293658785140006668389860131828010629820229 : Int) * 33368230753385427291910180240830832532712933323355201088658778794570153082032628141257071397330905322348988332306321669699637973832228536524020144198193667206981 * (4963900670932288368803840 : Int) := rfl
  have hBridge49 : ((q11EdgeS002G002082P01LogY * q11EdgeS002G002082P01LogP6) / ((1 : Rat) - (q11EdgeS002G002082P01LogY ^ 2))) = N3.frac (10966091373112283816339097125231916752629275659560288424149201191315754484660957240855342025614293658785140006668389860131828010629820229) (33362520248393032541847562873352645348693714551945259140709065549406942984977390930415901845602584481673016595870638735595498436129844069035361129783122712330240) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge31 hBridge43).trans (N3.div hInt44 hInt47 hInt45 hInt46 hInt48)
  have hInt50 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (33362520248393032541847562873352645348693714551945259140709065549406942984977390930415901845602584481673016595870638735595498436129844069035361129783122712330240 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (16681260124196516270923781436676322674346857275972629570354532774703471492488695465207950922801292240836508297935319367797749218064922034517680564891561356165120 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (2 : Int) * (10966091373112283816339097125231916752629275659560288424149201191315754484660957240855342025614293658785140006668389860131828010629820229 : Int) * (16681260124196516270923781436676322674346857275972629570354532774703471492488695465207950922801292240836508297935319367797749218064922034517680564891561356165120 : Int) = (10966091373112283816339097125231916752629275659560288424149201191315754484660957240855342025614293658785140006668389860131828010629820229 : Int) * 1 * 33362520248393032541847562873352645348693714551945259140709065549406942984977390930415901845602584481673016595870638735595498436129844069035361129783122712330240 := rfl
  have hBridge54 : ((2 : Rat) * ((q11EdgeS002G002082P01LogY * q11EdgeS002G002082P01LogP6) / ((1 : Rat) - (q11EdgeS002G002082P01LogY ^ 2)))) = N3.frac (10966091373112283816339097125231916752629275659560288424149201191315754484660957240855342025614293658785140006668389860131828010629820229) (16681260124196516270923781436676322674346857275972629570354532774703471492488695465207950922801292240836508297935319367797749218064922034517680564891561356165120) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge49).trans (N3.mul hInt50 hInt51 hInt52 hInt53)
  have hInt55 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge56 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt55
  have hBridge57 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge58 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge60 : (q11EdgeS002G002082P01LogK : Rat) = (2 : Rat) := by simp only [q11EdgeS002G002082P01LogK, Int.cast_ofNat]
  have hBridge61 : (q11EdgeS002G002082P01LogK : Rat) = N3.frac (2) (1) := hBridge60.trans hBridge59
  have hInt62 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : (0 : Int) * 1 ≤ (2 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hBridge65 : (0 : Rat) ≤ (q11EdgeS002G002082P01LogK : Rat) := by simpa only [hBridge1, hBridge61] using N3.le hInt62 hInt63 hInt64
  have hInt66 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt67 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : ((564330170043 : Int) * 1099511627776 - (1128660340085 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := rfl
  have hBridge70 : (q11EdgeS002G002082P01LogUp - q11EdgeS002G002082P01LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt66 hInt67 hInt68 hInt69)
  have hInt71 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1128660340085 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (1128660340085 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (1 : Int) * 1099511627776 * (1128660340085 : Int) = (1 : Int) * 1099511627776 * (1128660340085 : Int) := rfl
  have hBridge76 : ((q11EdgeS002G002082P01LogUp - q11EdgeS002G002082P01LogDown) / q11EdgeS002G002082P01LogDown) = N3.frac (1) (1128660340085) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge70 hBridge4).trans (N3.div hInt71 hInt74 hInt72 hInt73 hInt75)
  have hInt77 : (123218864578729926318860030033852786394805261335534592730360489117060713314713896449908138029604967610046609234973707198425918332220681785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt78 : (16681260124196516270923781436676322674346857275972629570354532774703471492488695465207950922801292240836508297935319367797749218064922034517680564891561356165120 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (183493861366161678980161595803439549417815430035698925273899860521738186417375650117287460150814214649201591277288513045775241398714142379694486213807174917816320 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : ((3224056487165290443520239382020276306631797425788189335569752956099572864003069648260431297450605651017416321725566379255581891774505816 : Int) * 16681260124196516270923781436676322674346857275972629570354532774703471492488695465207950922801292240836508297935319367797749218064922034517680564891561356165120 - (10966091373112283816339097125231916752629275659560288424149201191315754484660957240855342025614293658785140006668389860131828010629820229 : Int) * 123218864578729926318860030033852786394805261335534592730360489117060713314713896449908138029604967610046609234973707198425918332220681785) * (183493861366161678980161595803439549417815430035698925273899860521738186417375650117287460150814214649201591277288513045775241398714142379694486213807174917816320 : Int) = (4801168847929014599005523543229674584066128025182504416787459394746562169461822245636757822382061646167896148704850429206209827500048152922011645618633184917513 : Int) * 123218864578729926318860030033852786394805261335534592730360489117060713314713896449908138029604967610046609234973707198425918332220681785 * 16681260124196516270923781436676322674346857275972629570354532774703471492488695465207950922801292240836508297935319367797749218064922034517680564891561356165120 := rfl
  have hBridge81 : (((2 : Rat) * (q11EdgeS002G002082P01LogY * q11EdgeS002G002082P01LogH0)) - ((2 : Rat) * ((q11EdgeS002G002082P01LogY * q11EdgeS002G002082P01LogP6) / ((1 : Rat) - (q11EdgeS002G002082P01LogY ^ 2))))) = N3.frac (4801168847929014599005523543229674584066128025182504416787459394746562169461822245636757822382061646167896148704850429206209827500048152922011645618633184917513) (183493861366161678980161595803439549417815430035698925273899860521738186417375650117287460150814214649201591277288513045775241398714142379694486213807174917816320) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge26 hBridge54).trans (N3.sub hInt77 hInt78 hInt79 hInt80)
  have hInt82 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt83 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (2 : Int) * (693147180559945309417 : Int) * (500000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge86 : ((q11EdgeS002G002082P01LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge57).trans (N3.mul hInt82 hInt83 hInt84 hInt85)
  have hInt87 : (183493861366161678980161595803439549417815430035698925273899860521738186417375650117287460150814214649201591277288513045775241398714142379694486213807174917816320 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (17499338280311744592682036953300433103353064540452854659452425052808588639962735187271829619485303368492278220871783546998523845549978483170937177067487232000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : ((4801168847929014599005523543229674584066128025182504416787459394746562169461822245636757822382061646167896148704850429206209827500048152922011645618633184917513 : Int) * 500000000000000000000 + (693147180559945309417 : Int) * 183493861366161678980161595803439549417815430035698925273899860521738186417375650117287460150814214649201591277288513045775241398714142379694486213807174917816320) * (17499338280311744592682036953300433103353064540452854659452425052808588639962735187271829619485303368492278220871783546998523845549978483170937177067487232000000000000000000000 : Int) = (24717109123225583932392607024624558456092818892276188807404421937705545916055102892002999548747317815012825627507514041604139153534783577481381707037059541974824875432758493113 : Int) * 183493861366161678980161595803439549417815430035698925273899860521738186417375650117287460150814214649201591277288513045775241398714142379694486213807174917816320 * 500000000000000000000 := rfl
  have hBridge91 : ((((2 : Rat) * (q11EdgeS002G002082P01LogY * q11EdgeS002G002082P01LogH0)) - ((2 : Rat) * ((q11EdgeS002G002082P01LogY * q11EdgeS002G002082P01LogP6) / ((1 : Rat) - (q11EdgeS002G002082P01LogY ^ 2))))) + ((q11EdgeS002G002082P01LogK : Rat) * L2.lo)) = N3.frac (24717109123225583932392607024624558456092818892276188807404421937705545916055102892002999548747317815012825627507514041604139153534783577481381707037059541974824875432758493113) (17499338280311744592682036953300433103353064540452854659452425052808588639962735187271829619485303368492278220871783546998523845549978483170937177067487232000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge81 hBridge86).trans (N3.add hInt87 hInt88 hInt89 hInt90)
  have hInt92 : (123218864578729926318860030033852786394805261335534592730360489117060713314713896449908138029604967610046609234973707198425918332220681785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (16681260124196516270923781436676322674346857275972629570354532774703471492488695465207950922801292240836508297935319367797749218064922034517680564891561356165120 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (183493861366161678980161595803439549417815430035698925273899860521738186417375650117287460150814214649201591277288513045775241398714142379694486213807174917816320 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : ((3224056487165290443520239382020276306631797425788189335569752956099572864003069648260431297450605651017416321725566379255581891774505816 : Int) * 16681260124196516270923781436676322674346857275972629570354532774703471492488695465207950922801292240836508297935319367797749218064922034517680564891561356165120 + (10966091373112283816339097125231916752629275659560288424149201191315754484660957240855342025614293658785140006668389860131828010629820229 : Int) * 123218864578729926318860030033852786394805261335534592730360489117060713314713896449908138029604967610046609234973707198425918332220681785) * (183493861366161678980161595803439549417815430035698925273899860521738186417375650117287460150814214649201591277288513045775241398714142379694486213807174917816320 : Int) = (4801168847929014599005764797239883054310087485319259518956017238811072495807153528062966768980724187227194966229413943666703100580194857498934545834867040962551 : Int) * 123218864578729926318860030033852786394805261335534592730360489117060713314713896449908138029604967610046609234973707198425918332220681785 * 16681260124196516270923781436676322674346857275972629570354532774703471492488695465207950922801292240836508297935319367797749218064922034517680564891561356165120 := rfl
  have hBridge96 : (((2 : Rat) * (q11EdgeS002G002082P01LogY * q11EdgeS002G002082P01LogH0)) + ((2 : Rat) * ((q11EdgeS002G002082P01LogY * q11EdgeS002G002082P01LogP6) / ((1 : Rat) - (q11EdgeS002G002082P01LogY ^ 2))))) = N3.frac (4801168847929014599005764797239883054310087485319259518956017238811072495807153528062966768980724187227194966229413943666703100580194857498934545834867040962551) (183493861366161678980161595803439549417815430035698925273899860521738186417375650117287460150814214649201591277288513045775241398714142379694486213807174917816320) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge26 hBridge54).trans (N3.add hInt92 hInt93 hInt94 hInt95)
  have hInt97 : (183493861366161678980161595803439549417815430035698925273899860521738186417375650117287460150814214649201591277288513045775241398714142379694486213807174917816320 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1128660340085 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (183493861366161678980161595803439549417815430035698925273899860521738186417375650117287460150814214649201591277288513045775241398714142379694486213807174917816320 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : ((4801168847929014599005764797239883054310087485319259518956017238811072495807153528062966768980724187227194966229413943666703100580194857498934545834867040962551 : Int) * 1128660340085 + (1 : Int) * 183493861366161678980161595803439549417815430035698925273899860521738186417375650117287460150814214649201591277288513045775241398714142379694486213807174917816320) * (183493861366161678980161595803439549417815430035698925273899860521738186417375650117287460150814214649201591277288513045775241398714142379694486213807174917816320 : Int) = (4801168848091591288244568616992124256587558355983706190333892497728011548980403477554103672409563392615915262887627668144113502424557845607423667008800476874743 : Int) * 183493861366161678980161595803439549417815430035698925273899860521738186417375650117287460150814214649201591277288513045775241398714142379694486213807174917816320 * 1128660340085 := rfl
  have hBridge101 : ((((2 : Rat) * (q11EdgeS002G002082P01LogY * q11EdgeS002G002082P01LogH0)) + ((2 : Rat) * ((q11EdgeS002G002082P01LogY * q11EdgeS002G002082P01LogP6) / ((1 : Rat) - (q11EdgeS002G002082P01LogY ^ 2))))) + ((q11EdgeS002G002082P01LogUp - q11EdgeS002G002082P01LogDown) / q11EdgeS002G002082P01LogDown)) = N3.frac (4801168848091591288244568616992124256587558355983706190333892497728011548980403477554103672409563392615915262887627668144113502424557845607423667008800476874743) (183493861366161678980161595803439549417815430035698925273899860521738186417375650117287460150814214649201591277288513045775241398714142379694486213807174917816320) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge96 hBridge76).trans (N3.add hInt97 hInt98 hInt99 hInt100)
  have hInt102 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (2 : Int) * (693147180559945309418 : Int) * (250000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge106 : ((q11EdgeS002G002082P01LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (250000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge58).trans (N3.mul hInt102 hInt103 hInt104 hInt105)
  have hInt107 : (183493861366161678980161595803439549417815430035698925273899860521738186417375650117287460150814214649201591277288513045775241398714142379694486213807174917816320 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (17499338280311744592682036953300433103353064540452854659452425052808588639962735187271829619485303368492278220871783546998523845549978483170937177067487232000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : ((4801168848091591288244568616992124256587558355983706190333892497728011548980403477554103672409563392615915262887627668144113502424557845607423667008800476874743 : Int) * 250000000000000000000 + (346573590279972654709 : Int) * 183493861366161678980161595803439549417815430035698925273899860521738186417375650117287460150814214649201591277288513045775241398714142379694486213807174917816320) * (17499338280311744592682036953300433103353064540452854659452425052808588639962735187271829619485303368492278220871783546998523845549978483170937177067487232000000000000000000000 : Int) = (24717109123241088453724969466306875525192412390735821764136415037209334599952729859715480305779927091467998551023254023087246420674131294649900012261248878438430658173123936327 : Int) * 183493861366161678980161595803439549417815430035698925273899860521738186417375650117287460150814214649201591277288513045775241398714142379694486213807174917816320 * 250000000000000000000 := rfl
  have hBridge111 : (((((2 : Rat) * (q11EdgeS002G002082P01LogY * q11EdgeS002G002082P01LogH0)) + ((2 : Rat) * ((q11EdgeS002G002082P01LogY * q11EdgeS002G002082P01LogP6) / ((1 : Rat) - (q11EdgeS002G002082P01LogY ^ 2))))) + ((q11EdgeS002G002082P01LogUp - q11EdgeS002G002082P01LogDown) / q11EdgeS002G002082P01LogDown)) + ((q11EdgeS002G002082P01LogK : Rat) * L2.hi)) = N3.frac (24717109123241088453724969466306875525192412390735821764136415037209334599952729859715480305779927091467998551023254023087246420674131294649900012261248878438430658173123936327) (17499338280311744592682036953300433103353064540452854659452425052808588639962735187271829619485303368492278220871783546998523845549978483170937177067487232000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge101 hBridge106).trans (N3.add hInt107 hInt108 hInt109 hInt110)
  have hInt112 : 0 < (17499338280311744592682036953300433103353064540452854659452425052808588639962735187271829619485303368492278220871783546998523845549978483170937177067487232000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt113 : (1553015802693 : Int) * 17499338280311744592682036953300433103353064540452854659452425052808588639962735187271829619485303368492278220871783546998523845549978483170937177067487232000000000000000000000 ≤ (24717109123225583932392607024624558456092818892276188807404421937705545916055102892002999548747317815012825627507514041604139153534783577481381707037059541974824875432758493113 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 95690273810531201080111735472168118132300721975073033995659968286868828627013626055708163103329658560534078880426039343685421835027065367735516363980623608723196563515506688 rfl
  have hInt114 : (24717109123225583932392607024624558456092818892276188807404421937705545916055102892002999548747317815012825627507514041604139153534783577481381707037059541974824875432758493113 : Int) * 1099511627776 < ((1553015802693 : Int)+1) * 17499338280311744592682036953300433103353064540452854659452425052808588639962735187271829619485303368492278220871783546998523845549978483170937177067487232000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 17403648006501213391601925217828264985220763818477781625456765084521719811335721561216121456381973709931744141991357507654838423714951417803201660703506608391276803436484493311 rfl
  have hBridge115 : (rdn ((((2 : Rat) * (q11EdgeS002G002082P01LogY * q11EdgeS002G002082P01LogH0)) - ((2 : Rat) * ((q11EdgeS002G002082P01LogY * q11EdgeS002G002082P01LogP6) / ((1 : Rat) - (q11EdgeS002G002082P01LogY ^ 2))))) + ((q11EdgeS002G002082P01LogK : Rat) * L2.lo))) = N3.frac (1553015802693) 1099511627776 := root129_rdn_cert (1553015802693 : Int) hInt112 hBridge91 hInt113 hInt114
  have hInt116 : 0 < (17499338280311744592682036953300433103353064540452854659452425052808588639962735187271829619485303368492278220871783546998523845549978483170937177067487232000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt117 : ((1553015802694 : Int)-1) * 17499338280311744592682036953300433103353064540452854659452425052808588639962735187271829619485303368492278220871783546998523845549978483170937177067487232000000000000000000000 < (24717109123241088453724969466306875525192412390735821764136415037209334599952729859715480305779927091467998551023254023087246420674131294649900012261248878438430658173123936327 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 17143091761844075762810424256515686269389881605864583246205893679695416241811725942056693230928101888912549876535795978142768944662250544468957461484526186834537645888348618751 rfl
  have hInt118 : (24717109123241088453724969466306875525192412390735821764136415037209334599952729859715480305779927091467998551023254023087246420674131294649900012261248878438430658173123936327 : Int) * 1099511627776 ≤ (1553015802694 : Int) * 17499338280311744592682036953300433103353064540452854659452425052808588639962735187271829619485303368492278220871783546998523845549978483170937177067487232000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 356246518467668829871612696784746833963182934588271413246531373113172398151009245215136388557201479579728344335987568855754900887727938701979715582961045165462354111651381248 rfl
  have hBridge119 : (rup (((((2 : Rat) * (q11EdgeS002G002082P01LogY * q11EdgeS002G002082P01LogH0)) + ((2 : Rat) * ((q11EdgeS002G002082P01LogY * q11EdgeS002G002082P01LogP6) / ((1 : Rat) - (q11EdgeS002G002082P01LogY ^ 2))))) + ((q11EdgeS002G002082P01LogUp - q11EdgeS002G002082P01LogDown) / q11EdgeS002G002082P01LogDown)) + ((q11EdgeS002G002082P01LogK : Rat) * L2.hi))) = N3.frac (1553015802694) 1099511627776 := root129_rup_cert (1553015802694 : Int) hInt116 hBridge111 hInt117 hInt118
  have hBridge120 : q11EdgeS002G002082P01LogPositive.lo = N3.frac (1553015802693) (1099511627776) := rfl
  have hBridge121 : q11EdgeS002G002082P01LogPositive.hi = N3.frac (776507901347) (549755813888) := rfl
  have hInt122 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (1553015802693 : Int) * 1099511627776 = (1553015802693 : Int) * 1099511627776 := rfl
  have hBridge125 : (rdn ((((2 : Rat) * (q11EdgeS002G002082P01LogY * q11EdgeS002G002082P01LogH0)) - ((2 : Rat) * ((q11EdgeS002G002082P01LogY * q11EdgeS002G002082P01LogP6) / ((1 : Rat) - (q11EdgeS002G002082P01LogY ^ 2))))) + ((q11EdgeS002G002082P01LogK : Rat) * L2.lo))) = q11EdgeS002G002082P01LogPositive.lo := by simpa only [hBridge115, hBridge120] using N3.eq hInt122 hInt123 hInt124
  have hInt126 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt127 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (1553015802694 : Int) * 549755813888 = (776507901347 : Int) * 1099511627776 := rfl
  have hBridge129 : (rup (((((2 : Rat) * (q11EdgeS002G002082P01LogY * q11EdgeS002G002082P01LogH0)) + ((2 : Rat) * ((q11EdgeS002G002082P01LogY * q11EdgeS002G002082P01LogP6) / ((1 : Rat) - (q11EdgeS002G002082P01LogY ^ 2))))) + ((q11EdgeS002G002082P01LogUp - q11EdgeS002G002082P01LogDown) / q11EdgeS002G002082P01LogDown)) + ((q11EdgeS002G002082P01LogK : Rat) * L2.hi))) = q11EdgeS002G002082P01LogPositive.hi := by simpa only [hBridge119, hBridge121] using N3.eq hInt126 hInt127 hInt128
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge65, abs_of_nonneg hBridge16]
  exact ⟨hBridge125, hBridge129⟩
def q11EdgeS002G002082P01LogValue : QI := ⟨((1553015802693 : Rat) / 1099511627776), ((776507901347 : Rat) / 549755813888)⟩
theorem q11EdgeS002G002082P01LogValue_exact : logI q11EdgeS002G002082P01LogArgument = q11EdgeS002G002082P01LogValue := by
  refine q11LogI082_exact q11EdgeS002G002082P01LogArgument q11EdgeS002G002082P01LogK q11EdgeS002G002082P01LogPositive q11EdgeS002G002082P01LogValue q11EdgeS002G002082P01LogK_exact q11EdgeS002G002082P01LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G002082P01LogArgument = N3.frac (41390772531872621177196224404967541374609) (10080454248525177093770191071328506250000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (10080454248525177093770191071328506250000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 10080454248525177093770191071328506249999 rfl
  have hInt7 : (0 : Int) * 10080454248525177093770191071328506250000 < (41390772531872621177196224404967541374609 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 41390772531872621177196224404967541374608 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS002G002082P01LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS002G002082P01LogPositive.lo = N3.frac (1553015802693) (1099511627776) := rfl
  have hBridge10 : q11EdgeS002G002082P01LogPositive.hi = N3.frac (776507901347) (549755813888) := rfl
  have hBridge11 : q11EdgeS002G002082P01LogValue.lo = N3.frac (1553015802693) (1099511627776) := rfl
  have hBridge12 : q11EdgeS002G002082P01LogValue.hi = N3.frac (776507901347) (549755813888) := rfl
  have hInt13 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1553015802693 : Int) * 1099511627776 = (1553015802693 : Int) * 1099511627776 := rfl
  have hBridge16 : q11EdgeS002G002082P01LogPositive.lo = q11EdgeS002G002082P01LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (776507901347 : Int) * 549755813888 = (776507901347 : Int) * 549755813888 := rfl
  have hBridge20 : q11EdgeS002G002082P01LogPositive.hi = q11EdgeS002G002082P01LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS002G002082P01AtanMagnitude : Rat := ((202929150387461874647 : Rat) / 14509736555000000000)
def q11EdgeS002G002082P01AtanReduced : Rat := ((14509736555000000000 : Rat) / 202929150387461874647)
def q11EdgeS002G002082P01AtanRatio : Rat := ((14509736555000000000 : Rat) / 202929150387461874647)
def q11EdgeS002G002082P01AtanDown : Rat := ((78616719321 : Rat) / 1099511627776)
def q11EdgeS002G002082P01AtanUp : Rat := ((39308359661 : Rat) / 549755813888)
def q11EdgeS002G002082P01AtanIndex : Nat := 0
theorem q11EdgeS002G002082P01AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS002G002082P01AtanArgument = q11EdgeS002G002082P01AtanMagnitude := by
  have hBridge1 : q11EdgeS002G002082P01AtanArgument = N3.frac (202929150387461874647) (14509736555000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (14509736555000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 14509736554999999999 rfl
  have hInt5 : (0 : Int) * 14509736555000000000 ≤ (202929150387461874647 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 202929150387461874647 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS002G002082P01AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS002G002082P01AtanMagnitude = N3.frac (202929150387461874647) (14509736555000000000) := rfl
  have hInt8 : (14509736555000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (14509736555000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (202929150387461874647 : Int) * 14509736555000000000 = (202929150387461874647 : Int) * 14509736555000000000 := rfl
  have hBridge11 : q11EdgeS002G002082P01AtanArgument = q11EdgeS002G002082P01AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS002G002082P01AtanReduced_exact : q11AtanPArg082 q11EdgeS002G002082P01AtanMagnitude = q11EdgeS002G002082P01AtanReduced := by
  have hBridge1 : q11EdgeS002G002082P01AtanMagnitude = N3.frac (202929150387461874647) (14509736555000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (14509736555000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 14509736554999999999 rfl
  have hInt5 : (1 : Int) * 14509736555000000000 < (202929150387461874647 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 188419413832461874646 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS002G002082P01AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (14509736555000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (202929150387461874647 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (202929150387461874647 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 14509736555000000000 * (202929150387461874647 : Int) = (14509736555000000000 : Int) * 1 * (202929150387461874647 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS002G002082P01AtanMagnitude) = N3.frac (14509736555000000000) (202929150387461874647) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS002G002082P01AtanReduced = N3.frac (14509736555000000000) (202929150387461874647) := rfl
  have hInt14 : (202929150387461874647 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (202929150387461874647 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (14509736555000000000 : Int) * 202929150387461874647 = (14509736555000000000 : Int) * 202929150387461874647 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS002G002082P01AtanMagnitude) = q11EdgeS002G002082P01AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS002G002082P01AtanIndex_exact : atIdx q11EdgeS002G002082P01AtanReduced = q11EdgeS002G002082P01AtanIndex := by
  have hBridge1 : q11EdgeS002G002082P01AtanReduced = N3.frac (14509736555000000000) (202929150387461874647) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (202929150387461874647 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 202929150387461874646 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (14509736555000000000 : Int) * 8 < (1 : Int) * 202929150387461874647 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 86851257947461874646 rfl
  have hBridge13 : q11EdgeS002G002082P01AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS002G002082P01AtanIndex]
theorem q11EdgeS002G002082P01AtanRatio_exact : (q11EdgeS002G002082P01AtanReduced - (q11EdgeS002G002082P01AtanIndex : Rat) / 4) / (1 + q11EdgeS002G002082P01AtanReduced * ((q11EdgeS002G002082P01AtanIndex : Rat) / 4)) = q11EdgeS002G002082P01AtanRatio := by
  have hBridge1 : q11EdgeS002G002082P01AtanReduced = N3.frac (14509736555000000000) (202929150387461874647) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS002G002082P01AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS002G002082P01AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS002G002082P01AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS002G002082P01AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (202929150387461874647 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (202929150387461874647 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((14509736555000000000 : Int) * 1 - (0 : Int) * 202929150387461874647) * (202929150387461874647 : Int) = (14509736555000000000 : Int) * 202929150387461874647 * 1 := rfl
  have hBridge16 : (q11EdgeS002G002082P01AtanReduced - ((q11EdgeS002G002082P01AtanIndex : Rat) / (4 : Rat))) = N3.frac (14509736555000000000) (202929150387461874647) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (202929150387461874647 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (14509736555000000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 202929150387461874647 * 1 := rfl
  have hBridge22 : (q11EdgeS002G002082P01AtanReduced * ((q11EdgeS002G002082P01AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS002G002082P01AtanReduced * ((q11EdgeS002G002082P01AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (202929150387461874647 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (202929150387461874647 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (14509736555000000000 : Int) * 1 * (202929150387461874647 : Int) = (14509736555000000000 : Int) * 202929150387461874647 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS002G002082P01AtanReduced - ((q11EdgeS002G002082P01AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS002G002082P01AtanReduced * ((q11EdgeS002G002082P01AtanIndex : Rat) / (4 : Rat))))) = N3.frac (14509736555000000000) (202929150387461874647) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS002G002082P01AtanRatio = N3.frac (14509736555000000000) (202929150387461874647) := rfl
  have hInt35 : (202929150387461874647 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (202929150387461874647 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (14509736555000000000 : Int) * 202929150387461874647 = (14509736555000000000 : Int) * 202929150387461874647 := rfl
  have hBridge38 : ((q11EdgeS002G002082P01AtanReduced - ((q11EdgeS002G002082P01AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS002G002082P01AtanReduced * ((q11EdgeS002G002082P01AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS002G002082P01AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS002G002082P01AtanDown_exact : rdn q11EdgeS002G002082P01AtanRatio = q11EdgeS002G002082P01AtanDown := by
  have hBridge1 : q11EdgeS002G002082P01AtanRatio = N3.frac (14509736555000000000) (202929150387461874647) := rfl
  have hInt2 : 0 < (202929150387461874647 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (78616719321 : Int) * 202929150387461874647 ≤ (14509736555000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 128891954968315045313 rfl
  have hInt4 : (14509736555000000000 : Int) * 1099511627776 < ((78616719321 : Int)+1) * 202929150387461874647 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 74037195419146829333 rfl
  have hBridge5 : (rdn q11EdgeS002G002082P01AtanRatio) = N3.frac (78616719321) 1099511627776 := root129_rdn_cert (78616719321 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS002G002082P01AtanDown = N3.frac (78616719321) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (78616719321 : Int) * 1099511627776 = (78616719321 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS002G002082P01AtanRatio) = q11EdgeS002G002082P01AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS002G002082P01AtanUp_exact : rup q11EdgeS002G002082P01AtanRatio = q11EdgeS002G002082P01AtanUp := by
  have hBridge1 : q11EdgeS002G002082P01AtanRatio = N3.frac (14509736555000000000) (202929150387461874647) := rfl
  have hInt2 : 0 < (202929150387461874647 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((78616719322 : Int)-1) * 202929150387461874647 < (14509736555000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 128891954968315045312 rfl
  have hInt4 : (14509736555000000000 : Int) * 1099511627776 ≤ (78616719322 : Int) * 202929150387461874647 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 74037195419146829334 rfl
  have hBridge5 : (rup q11EdgeS002G002082P01AtanRatio) = N3.frac (78616719322) 1099511627776 := root129_rup_cert (78616719322 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS002G002082P01AtanUp = N3.frac (39308359661) (549755813888) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (78616719322 : Int) * 549755813888 = (39308359661 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS002G002082P01AtanRatio) = q11EdgeS002G002082P01AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS002G002082P01AtanH0 : Rat := ((141782452638270190124018264611051093099896133657006497436686598678830624428506500715870492053696426827357216756440619350411 : Rat) / (55 * 2 ^ 400))
def q11EdgeS002G002082P01AtanH1 : Rat := ((117120232624657247675975364698235331687685579045826009438714577473714923959751492462142939746139727 : Rat) / (165 * 2 ^ 320))
def q11EdgeS002G002082P01AtanH2 : Rat := ((19364625644373241847179731678030058405195815346447729836448273140753631211 : Rat) / (55 * 2 ^ 240))
def q11EdgeS002G002082P01AtanH3 : Rat := ((16012859383066742153848142195023461899393590319655 : Rat) / (77 * 2 ^ 160))
def q11EdgeS002G002082P01AtanH4 : Rat := ((13242558718749748869458567 : Rat) / (99 * 2 ^ 80))
def q11EdgeS002G002082P01AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS002G002082P01AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS002G002082P01AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS002G002082P01AtanP1 : Rat := ((6180588556796894701041 : Rat) / (1 * 2 ^ 80))
def q11EdgeS002G002082P01AtanP2 : Rat := ((38199674908408721675817132938139224766483681 : Rat) / (1 * 2 ^ 160))
def q11EdgeS002G002082P01AtanP3 : Rat := ((236096473612272411876144271103081219198565022616477152007300211921 : Rat) / (1 * 2 ^ 240))
def q11EdgeS002G002082P01AtanP4 : Rat := ((1459215163108110878752301940395357286557653233872462126045949081904771991504321239309761 : Rat) / (1 * 2 ^ 320))
def q11EdgeS002G002082P01AtanP5 : Rat := ((9018808539010504319155113002549734814711366657704273021600364986437322305534548775226752441554494609288161201 : Rat) / (1 * 2 ^ 400))
def q11EdgeS002G002082P01AtanP6 : Rat := ((55741544852150443293199456837817442842513296003630243130998538669534074044113821601143797551247923826427986232162351078091510510241 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS002G002082P01AtanH6_exact : hsum (-q11EdgeS002G002082P01AtanDown ^ 2) 6 0 = q11EdgeS002G002082P01AtanH6 := by
  have hBridge1 : q11EdgeS002G002082P01AtanDown = N3.frac (78616719321) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (78616719321 : Int) * (78616719321 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (6180588556796894701041 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G002082P01AtanDown * q11EdgeS002G002082P01AtanDown) = N3.frac (6180588556796894701041) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G002082P01AtanDown ^ 2) = (q11EdgeS002G002082P01AtanDown * q11EdgeS002G002082P01AtanDown) := pow_two q11EdgeS002G002082P01AtanDown
  have hBridge8 : (q11EdgeS002G002082P01AtanDown ^ 2) = N3.frac (6180588556796894701041) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G002082P01AtanDown ^ 2)) = N3.frac (-6180588556796894701041) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (6180588556796894701041) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G002082P01AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS002G002082P01AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS002G002082P01AtanH5_exact : hsum (-q11EdgeS002G002082P01AtanDown ^ 2) 5 1 = q11EdgeS002G002082P01AtanH5 := by
  have hBridge1 : q11EdgeS002G002082P01AtanDown = N3.frac (78616719321) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (78616719321 : Int) * (78616719321 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (6180588556796894701041 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G002082P01AtanDown * q11EdgeS002G002082P01AtanDown) = N3.frac (6180588556796894701041) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G002082P01AtanDown ^ 2) = (q11EdgeS002G002082P01AtanDown * q11EdgeS002G002082P01AtanDown) := pow_two q11EdgeS002G002082P01AtanDown
  have hBridge8 : (q11EdgeS002G002082P01AtanDown ^ 2) = N3.frac (6180588556796894701041) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G002082P01AtanDown ^ 2)) = N3.frac (-6180588556796894701041) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (6180588556796894701041) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G002082P01AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G002082P01AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-6180588556796894701041 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS002G002082P01AtanDown ^ 2)) * q11EdgeS002G002082P01AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS002G002082P01AtanDown ^ 2)) * q11EdgeS002G002082P01AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS002G002082P01AtanDown ^ 2)) * q11EdgeS002G002082P01AtanH6)) = q11EdgeS002G002082P01AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G002082P01AtanDown ^ 2) 5 0 q11EdgeS002G002082P01AtanH6 q11EdgeS002G002082P01AtanH5 q11EdgeS002G002082P01AtanH6_exact hBridge33
private theorem root158SharedFracBridge_e55672a7b122e7bf : q11EdgeS002G002082P01AtanH4 = N3.frac (13242558718749748869458567) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS002G002082P01AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G002082P01AtanH4_exact : hsum (-q11EdgeS002G002082P01AtanDown ^ 2) 4 2 = q11EdgeS002G002082P01AtanH4 := by
  have hBridge1 : q11EdgeS002G002082P01AtanDown = N3.frac (78616719321) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (78616719321 : Int) * (78616719321 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (6180588556796894701041 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G002082P01AtanDown * q11EdgeS002G002082P01AtanDown) = N3.frac (6180588556796894701041) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G002082P01AtanDown ^ 2) = (q11EdgeS002G002082P01AtanDown * q11EdgeS002G002082P01AtanDown) := pow_two q11EdgeS002G002082P01AtanDown
  have hBridge8 : (q11EdgeS002G002082P01AtanDown ^ 2) = N3.frac (6180588556796894701041) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G002082P01AtanDown ^ 2)) = N3.frac (-6180588556796894701041) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (6180588556796894701041) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G002082P01AtanH4 = N3.frac (13242558718749748869458567) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_e55672a7b122e7bf
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G002082P01AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-6180588556796894701041 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-6180588556796894701041 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS002G002082P01AtanDown ^ 2)) * q11EdgeS002G002082P01AtanH5) = N3.frac (-6180588556796894701041) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-6180588556796894701041 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13242558718749748869458567 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS002G002082P01AtanDown ^ 2)) * q11EdgeS002G002082P01AtanH5)) = N3.frac (13242558718749748869458567) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (13242558718749748869458567 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13242558718749748869458567 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS002G002082P01AtanDown ^ 2)) * q11EdgeS002G002082P01AtanH5)) = q11EdgeS002G002082P01AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G002082P01AtanDown ^ 2) 4 1 q11EdgeS002G002082P01AtanH5 q11EdgeS002G002082P01AtanH4 q11EdgeS002G002082P01AtanH5_exact hBridge33
private theorem root158SharedFracBridge_d0d470857000f023 : q11EdgeS002G002082P01AtanH3 = N3.frac (16012859383066742153848142195023461899393590319655) (((77 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS002G002082P01AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G002082P01AtanH3_exact : hsum (-q11EdgeS002G002082P01AtanDown ^ 2) 3 3 = q11EdgeS002G002082P01AtanH3 := by
  have hBridge1 : q11EdgeS002G002082P01AtanDown = N3.frac (78616719321) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (78616719321 : Int) * (78616719321 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (6180588556796894701041 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G002082P01AtanDown * q11EdgeS002G002082P01AtanDown) = N3.frac (6180588556796894701041) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G002082P01AtanDown ^ 2) = (q11EdgeS002G002082P01AtanDown * q11EdgeS002G002082P01AtanDown) := pow_two q11EdgeS002G002082P01AtanDown
  have hBridge8 : (q11EdgeS002G002082P01AtanDown ^ 2) = N3.frac (6180588556796894701041) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G002082P01AtanDown ^ 2)) = N3.frac (-6180588556796894701041) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (6180588556796894701041) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G002082P01AtanH3 = N3.frac (16012859383066742153848142195023461899393590319655) (((77 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_d0d470857000f023
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G002082P01AtanH4 = N3.frac (13242558718749748869458567) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_e55672a7b122e7bf
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((11 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-6180588556796894701041 : Int) * (13242558718749748869458567 : Int) * (((11 * 2 ^ 160 : Nat) : Int) : Int) = (-9094089653312849484627280693664473831666807583 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G002082P01AtanDown ^ 2)) * q11EdgeS002G002082P01AtanH4) = N3.frac (-9094089653312849484627280693664473831666807583) (((11 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 160 : Nat) : Int) + (-9094089653312849484627280693664473831666807583 : Int) * 7) * (((77 * 2 ^ 160 : Nat) : Int) : Int) = (16012859383066742153848142195023461899393590319655 : Int) * 7 * ((11 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS002G002082P01AtanDown ^ 2)) * q11EdgeS002G002082P01AtanH4)) = N3.frac (16012859383066742153848142195023461899393590319655) (((77 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt31 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt32 : (16012859383066742153848142195023461899393590319655 : Int) * ((77 * 2 ^ 160 : Nat) : Int) = (16012859383066742153848142195023461899393590319655 : Int) * ((77 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS002G002082P01AtanDown ^ 2)) * q11EdgeS002G002082P01AtanH4)) = q11EdgeS002G002082P01AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G002082P01AtanDown ^ 2) 3 2 q11EdgeS002G002082P01AtanH4 q11EdgeS002G002082P01AtanH3 q11EdgeS002G002082P01AtanH4_exact hBridge33
private theorem root158SharedFracBridge_407619f400ee6fc8 : q11EdgeS002G002082P01AtanH2 = N3.frac (19364625644373241847179731678030058405195815346447729836448273140753631211) (((55 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS002G002082P01AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G002082P01AtanH2_exact : hsum (-q11EdgeS002G002082P01AtanDown ^ 2) 2 4 = q11EdgeS002G002082P01AtanH2 := by
  have hBridge1 : q11EdgeS002G002082P01AtanDown = N3.frac (78616719321) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (78616719321 : Int) * (78616719321 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (6180588556796894701041 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G002082P01AtanDown * q11EdgeS002G002082P01AtanDown) = N3.frac (6180588556796894701041) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G002082P01AtanDown ^ 2) = (q11EdgeS002G002082P01AtanDown * q11EdgeS002G002082P01AtanDown) := pow_two q11EdgeS002G002082P01AtanDown
  have hBridge8 : (q11EdgeS002G002082P01AtanDown ^ 2) = N3.frac (6180588556796894701041) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G002082P01AtanDown ^ 2)) = N3.frac (-6180588556796894701041) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (6180588556796894701041) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G002082P01AtanH2 = N3.frac (19364625644373241847179731678030058405195815346447729836448273140753631211) (((55 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_407619f400ee6fc8
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G002082P01AtanH3 = N3.frac (16012859383066742153848142195023461899393590319655) (((77 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_d0d470857000f023
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt22 : (((11 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-6180588556796894701041 : Int) * (16012859383066742153848142195023461899393590319655 : Int) * (((11 * 2 ^ 240 : Nat) : Int) : Int) = (-14138413637797155647308166028409053781301503836815740577879014693037265 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((77 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G002082P01AtanDown ^ 2)) * q11EdgeS002G002082P01AtanH3) = N3.frac (-14138413637797155647308166028409053781301503836815740577879014693037265) (((11 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((55 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 240 : Nat) : Int) + (-14138413637797155647308166028409053781301503836815740577879014693037265 : Int) * 5) * (((55 * 2 ^ 240 : Nat) : Int) : Int) = (19364625644373241847179731678030058405195815346447729836448273140753631211 : Int) * 5 * ((11 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS002G002082P01AtanDown ^ 2)) * q11EdgeS002G002082P01AtanH3)) = N3.frac (19364625644373241847179731678030058405195815346447729836448273140753631211) (((55 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((55 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt31 : (((55 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt32 : (19364625644373241847179731678030058405195815346447729836448273140753631211 : Int) * ((55 * 2 ^ 240 : Nat) : Int) = (19364625644373241847179731678030058405195815346447729836448273140753631211 : Int) * ((55 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS002G002082P01AtanDown ^ 2)) * q11EdgeS002G002082P01AtanH3)) = q11EdgeS002G002082P01AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G002082P01AtanDown ^ 2) 2 3 q11EdgeS002G002082P01AtanH3 q11EdgeS002G002082P01AtanH2 q11EdgeS002G002082P01AtanH3_exact hBridge33
private theorem root158SharedFracBridge_8ce78b57196d993d : q11EdgeS002G002082P01AtanH1 = N3.frac (117120232624657247675975364698235331687685579045826009438714577473714923959751492462142939746139727) (((165 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS002G002082P01AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G002082P01AtanH1_exact : hsum (-q11EdgeS002G002082P01AtanDown ^ 2) 1 5 = q11EdgeS002G002082P01AtanH1 := by
  have hBridge1 : q11EdgeS002G002082P01AtanDown = N3.frac (78616719321) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (78616719321 : Int) * (78616719321 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (6180588556796894701041 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G002082P01AtanDown * q11EdgeS002G002082P01AtanDown) = N3.frac (6180588556796894701041) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G002082P01AtanDown ^ 2) = (q11EdgeS002G002082P01AtanDown * q11EdgeS002G002082P01AtanDown) := pow_two q11EdgeS002G002082P01AtanDown
  have hBridge8 : (q11EdgeS002G002082P01AtanDown ^ 2) = N3.frac (6180588556796894701041) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G002082P01AtanDown ^ 2)) = N3.frac (-6180588556796894701041) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (6180588556796894701041) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G002082P01AtanH1 = N3.frac (117120232624657247675975364698235331687685579045826009438714577473714923959751492462142939746139727) (((165 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_8ce78b57196d993d
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G002082P01AtanH2 = N3.frac (19364625644373241847179731678030058405195815346447729836448273140753631211) (((55 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_407619f400ee6fc8
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((55 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt22 : (((55 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt23 : (-6180588556796894701041 : Int) * (19364625644373241847179731678030058405195815346447729836448273140753631211 : Int) * (((55 * 2 ^ 320 : Nat) : Int) : Int) = (-119684783664268951916943047030011538487723227929964302790903652169053652727912596373325011790651 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((55 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G002082P01AtanDown ^ 2)) * q11EdgeS002G002082P01AtanH2) = N3.frac (-119684783664268951916943047030011538487723227929964302790903652169053652727912596373325011790651) (((55 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((55 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt27 : (((165 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 165 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 164)
  have hInt28 : ((1 : Int) * ((55 * 2 ^ 320 : Nat) : Int) + (-119684783664268951916943047030011538487723227929964302790903652169053652727912596373325011790651 : Int) * 3) * (((165 * 2 ^ 320 : Nat) : Int) : Int) = (117120232624657247675975364698235331687685579045826009438714577473714923959751492462142939746139727 : Int) * 3 * ((55 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS002G002082P01AtanDown ^ 2)) * q11EdgeS002G002082P01AtanH2)) = N3.frac (117120232624657247675975364698235331687685579045826009438714577473714923959751492462142939746139727) (((165 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((165 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 165 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 164)
  have hInt31 : (((165 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 165 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 164)
  have hInt32 : (117120232624657247675975364698235331687685579045826009438714577473714923959751492462142939746139727 : Int) * ((165 * 2 ^ 320 : Nat) : Int) = (117120232624657247675975364698235331687685579045826009438714577473714923959751492462142939746139727 : Int) * ((165 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS002G002082P01AtanDown ^ 2)) * q11EdgeS002G002082P01AtanH2)) = q11EdgeS002G002082P01AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G002082P01AtanDown ^ 2) 1 4 q11EdgeS002G002082P01AtanH2 q11EdgeS002G002082P01AtanH1 q11EdgeS002G002082P01AtanH2_exact hBridge33
private theorem root158SharedFracBridge_685934604b1afc01 : q11EdgeS002G002082P01AtanH0 = N3.frac (141782452638270190124018264611051093099896133657006497436686598678830624428506500715870492053696426827357216756440619350411) (((55 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS002G002082P01AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G002082P01AtanH0_exact : hsum (-q11EdgeS002G002082P01AtanDown ^ 2) 0 6 = q11EdgeS002G002082P01AtanH0 := by
  have hBridge1 : q11EdgeS002G002082P01AtanDown = N3.frac (78616719321) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (78616719321 : Int) * (78616719321 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (6180588556796894701041 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G002082P01AtanDown * q11EdgeS002G002082P01AtanDown) = N3.frac (6180588556796894701041) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G002082P01AtanDown ^ 2) = (q11EdgeS002G002082P01AtanDown * q11EdgeS002G002082P01AtanDown) := pow_two q11EdgeS002G002082P01AtanDown
  have hBridge8 : (q11EdgeS002G002082P01AtanDown ^ 2) = N3.frac (6180588556796894701041) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G002082P01AtanDown ^ 2)) = N3.frac (-6180588556796894701041) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (6180588556796894701041) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G002082P01AtanH0 = N3.frac (141782452638270190124018264611051093099896133657006497436686598678830624428506500715870492053696426827357216756440619350411) (((55 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_685934604b1afc01
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G002082P01AtanH1 = N3.frac (117120232624657247675975364698235331687685579045826009438714577473714923959751492462142939746139727) (((165 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_8ce78b57196d993d
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((165 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 165 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 164)
  have hInt22 : (((55 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt23 : (-6180588556796894701041 : Int) * (117120232624657247675975364698235331687685579045826009438714577473714923959751492462142939746139727 : Int) * (((55 * 2 ^ 400 : Nat) : Int) : Int) = (-241290656509782307057289849114559988237684948600795768999665930904994782419764988760002376711153901617457702060492785269 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((165 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G002082P01AtanDown ^ 2)) * q11EdgeS002G002082P01AtanH1) = N3.frac (-241290656509782307057289849114559988237684948600795768999665930904994782419764988760002376711153901617457702060492785269) (((55 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((55 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt27 : (((55 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt28 : ((1 : Int) * ((55 * 2 ^ 400 : Nat) : Int) + (-241290656509782307057289849114559988237684948600795768999665930904994782419764988760002376711153901617457702060492785269 : Int) * 1) * (((55 * 2 ^ 400 : Nat) : Int) : Int) = (141782452638270190124018264611051093099896133657006497436686598678830624428506500715870492053696426827357216756440619350411 : Int) * 1 * ((55 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS002G002082P01AtanDown ^ 2)) * q11EdgeS002G002082P01AtanH1)) = N3.frac (141782452638270190124018264611051093099896133657006497436686598678830624428506500715870492053696426827357216756440619350411) (((55 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((55 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt31 : (((55 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt32 : (141782452638270190124018264611051093099896133657006497436686598678830624428506500715870492053696426827357216756440619350411 : Int) * ((55 * 2 ^ 400 : Nat) : Int) = (141782452638270190124018264611051093099896133657006497436686598678830624428506500715870492053696426827357216756440619350411 : Int) * ((55 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS002G002082P01AtanDown ^ 2)) * q11EdgeS002G002082P01AtanH1)) = q11EdgeS002G002082P01AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G002082P01AtanDown ^ 2) 0 5 q11EdgeS002G002082P01AtanH1 q11EdgeS002G002082P01AtanH0 q11EdgeS002G002082P01AtanH1_exact hBridge33
theorem q11EdgeS002G002082P01AtanP0_exact : (q11EdgeS002G002082P01AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS002G002082P01AtanP0 := by
  have hBridge1 : q11EdgeS002G002082P01AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS002G002082P01AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_9ca441f0c457f639 : q11EdgeS002G002082P01AtanP1 = N3.frac (6180588556796894701041) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS002G002082P01AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G002082P01AtanP1_exact : (q11EdgeS002G002082P01AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS002G002082P01AtanP1 := by
  have hBridge1 : q11EdgeS002G002082P01AtanP1 = N3.frac (6180588556796894701041) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_9ca441f0c457f639
  have hBridge2 : q11EdgeS002G002082P01AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS002G002082P01AtanDown = N3.frac (78616719321) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (78616719321 : Int) * (78616719321 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (6180588556796894701041 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G002082P01AtanDown * q11EdgeS002G002082P01AtanDown) = N3.frac (6180588556796894701041) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G002082P01AtanDown ^ 2) = (q11EdgeS002G002082P01AtanDown * q11EdgeS002G002082P01AtanDown) := pow_two q11EdgeS002G002082P01AtanDown
  have hBridge10 : (q11EdgeS002G002082P01AtanDown ^ 2) = N3.frac (6180588556796894701041) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (6180588556796894701041 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (6180588556796894701041 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G002082P01AtanP0 * (q11EdgeS002G002082P01AtanDown ^ 2)) = N3.frac (6180588556796894701041) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (6180588556796894701041 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (6180588556796894701041 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G002082P01AtanP0 * (q11EdgeS002G002082P01AtanDown ^ 2)) = q11EdgeS002G002082P01AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G002082P01AtanDown ^ 2) 0 q11EdgeS002G002082P01AtanP0 q11EdgeS002G002082P01AtanP1 q11EdgeS002G002082P01AtanP0_exact hBridge19
private theorem root158SharedFracBridge_d545b25529c39966 : q11EdgeS002G002082P01AtanP2 = N3.frac (38199674908408721675817132938139224766483681) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS002G002082P01AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G002082P01AtanP2_exact : (q11EdgeS002G002082P01AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS002G002082P01AtanP2 := by
  have hBridge1 : q11EdgeS002G002082P01AtanP2 = N3.frac (38199674908408721675817132938139224766483681) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_d545b25529c39966
  have hBridge2 : q11EdgeS002G002082P01AtanP1 = N3.frac (6180588556796894701041) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_9ca441f0c457f639
  have hBridge3 : q11EdgeS002G002082P01AtanDown = N3.frac (78616719321) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (78616719321 : Int) * (78616719321 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (6180588556796894701041 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G002082P01AtanDown * q11EdgeS002G002082P01AtanDown) = N3.frac (6180588556796894701041) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G002082P01AtanDown ^ 2) = (q11EdgeS002G002082P01AtanDown * q11EdgeS002G002082P01AtanDown) := pow_two q11EdgeS002G002082P01AtanDown
  have hBridge10 : (q11EdgeS002G002082P01AtanDown ^ 2) = N3.frac (6180588556796894701041) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (6180588556796894701041 : Int) * (6180588556796894701041 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (38199674908408721675817132938139224766483681 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G002082P01AtanP1 * (q11EdgeS002G002082P01AtanDown ^ 2)) = N3.frac (38199674908408721675817132938139224766483681) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (38199674908408721675817132938139224766483681 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (38199674908408721675817132938139224766483681 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G002082P01AtanP1 * (q11EdgeS002G002082P01AtanDown ^ 2)) = q11EdgeS002G002082P01AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G002082P01AtanDown ^ 2) 1 q11EdgeS002G002082P01AtanP1 q11EdgeS002G002082P01AtanP2 q11EdgeS002G002082P01AtanP1_exact hBridge19
private theorem root158SharedFracBridge_4e989ea7668720fc : q11EdgeS002G002082P01AtanP3 = N3.frac (236096473612272411876144271103081219198565022616477152007300211921) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS002G002082P01AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G002082P01AtanP3_exact : (q11EdgeS002G002082P01AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS002G002082P01AtanP3 := by
  have hBridge1 : q11EdgeS002G002082P01AtanP3 = N3.frac (236096473612272411876144271103081219198565022616477152007300211921) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_4e989ea7668720fc
  have hBridge2 : q11EdgeS002G002082P01AtanP2 = N3.frac (38199674908408721675817132938139224766483681) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_d545b25529c39966
  have hBridge3 : q11EdgeS002G002082P01AtanDown = N3.frac (78616719321) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (78616719321 : Int) * (78616719321 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (6180588556796894701041 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G002082P01AtanDown * q11EdgeS002G002082P01AtanDown) = N3.frac (6180588556796894701041) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G002082P01AtanDown ^ 2) = (q11EdgeS002G002082P01AtanDown * q11EdgeS002G002082P01AtanDown) := pow_two q11EdgeS002G002082P01AtanDown
  have hBridge10 : (q11EdgeS002G002082P01AtanDown ^ 2) = N3.frac (6180588556796894701041) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (38199674908408721675817132938139224766483681 : Int) * (6180588556796894701041 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (236096473612272411876144271103081219198565022616477152007300211921 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G002082P01AtanP2 * (q11EdgeS002G002082P01AtanDown ^ 2)) = N3.frac (236096473612272411876144271103081219198565022616477152007300211921) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (236096473612272411876144271103081219198565022616477152007300211921 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (236096473612272411876144271103081219198565022616477152007300211921 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G002082P01AtanP2 * (q11EdgeS002G002082P01AtanDown ^ 2)) = q11EdgeS002G002082P01AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G002082P01AtanDown ^ 2) 2 q11EdgeS002G002082P01AtanP2 q11EdgeS002G002082P01AtanP3 q11EdgeS002G002082P01AtanP2_exact hBridge19
private theorem root158SharedFracBridge_32e48c3303e7d9b7 : q11EdgeS002G002082P01AtanP4 = N3.frac (1459215163108110878752301940395357286557653233872462126045949081904771991504321239309761) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS002G002082P01AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G002082P01AtanP4_exact : (q11EdgeS002G002082P01AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS002G002082P01AtanP4 := by
  have hBridge1 : q11EdgeS002G002082P01AtanP4 = N3.frac (1459215163108110878752301940395357286557653233872462126045949081904771991504321239309761) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_32e48c3303e7d9b7
  have hBridge2 : q11EdgeS002G002082P01AtanP3 = N3.frac (236096473612272411876144271103081219198565022616477152007300211921) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_4e989ea7668720fc
  have hBridge3 : q11EdgeS002G002082P01AtanDown = N3.frac (78616719321) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (78616719321 : Int) * (78616719321 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (6180588556796894701041 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G002082P01AtanDown * q11EdgeS002G002082P01AtanDown) = N3.frac (6180588556796894701041) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G002082P01AtanDown ^ 2) = (q11EdgeS002G002082P01AtanDown * q11EdgeS002G002082P01AtanDown) := pow_two q11EdgeS002G002082P01AtanDown
  have hBridge10 : (q11EdgeS002G002082P01AtanDown ^ 2) = N3.frac (6180588556796894701041) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (236096473612272411876144271103081219198565022616477152007300211921 : Int) * (6180588556796894701041 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (1459215163108110878752301940395357286557653233872462126045949081904771991504321239309761 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G002082P01AtanP3 * (q11EdgeS002G002082P01AtanDown ^ 2)) = N3.frac (1459215163108110878752301940395357286557653233872462126045949081904771991504321239309761) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1459215163108110878752301940395357286557653233872462126045949081904771991504321239309761 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (1459215163108110878752301940395357286557653233872462126045949081904771991504321239309761 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G002082P01AtanP3 * (q11EdgeS002G002082P01AtanDown ^ 2)) = q11EdgeS002G002082P01AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G002082P01AtanDown ^ 2) 3 q11EdgeS002G002082P01AtanP3 q11EdgeS002G002082P01AtanP4 q11EdgeS002G002082P01AtanP3_exact hBridge19
private theorem root158SharedFracBridge_47a85f4f16e88dfa : q11EdgeS002G002082P01AtanP5 = N3.frac (9018808539010504319155113002549734814711366657704273021600364986437322305534548775226752441554494609288161201) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS002G002082P01AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G002082P01AtanP5_exact : (q11EdgeS002G002082P01AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS002G002082P01AtanP5 := by
  have hBridge1 : q11EdgeS002G002082P01AtanP5 = N3.frac (9018808539010504319155113002549734814711366657704273021600364986437322305534548775226752441554494609288161201) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_47a85f4f16e88dfa
  have hBridge2 : q11EdgeS002G002082P01AtanP4 = N3.frac (1459215163108110878752301940395357286557653233872462126045949081904771991504321239309761) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_32e48c3303e7d9b7
  have hBridge3 : q11EdgeS002G002082P01AtanDown = N3.frac (78616719321) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (78616719321 : Int) * (78616719321 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (6180588556796894701041 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G002082P01AtanDown * q11EdgeS002G002082P01AtanDown) = N3.frac (6180588556796894701041) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G002082P01AtanDown ^ 2) = (q11EdgeS002G002082P01AtanDown * q11EdgeS002G002082P01AtanDown) := pow_two q11EdgeS002G002082P01AtanDown
  have hBridge10 : (q11EdgeS002G002082P01AtanDown ^ 2) = N3.frac (6180588556796894701041) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1459215163108110878752301940395357286557653233872462126045949081904771991504321239309761 : Int) * (6180588556796894701041 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (9018808539010504319155113002549734814711366657704273021600364986437322305534548775226752441554494609288161201 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G002082P01AtanP4 * (q11EdgeS002G002082P01AtanDown ^ 2)) = N3.frac (9018808539010504319155113002549734814711366657704273021600364986437322305534548775226752441554494609288161201) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (9018808539010504319155113002549734814711366657704273021600364986437322305534548775226752441554494609288161201 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (9018808539010504319155113002549734814711366657704273021600364986437322305534548775226752441554494609288161201 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G002082P01AtanP4 * (q11EdgeS002G002082P01AtanDown ^ 2)) = q11EdgeS002G002082P01AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G002082P01AtanDown ^ 2) 4 q11EdgeS002G002082P01AtanP4 q11EdgeS002G002082P01AtanP5 q11EdgeS002G002082P01AtanP4_exact hBridge19
private theorem root158SharedFracBridge_507383c620dfd7f7 : q11EdgeS002G002082P01AtanP6 = N3.frac (55741544852150443293199456837817442842513296003630243130998538669534074044113821601143797551247923826427986232162351078091510510241) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS002G002082P01AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G002082P01AtanP6_exact : (q11EdgeS002G002082P01AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS002G002082P01AtanP6 := by
  have hBridge1 : q11EdgeS002G002082P01AtanP6 = N3.frac (55741544852150443293199456837817442842513296003630243130998538669534074044113821601143797551247923826427986232162351078091510510241) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_507383c620dfd7f7
  have hBridge2 : q11EdgeS002G002082P01AtanP5 = N3.frac (9018808539010504319155113002549734814711366657704273021600364986437322305534548775226752441554494609288161201) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_47a85f4f16e88dfa
  have hBridge3 : q11EdgeS002G002082P01AtanDown = N3.frac (78616719321) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (78616719321 : Int) * (78616719321 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (6180588556796894701041 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G002082P01AtanDown * q11EdgeS002G002082P01AtanDown) = N3.frac (6180588556796894701041) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G002082P01AtanDown ^ 2) = (q11EdgeS002G002082P01AtanDown * q11EdgeS002G002082P01AtanDown) := pow_two q11EdgeS002G002082P01AtanDown
  have hBridge10 : (q11EdgeS002G002082P01AtanDown ^ 2) = N3.frac (6180588556796894701041) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (9018808539010504319155113002549734814711366657704273021600364986437322305534548775226752441554494609288161201 : Int) * (6180588556796894701041 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (55741544852150443293199456837817442842513296003630243130998538669534074044113821601143797551247923826427986232162351078091510510241 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G002082P01AtanP5 * (q11EdgeS002G002082P01AtanDown ^ 2)) = N3.frac (55741544852150443293199456837817442842513296003630243130998538669534074044113821601143797551247923826427986232162351078091510510241) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (55741544852150443293199456837817442842513296003630243130998538669534074044113821601143797551247923826427986232162351078091510510241 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (55741544852150443293199456837817442842513296003630243130998538669534074044113821601143797551247923826427986232162351078091510510241 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G002082P01AtanP5 * (q11EdgeS002G002082P01AtanDown ^ 2)) = q11EdgeS002G002082P01AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G002082P01AtanDown ^ 2) 5 q11EdgeS002G002082P01AtanP5 q11EdgeS002G002082P01AtanP6 q11EdgeS002G002082P01AtanP5_exact hBridge19
def q11EdgeS002G002082P01AtanSeries : QI := ⟨((175178340122045263489588842502934302221912875859144718674352826334950900718074368144366794825844408861448222103178673769737313024209977954741974428453751318273 : Rat) / (715 * 2 ^ 520)), ((175178340124277795746977254597194945431961681486048407007460074786695540581244903769380954134275777041900529978123432115993838407168960333376420571648986093823 : Rat) / (715 * 2 ^ 520))⟩
def q11EdgeS002G002082P01AtanShifted : QI := ⟨((175178340122045263489588842502934302221912875859144718674352826334950900718074368144366794825844408861448222103178673769737313024209977954741974428453751318273 : Rat) / (715 * 2 ^ 520)), ((175178340124277795746977254597194945431961681486048407007460074786695540581244903769380954134275777041900529978123432115993838407168960333376420571648986093823 : Rat) / (715 * 2 ^ 520))⟩
def q11EdgeS002G002082P01AtanPositive : QI := ⟨((70186906510244835492201847039995526196167592696354514404226456808111052435631327633142082514594606926656209251268620518256109715612319436370994311150625111652900887120124989 : Rat) / (13637542724609375 * 2 ^ 520)), ((70186906510287417665924290390057784116920670266416420812707603888546820530313318047919996900366447563360108315001284786049353935193375161704700245613071863750316354870109123 : Rat) / (13637542724609375 * 2 ^ 520))⟩
def q11EdgeS002G002082P01AtanValue : QI := ⟨((1648625672409 : Rat) / 1099511627776), ((1648625672411 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_7eebcb46c9ac5681 : q11EdgeS002G002082P01AtanSeries.lo = N3.frac (175178340122045263489588842502934302221912875859144718674352826334950900718074368144366794825844408861448222103178673769737313024209977954741974428453751318273) (((715 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G002082P01AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_22bb2dce2a567e5b : q11EdgeS002G002082P01AtanSeries.hi = N3.frac (175178340124277795746977254597194945431961681486048407007460074786695540581244903769380954134275777041900529978123432115993838407168960333376420571648986093823) (((715 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G002082P01AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G002082P01AtanSeries_exact : atser q11EdgeS002G002082P01AtanRatio = q11EdgeS002G002082P01AtanSeries := by
  refine q11Atser082_exact q11EdgeS002G002082P01AtanRatio q11EdgeS002G002082P01AtanDown q11EdgeS002G002082P01AtanUp q11EdgeS002G002082P01AtanH0 q11EdgeS002G002082P01AtanP6 q11EdgeS002G002082P01AtanSeries
    q11EdgeS002G002082P01AtanDown_exact q11EdgeS002G002082P01AtanUp_exact q11EdgeS002G002082P01AtanH0_exact q11EdgeS002G002082P01AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G002082P01AtanDown = N3.frac (78616719321) (1099511627776) := rfl
  have hBridge5 : q11EdgeS002G002082P01AtanUp = N3.frac (39308359661) (549755813888) := rfl
  have hBridge6 : q11EdgeS002G002082P01AtanH0 = N3.frac (141782452638270190124018264611051093099896133657006497436686598678830624428506500715870492053696426827357216756440619350411) (((55 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_685934604b1afc01
  have hBridge7 : q11EdgeS002G002082P01AtanP6 = N3.frac (55741544852150443293199456837817442842513296003630243130998538669534074044113821601143797551247923826427986232162351078091510510241) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_507383c620dfd7f7
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt10 : (0 : Int) * 1099511627776 ≤ (78616719321 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 78616719321 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS002G002082P01AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((55 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt14 : (((55 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt15 : (78616719321 : Int) * (141782452638270190124018264611051093099896133657006497436686598678830624428506500715870492053696426827357216756440619350411 : Int) * (((55 * 2 ^ 440 : Nat) : Int) : Int) = (11146471283705863479941250089604511021024774153965981094053296296575796625195061598003476043971612848426956833944850190474662932990931 : Int) * 1099511627776 * ((55 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS002G002082P01AtanDown * q11EdgeS002G002082P01AtanH0) = N3.frac (11146471283705863479941250089604511021024774153965981094053296296575796625195061598003476043971612848426956833944850190474662932990931) (((55 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (78616719321 : Int) * (55741544852150443293199456837817442842513296003630243130998538669534074044113821601143797551247923826427986232162351078091510510241 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (4382217386160443843647188606288348122187828198127989821296700349043925072971727684993788744646505140746277315633159897609782034136538193066361 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS002G002082P01AtanDown * q11EdgeS002G002082P01AtanP6) = N3.frac (4382217386160443843647188606288348122187828198127989821296700349043925072971727684993788744646505140746277315633159897609782034136538193066361) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (4382217386160443843647188606288348122187828198127989821296700349043925072971727684993788744646505140746277315633159897609782034136538193066361 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (4382217386160443843647188606288348122187828198127989821296700349043925072971727684993788744646505140746277315633159897609782034136538193066361 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS002G002082P01AtanDown * q11EdgeS002G002082P01AtanP6) / (13 : Rat)) = N3.frac (4382217386160443843647188606288348122187828198127989821296700349043925072971727684993788744646505140746277315633159897609782034136538193066361) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((55 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt30 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((715 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 715 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 714)
  have hInt32 : ((11146471283705863479941250089604511021024774153965981094053296296575796625195061598003476043971612848426956833944850190474662932990931 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (4382217386160443843647188606288348122187828198127989821296700349043925072971727684993788744646505140746277315633159897609782034136538193066361 : Int) * ((55 * 2 ^ 440 : Nat) : Int)) * (((715 * 2 ^ 520 : Nat) : Int) : Int) = (175178340122045263489588842502934302221912875859144718674352826334950900718074368144366794825844408861448222103178673769737313024209977954741974428453751318273 : Int) * ((55 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS002G002082P01AtanDown * q11EdgeS002G002082P01AtanH0) - ((q11EdgeS002G002082P01AtanDown * q11EdgeS002G002082P01AtanP6) / (13 : Rat))) = N3.frac (175178340122045263489588842502934302221912875859144718674352826334950900718074368144366794825844408861448222103178673769737313024209977954741974428453751318273) (((715 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((55 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt35 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((715 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 715 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 714)
  have hInt37 : ((11146471283705863479941250089604511021024774153965981094053296296575796625195061598003476043971612848426956833944850190474662932990931 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (4382217386160443843647188606288348122187828198127989821296700349043925072971727684993788744646505140746277315633159897609782034136538193066361 : Int) * ((55 * 2 ^ 440 : Nat) : Int)) * (((715 * 2 ^ 520 : Nat) : Int) : Int) = (175178340122045745533501320151757103412659567577438159335454620413831243355112762976124821715889758178210133218744155860242032671798715030765729447654988617983 : Int) * ((55 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS002G002082P01AtanDown * q11EdgeS002G002082P01AtanH0) + ((q11EdgeS002G002082P01AtanDown * q11EdgeS002G002082P01AtanP6) / (13 : Rat))) = N3.frac (175178340122045745533501320151757103412659567577438159335454620413831243355112762976124821715889758178210133218744155860242032671798715030765729447654988617983) (((715 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((39308359661 : Int) * 1099511627776 - (78616719321 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := rfl
  have hBridge43 : (q11EdgeS002G002082P01AtanUp - q11EdgeS002G002082P01AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((715 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 715 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 714)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((715 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 715 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 714)
  have hInt47 : ((175178340122045745533501320151757103412659567577438159335454620413831243355112762976124821715889758178210133218744155860242032671798715030765729447654988617983 : Int) * 1099511627776 + (1 : Int) * ((715 * 2 ^ 520 : Nat) : Int)) * (((715 * 2 ^ 520 : Nat) : Int) : Int) = (175178340124277795746977254597194945431961681486048407007460074786695540581244903769380954134275777041900529978123432115993838407168960333376420571648986093823 : Int) * ((715 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS002G002082P01AtanDown * q11EdgeS002G002082P01AtanH0) + ((q11EdgeS002G002082P01AtanDown * q11EdgeS002G002082P01AtanP6) / (13 : Rat))) + (q11EdgeS002G002082P01AtanUp - q11EdgeS002G002082P01AtanDown)) = N3.frac (175178340124277795746977254597194945431961681486048407007460074786695540581244903769380954134275777041900529978123432115993838407168960333376420571648986093823) (((715 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS002G002082P01AtanSeries.lo = N3.frac (175178340122045263489588842502934302221912875859144718674352826334950900718074368144366794825844408861448222103178673769737313024209977954741974428453751318273) (((715 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_7eebcb46c9ac5681
  have hBridge52 : q11EdgeS002G002082P01AtanSeries.hi = N3.frac (175178340124277795746977254597194945431961681486048407007460074786695540581244903769380954134275777041900529978123432115993838407168960333376420571648986093823) (((715 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_22bb2dce2a567e5b
  have hInt53 : (((715 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 715 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 714)
  have hInt54 : (((715 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 715 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 714)
  have hInt55 : (175178340122045263489588842502934302221912875859144718674352826334950900718074368144366794825844408861448222103178673769737313024209977954741974428453751318273 : Int) * ((715 * 2 ^ 520 : Nat) : Int) = (175178340122045263489588842502934302221912875859144718674352826334950900718074368144366794825844408861448222103178673769737313024209977954741974428453751318273 : Int) * ((715 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS002G002082P01AtanDown * q11EdgeS002G002082P01AtanH0) - ((q11EdgeS002G002082P01AtanDown * q11EdgeS002G002082P01AtanP6) / (13 : Rat))) = q11EdgeS002G002082P01AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((715 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 715 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 714)
  have hInt58 : (((715 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 715 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 714)
  have hInt59 : (175178340124277795746977254597194945431961681486048407007460074786695540581244903769380954134275777041900529978123432115993838407168960333376420571648986093823 : Int) * ((715 * 2 ^ 520 : Nat) : Int) = (175178340124277795746977254597194945431961681486048407007460074786695540581244903769380954134275777041900529978123432115993838407168960333376420571648986093823 : Int) * ((715 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS002G002082P01AtanDown * q11EdgeS002G002082P01AtanH0) + ((q11EdgeS002G002082P01AtanDown * q11EdgeS002G002082P01AtanP6) / (13 : Rat))) + (q11EdgeS002G002082P01AtanUp - q11EdgeS002G002082P01AtanDown)) = q11EdgeS002G002082P01AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_ff19e0f7056f349c : q11EdgeS002G002082P01AtanShifted.lo = N3.frac (175178340122045263489588842502934302221912875859144718674352826334950900718074368144366794825844408861448222103178673769737313024209977954741974428453751318273) (((715 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G002082P01AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_644b25f948f4fca9 : q11EdgeS002G002082P01AtanShifted.hi = N3.frac (175178340124277795746977254597194945431961681486048407007460074786695540581244903769380954134275777041900529978123432115993838407168960333376420571648986093823) (((715 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G002082P01AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G002082P01AtanShifted_exact : atanS q11EdgeS002G002082P01AtanReduced = q11EdgeS002G002082P01AtanShifted := by
  refine q11AtanS082_exact q11EdgeS002G002082P01AtanReduced q11EdgeS002G002082P01AtanRatio q11EdgeS002G002082P01AtanIndex q11EdgeS002G002082P01AtanSeries q11EdgeS002G002082P01AtanShifted
    q11EdgeS002G002082P01AtanIndex_exact q11EdgeS002G002082P01AtanRatio_exact q11EdgeS002G002082P01AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G002082P01AtanSeries.lo = N3.frac (175178340122045263489588842502934302221912875859144718674352826334950900718074368144366794825844408861448222103178673769737313024209977954741974428453751318273) (((715 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_7eebcb46c9ac5681
  have hBridge5 : q11EdgeS002G002082P01AtanSeries.hi = N3.frac (175178340124277795746977254597194945431961681486048407007460074786695540581244903769380954134275777041900529978123432115993838407168960333376420571648986093823) (((715 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_22bb2dce2a567e5b
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((715 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 715 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 714)
  have hInt8 : (((715 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 715 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 714)
  have hInt9 : ((0 : Int) * ((715 * 2 ^ 520 : Nat) : Int) + (175178340122045263489588842502934302221912875859144718674352826334950900718074368144366794825844408861448222103178673769737313024209977954741974428453751318273 : Int) * 1) * (((715 * 2 ^ 520 : Nat) : Int) : Int) = (175178340122045263489588842502934302221912875859144718674352826334950900718074368144366794825844408861448222103178673769737313024209977954741974428453751318273 : Int) * 1 * ((715 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS002G002082P01AtanSeries.lo) = N3.frac (175178340122045263489588842502934302221912875859144718674352826334950900718074368144366794825844408861448222103178673769737313024209977954741974428453751318273) (((715 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((715 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 715 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 714)
  have hInt13 : (((715 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 715 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 714)
  have hInt14 : ((0 : Int) * ((715 * 2 ^ 520 : Nat) : Int) + (175178340124277795746977254597194945431961681486048407007460074786695540581244903769380954134275777041900529978123432115993838407168960333376420571648986093823 : Int) * 1) * (((715 * 2 ^ 520 : Nat) : Int) : Int) = (175178340124277795746977254597194945431961681486048407007460074786695540581244903769380954134275777041900529978123432115993838407168960333376420571648986093823 : Int) * 1 * ((715 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS002G002082P01AtanSeries.hi) = N3.frac (175178340124277795746977254597194945431961681486048407007460074786695540581244903769380954134275777041900529978123432115993838407168960333376420571648986093823) (((715 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS002G002082P01AtanShifted.lo = N3.frac (175178340122045263489588842502934302221912875859144718674352826334950900718074368144366794825844408861448222103178673769737313024209977954741974428453751318273) (((715 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_ff19e0f7056f349c
  have hBridge17 : q11EdgeS002G002082P01AtanShifted.hi = N3.frac (175178340124277795746977254597194945431961681486048407007460074786695540581244903769380954134275777041900529978123432115993838407168960333376420571648986093823) (((715 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_644b25f948f4fca9
  have hInt18 : (((715 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 715 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 714)
  have hInt19 : (((715 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 715 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 714)
  have hInt20 : (175178340122045263489588842502934302221912875859144718674352826334950900718074368144366794825844408861448222103178673769737313024209977954741974428453751318273 : Int) * ((715 * 2 ^ 520 : Nat) : Int) = (175178340122045263489588842502934302221912875859144718674352826334950900718074368144366794825844408861448222103178673769737313024209977954741974428453751318273 : Int) * ((715 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS002G002082P01AtanSeries.lo) = q11EdgeS002G002082P01AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((715 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 715 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 714)
  have hInt23 : (((715 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 715 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 714)
  have hInt24 : (175178340124277795746977254597194945431961681486048407007460074786695540581244903769380954134275777041900529978123432115993838407168960333376420571648986093823 : Int) * ((715 * 2 ^ 520 : Nat) : Int) = (175178340124277795746977254597194945431961681486048407007460074786695540581244903769380954134275777041900529978123432115993838407168960333376420571648986093823 : Int) * ((715 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS002G002082P01AtanSeries.hi) = q11EdgeS002G002082P01AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS002G002082P01AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_4f5bd9a8f0dbae55 : q11EdgeS002G002082P01AtanPositive.lo = N3.frac (70186906510244835492201847039995526196167592696354514404226456808111052435631327633142082514594606926656209251268620518256109715612319436370994311150625111652900887120124989) (((13637542724609375 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G002082P01AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_d20fee01c901dd09 : q11EdgeS002G002082P01AtanPositive.hi = N3.frac (70186906510287417665924290390057784116920670266416420812707603888546820530313318047919996900366447563360108315001284786049353935193375161704700245613071863750316354870109123) (((13637542724609375 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G002082P01AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G002082P01AtanPositive_exact : atanP q11EdgeS002G002082P01AtanMagnitude = q11EdgeS002G002082P01AtanPositive := by
  refine q11AtanP082_exact q11EdgeS002G002082P01AtanMagnitude q11EdgeS002G002082P01AtanReduced q11EdgeS002G002082P01AtanShifted q11EdgeS002G002082P01AtanPositive
    q11EdgeS002G002082P01AtanReduced_exact q11EdgeS002G002082P01AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G002082P01AtanMagnitude = N3.frac (202929150387461874647) (14509736555000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (14509736555000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 14509736554999999999 rfl
  have hInt7 : (1 : Int) * 14509736555000000000 < (202929150387461874647 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 188419413832461874646 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS002G002082P01AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS002G002082P01AtanShifted.lo = N3.frac (175178340122045263489588842502934302221912875859144718674352826334950900718074368144366794825844408861448222103178673769737313024209977954741974428453751318273) (((715 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_ff19e0f7056f349c
  have hBridge24 : q11EdgeS002G002082P01AtanShifted.hi = N3.frac (175178340124277795746977254597194945431961681486048407007460074786695540581244903769380954134275777041900529978123432115993838407168960333376420571648986093823) (((715 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_644b25f948f4fca9
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((715 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 715 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 714)
  have hInt32 : (((13637542724609375 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13637542724609375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 13637542724609374)
  have hInt33 : ((157079632679489661923 : Int) * ((715 * 2 ^ 520 : Nat) : Int) - (175178340124277795746977254597194945431961681486048407007460074786695540581244903769380954134275777041900529978123432115993838407168960333376420571648986093823 : Int) * 100000000000000000000) * (((13637542724609375 * 2 ^ 520 : Nat) : Int) : Int) = (70186906510244835492201847039995526196167592696354514404226456808111052435631327633142082514594606926656209251268620518256109715612319436370994311150625111652900887120124989 : Int) * 100000000000000000000 * ((715 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS002G002082P01AtanShifted.hi) = N3.frac (70186906510244835492201847039995526196167592696354514404226456808111052435631327633142082514594606926656209251268620518256109715612319436370994311150625111652900887120124989) (((13637542724609375 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((715 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 715 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 714)
  have hInt42 : (((13637542724609375 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13637542724609375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 13637542724609374)
  have hInt43 : ((314159265358979323847 : Int) * ((715 * 2 ^ 520 : Nat) : Int) - (175178340122045263489588842502934302221912875859144718674352826334950900718074368144366794825844408861448222103178673769737313024209977954741974428453751318273 : Int) * 200000000000000000000) * (((13637542724609375 * 2 ^ 520 : Nat) : Int) : Int) = (70186906510287417665924290390057784116920670266416420812707603888546820530313318047919996900366447563360108315001284786049353935193375161704700245613071863750316354870109123 : Int) * 200000000000000000000 * ((715 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS002G002082P01AtanShifted.lo) = N3.frac (70186906510287417665924290390057784116920670266416420812707603888546820530313318047919996900366447563360108315001284786049353935193375161704700245613071863750316354870109123) (((13637542724609375 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS002G002082P01AtanPositive.lo = N3.frac (70186906510244835492201847039995526196167592696354514404226456808111052435631327633142082514594606926656209251268620518256109715612319436370994311150625111652900887120124989) (((13637542724609375 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_4f5bd9a8f0dbae55
  have hBridge46 : q11EdgeS002G002082P01AtanPositive.hi = N3.frac (70186906510287417665924290390057784116920670266416420812707603888546820530313318047919996900366447563360108315001284786049353935193375161704700245613071863750316354870109123) (((13637542724609375 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_d20fee01c901dd09
  have hInt47 : (((13637542724609375 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13637542724609375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 13637542724609374)
  have hInt48 : (((13637542724609375 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13637542724609375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 13637542724609374)
  have hInt49 : (70186906510244835492201847039995526196167592696354514404226456808111052435631327633142082514594606926656209251268620518256109715612319436370994311150625111652900887120124989 : Int) * ((13637542724609375 * 2 ^ 520 : Nat) : Int) = (70186906510244835492201847039995526196167592696354514404226456808111052435631327633142082514594606926656209251268620518256109715612319436370994311150625111652900887120124989 : Int) * ((13637542724609375 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS002G002082P01AtanShifted.hi) = q11EdgeS002G002082P01AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((13637542724609375 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13637542724609375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 13637542724609374)
  have hInt52 : (((13637542724609375 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13637542724609375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 13637542724609374)
  have hInt53 : (70186906510287417665924290390057784116920670266416420812707603888546820530313318047919996900366447563360108315001284786049353935193375161704700245613071863750316354870109123 : Int) * ((13637542724609375 * 2 ^ 520 : Nat) : Int) = (70186906510287417665924290390057784116920670266416420812707603888546820530313318047919996900366447563360108315001284786049353935193375161704700245613071863750316354870109123 : Int) * ((13637542724609375 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS002G002082P01AtanShifted.lo) = q11EdgeS002G002082P01AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS002G002082P01AtanValue_exact : atanI q11EdgeS002G002082P01AtanArgument = q11EdgeS002G002082P01AtanValue := by
  refine q11AtanI082_exact q11EdgeS002G002082P01AtanArgument q11EdgeS002G002082P01AtanMagnitude q11EdgeS002G002082P01AtanPositive q11EdgeS002G002082P01AtanValue
    q11EdgeS002G002082P01AtanMagnitude_exact q11EdgeS002G002082P01AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G002082P01AtanArgument = N3.frac (202929150387461874647) (14509736555000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (14509736555000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 14509736554999999999 rfl
  have hInt7 : (0 : Int) * 14509736555000000000 ≤ (202929150387461874647 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 202929150387461874647 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS002G002082P01AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS002G002082P01AtanPositive.lo = N3.frac (70186906510244835492201847039995526196167592696354514404226456808111052435631327633142082514594606926656209251268620518256109715612319436370994311150625111652900887120124989) (((13637542724609375 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_4f5bd9a8f0dbae55
  have hBridge10 : q11EdgeS002G002082P01AtanPositive.hi = N3.frac (70186906510287417665924290390057784116920670266416420812707603888546820530313318047919996900366447563360108315001284786049353935193375161704700245613071863750316354870109123) (((13637542724609375 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_d20fee01c901dd09
  have hInt11 : 0 < ((13637542724609375 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 13637542724609375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 13637542724609374)
  have hInt12 : (1648625672409 : Int) * ((13637542724609375 * 2 ^ 520 : Nat) : Int) ≤ (70186906510244835492201847039995526196167592696354514404226456808111052435631327633142082514594606926656209251268620518256109715612319436370994311150625111652900887120124989 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 40055871719035405172065841152277683699449097194551712620396766689813633708032305451012037198357074947838671833426526891059934790586293370437747453829789109843059503964094464 rfl
  have hInt13 : (70186906510244835492201847039995526196167592696354514404226456808111052435631327633142082514594606926656209251268620518256109715612319436370994311150625111652900887120124989 : Int) * 1099511627776 < ((1648625672409 : Int)+1) * ((13637542724609375 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 6753613973879423569122771512356984177248884063864113869214299873961079580554540683818725121903354499419007749597582124371871978019867750224850490698287690156940496035905535 rfl
  have hBridge14 : (rdn q11EdgeS002G002082P01AtanPositive.lo) = N3.frac (1648625672409) 1099511627776 := root129_rdn_cert (1648625672409 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((13637542724609375 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 13637542724609375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 13637542724609374)
  have hInt16 : ((1648625672411 : Int)-1) * ((13637542724609375 * 2 ^ 520 : Nat) : Int) < (70186906510287417665924290390057784116920670266416420812707603888546820530313318047919996900366447563360108315001284786049353935193375161704700245613071863750316354870109123 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 40065981169924677481777025876808546643112516215007884348387081322680290443539511150544987484064956391285047833063541163097481356207505049091153451655335378188546876477800447 rfl
  have hInt17 : (70186906510287417665924290390057784116920670266416420812707603888546820530313318047919996900366447563360108315001284786049353935193375161704700245613071863750316354870109123 : Int) * 1099511627776 ≤ (1648625672411 : Int) * ((13637542724609375 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 6743504522990151259411586787826121233585465043407942141223985241094422845047334984285774836195473055972631749960567852334325412398656071571444492872741421811453123522199552 rfl
  have hBridge18 : (rup q11EdgeS002G002082P01AtanPositive.hi) = N3.frac (1648625672411) 1099511627776 := root129_rup_cert (1648625672411 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS002G002082P01AtanValue.lo = N3.frac (1648625672409) (1099511627776) := rfl
  have hBridge20 : q11EdgeS002G002082P01AtanValue.hi = N3.frac (1648625672411) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1648625672409 : Int) * 1099511627776 = (1648625672409 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS002G002082P01AtanPositive.lo) = q11EdgeS002G002082P01AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1648625672411 : Int) * 1099511627776 = (1648625672411 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS002G002082P01AtanPositive.hi) = q11EdgeS002G002082P01AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS002G002082P01 : EV := ⟨⟨((-207296514241 : Rat) / 549755813888), ((-414593028479 : Rat) / 1099511627776)⟩, ⟨((1553015802693 : Rat) / 2199023255552), ((776507901347 : Rat) / 1099511627776)⟩, ⟨((1648625672409 : Rat) / 1099511627776), ((1648625672411 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS002G002082P01AtU_exact : edge q11EdgeS002G002082P01U q11EdgeS002G002082Y = q11EdgeS002G002082P01 := by
  refine q11Edge082_exact q11EdgeS002G002082P01U q11EdgeS002G002082Y q11EdgeS002G002082P01LogArgument q11EdgeS002G002082P01AtanArgument q11EdgeS002G002082P01LogValue q11EdgeS002G002082P01AtanValue q11EdgeS002G002082P01
    q11EdgeS002G002082P01LogArgument_exact q11EdgeS002G002082P01AtanArgument_exact q11EdgeS002G002082P01LogValue_exact q11EdgeS002G002082P01AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G002082P01U = N3.frac (202929150387461874647) (100401465370407702500) := rfl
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
  have hInt17 : 0 < (100401465370407702500 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 100401465370407702499 rfl
  have hInt18 : (0 : Int) * 100401465370407702500 ≤ (202929150387461874647 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 202929150387461874647 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS002G002082P01U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (40160586148163081 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 40160586148163080 rfl
  have hInt22 : (0 : Int) * 40160586148163081 ≤ (5803894622000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5803894622000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS002G002082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS002G002082P01LogValue.lo = N3.frac (1553015802693) (1099511627776) := rfl
  have hBridge25 : q11EdgeS002G002082P01LogValue.hi = N3.frac (776507901347) (549755813888) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (1553015802693 : Int) * (2199023255552 : Int) = (1553015802693 : Int) * 2 * 1099511627776 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G002082P01LogValue.lo) = N3.frac (1553015802693) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (776507901347 : Int) * (1099511627776 : Int) = (776507901347 : Int) * 2 * 549755813888 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G002082P01LogValue.hi) = N3.frac (776507901347) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS002G002082P01AtanValue.lo = N3.frac (1648625672409) (1099511627776) := rfl
  have hBridge37 : q11EdgeS002G002082P01AtanValue.hi = N3.frac (1648625672411) (1099511627776) := rfl
  have hInt38 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((1553015802693 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-646007452859 : Int) * 2199023255552 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G002082P01LogValue.lo) - (1 : Rat)) = N3.frac (-646007452859) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (100401465370407702500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (220785157241025335513086689280000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (202929150387461874647 : Int) * (-646007452859 : Int) * (220785157241025335513086689280000 : Int) = (-131093743552645198570681619765773 : Int) * 100401465370407702500 * 2199023255552 := rfl
  have hBridge47 : (q11EdgeS002G002082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G002082P01LogValue.lo) - (1 : Rat))) = N3.frac (-131093743552645198570681619765773) (220785157241025335513086689280000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (40160586148163081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (344976808189102086739197952 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (5803894622000000 : Int) * (1648625672409 : Int) * (344976808189102086739197952 : Int) = (74753513076451006909359375 : Int) * 40160586148163081 * 1099511627776 := rfl
  have hBridge52 : (q11EdgeS002G002082Y * q11EdgeS002G002082P01AtanValue.lo) = N3.frac (74753513076451006909359375) (344976808189102086739197952) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (220785157241025335513086689280000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (344976808189102086739197952 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (220785157241025335513086689280000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-131093743552645198570681619765773 : Int) * 344976808189102086739197952 + (74753513076451006909359375 : Int) * 220785157241025335513086689280000) * (220785157241025335513086689280000 : Int) = (-83251495183716554148691619765773 : Int) * 220785157241025335513086689280000 * 344976808189102086739197952 := rfl
  have hBridge57 : ((q11EdgeS002G002082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G002082P01LogValue.lo) - (1 : Rat))) + (q11EdgeS002G002082Y * q11EdgeS002G002082P01AtanValue.lo)) = N3.frac (-83251495183716554148691619765773) (220785157241025335513086689280000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((776507901347 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-323003726429 : Int) * 1099511627776 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G002082P01LogValue.hi) - (1 : Rat)) = N3.frac (-323003726429) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (100401465370407702500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (110392578620512667756543344640000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (202929150387461874647 : Int) * (-323003726429 : Int) * (110392578620512667756543344640000 : Int) = (-65546871776221134710147078945563 : Int) * 100401465370407702500 * 1099511627776 := rfl
  have hBridge67 : (q11EdgeS002G002082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G002082P01LogValue.hi) - (1 : Rat))) = N3.frac (-65546871776221134710147078945563) (110392578620512667756543344640000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (40160586148163081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (344976808189102086739197952 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (5803894622000000 : Int) * (1648625672411 : Int) * (344976808189102086739197952 : Int) = (74753513076541692762828125 : Int) * 40160586148163081 * 1099511627776 := rfl
  have hBridge72 : (q11EdgeS002G002082Y * q11EdgeS002G002082P01AtanValue.hi) = N3.frac (74753513076541692762828125) (344976808189102086739197952) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (110392578620512667756543344640000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (344976808189102086739197952 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (110392578620512667756543344640000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-65546871776221134710147078945563 : Int) * 344976808189102086739197952 + (74753513076541692762828125 : Int) * 110392578620512667756543344640000) * (110392578620512667756543344640000 : Int) = (-41625747591727793026042078945563 : Int) * 110392578620512667756543344640000 * 344976808189102086739197952 := rfl
  have hBridge77 : ((q11EdgeS002G002082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G002082P01LogValue.hi) - (1 : Rat))) + (q11EdgeS002G002082Y * q11EdgeS002G002082P01AtanValue.hi)) = N3.frac (-41625747591727793026042078945563) (110392578620512667756543344640000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (220785157241025335513086689280000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-414593028482 : Int) * 220785157241025335513086689280000 ≤ (-83251495183716554148691619765773 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 197252843835187063082996992049152 rfl
  have hInt80 : (-83251495183716554148691619765773 : Int) * 1099511627776 < ((-414593028482 : Int)+1) * 220785157241025335513086689280000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 23532313405838272430089697230847 rfl
  have hBridge81 : (rdn ((q11EdgeS002G002082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G002082P01LogValue.lo) - (1 : Rat))) + (q11EdgeS002G002082Y * q11EdgeS002G002082P01AtanValue.lo))) = N3.frac (-414593028482) 1099511627776 := root129_rdn_cert (-414593028482 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (110392578620512667756543344640000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-414593028479 : Int)-1) * 110392578620512667756543344640000 < (-41625747591727793026042078945563 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 21309993025805610578903524442111 rfl
  have hInt84 : (-41625747591727793026042078945563 : Int) * 1099511627776 ≤ (-414593028479 : Int) * 110392578620512667756543344640000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 89082585594707057177639820197888 rfl
  have hBridge85 : (rup ((q11EdgeS002G002082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G002082P01LogValue.hi) - (1 : Rat))) + (q11EdgeS002G002082Y * q11EdgeS002G002082P01AtanValue.hi))) = N3.frac (-414593028479) 1099511627776 := root129_rup_cert (-414593028479 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS002G002082P01.g.lo = N3.frac (-207296514241) (549755813888) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-414593028482 : Int) * 549755813888 = (-207296514241 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS002G002082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G002082P01LogValue.lo) - (1 : Rat))) + (q11EdgeS002G002082Y * q11EdgeS002G002082P01AtanValue.lo))) = q11EdgeS002G002082P01.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS002G002082P01.g.hi = N3.frac (-414593028479) (1099511627776) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-414593028479 : Int) * 1099511627776 = (-414593028479 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS002G002082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G002082P01LogValue.hi) - (1 : Rat))) + (q11EdgeS002G002082Y * q11EdgeS002G002082P01AtanValue.hi))) = q11EdgeS002G002082P01.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS002G002082P01.l.lo = N3.frac (1553015802693) (2199023255552) := rfl
  have hInt97 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (1553015802693 : Int) * 2199023255552 = (1553015802693 : Int) * 2199023255552 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G002082P01LogValue.lo) = q11EdgeS002G002082P01.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS002G002082P01.l.hi = N3.frac (776507901347) (1099511627776) := rfl
  have hInt102 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (776507901347 : Int) * 1099511627776 = (776507901347 : Int) * 1099511627776 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G002082P01LogValue.hi) = q11EdgeS002G002082P01.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS002G002082P01.a.lo = N3.frac (1648625672409) (1099511627776) := rfl
  have hInt107 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (1648625672409 : Int) * 1099511627776 = (1648625672409 : Int) * 1099511627776 := rfl
  have hBridge110 : q11EdgeS002G002082P01AtanValue.lo = q11EdgeS002G002082P01.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS002G002082P01.a.hi = N3.frac (1648625672411) (1099511627776) := rfl
  have hInt112 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (1648625672411 : Int) * 1099511627776 = (1648625672411 : Int) * 1099511627776 := rfl
  have hBridge115 : q11EdgeS002G002082P01AtanValue.hi = q11EdgeS002G002082P01.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS002G002082P01_exact : edge (q11EdgeS002G002082X - pinnedEdge 1) q11EdgeS002G002082Y = q11EdgeS002G002082P01 := by
  rw [q11EdgeS002G002082P01U_exact]
  exact q11EdgeS002G002082P01AtU_exact

end Li2Lean.P0.Q11Data
end
