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
def q11EdgeS002G002082E2U : Rat := ((79553538321098716169 : Rat) / 200802930740815405000)
def q11EdgeS002G002082E2LogArgument : Rat := ((7170895278988535012207897369380022036561 : Rat) / 40321816994100708375080764285314025000000)
def q11EdgeS002G002082E2AtanArgument : Rat := ((79553538321098716169 : Rat) / 29019473110000000000)
theorem q11EdgeS002G002082E2U_exact : q11EdgeS002G002082X - 2 = q11EdgeS002G002082E2U := by
  have hBridge1 : q11EdgeS002G002082X = N3.frac (481159399802729526169) (200802930740815405000) := rfl
  have hBridge2 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt3 : (200802930740815405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (200802930740815405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((481159399802729526169 : Int) * 1 - (2 : Int) * 200802930740815405000) * (200802930740815405000 : Int) = (79553538321098716169 : Int) * 200802930740815405000 * 1 := rfl
  have hBridge7 : (q11EdgeS002G002082X - (2 : Rat)) = N3.frac (79553538321098716169) (200802930740815405000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS002G002082E2U = N3.frac (79553538321098716169) (200802930740815405000) := rfl
  have hInt9 : (200802930740815405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (200802930740815405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (79553538321098716169 : Int) * 200802930740815405000 = (79553538321098716169 : Int) * 200802930740815405000 := rfl
  have hBridge12 : (q11EdgeS002G002082X - (2 : Rat)) = q11EdgeS002G002082E2U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS002G002082E2LogArgument_exact : q11EdgeS002G002082E2U ^ 2 + q11EdgeS002G002082Y ^ 2 = q11EdgeS002G002082E2LogArgument := by
  have hBridge1 : q11EdgeS002G002082E2U = N3.frac (79553538321098716169) (200802930740815405000) := rfl
  have hInt2 : (200802930740815405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (200802930740815405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (40321816994100708375080764285314025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (79553538321098716169 : Int) * (79553538321098716169 : Int) * (40321816994100708375080764285314025000000 : Int) = (6328765459406521940107897369380022036561 : Int) * 200802930740815405000 * 200802930740815405000 := rfl
  have hBridge6 : (q11EdgeS002G002082E2U * q11EdgeS002G002082E2U) = N3.frac (6328765459406521940107897369380022036561) (40321816994100708375080764285314025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G002082E2U ^ 2) = (q11EdgeS002G002082E2U * q11EdgeS002G002082E2U) := pow_two q11EdgeS002G002082E2U
  have hBridge8 : (q11EdgeS002G002082E2U ^ 2) = N3.frac (6328765459406521940107897369380022036561) (40321816994100708375080764285314025000000) := hBridge7.trans hBridge6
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
  have hInt20 : ((6328765459406521940107897369380022036561 : Int) * 1612872679764028335003230571412561 + (33685192783280522884000000000000 : Int) * 40321816994100708375080764285314025000000) * (40321816994100708375080764285314025000000 : Int) = (7170895278988535012207897369380022036561 : Int) * 40321816994100708375080764285314025000000 * 1612872679764028335003230571412561 := rfl
  have hBridge21 : ((q11EdgeS002G002082E2U ^ 2) + (q11EdgeS002G002082Y ^ 2)) = N3.frac (7170895278988535012207897369380022036561) (40321816994100708375080764285314025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS002G002082E2LogArgument = N3.frac (7170895278988535012207897369380022036561) (40321816994100708375080764285314025000000) := rfl
  have hInt23 : (40321816994100708375080764285314025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (40321816994100708375080764285314025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (7170895278988535012207897369380022036561 : Int) * 40321816994100708375080764285314025000000 = (7170895278988535012207897369380022036561 : Int) * 40321816994100708375080764285314025000000 := rfl
  have hBridge26 : ((q11EdgeS002G002082E2U ^ 2) + (q11EdgeS002G002082Y ^ 2)) = q11EdgeS002G002082E2LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS002G002082E2AtanArgument_exact : q11EdgeS002G002082E2U / q11EdgeS002G002082Y = q11EdgeS002G002082E2AtanArgument := by
  have hBridge1 : q11EdgeS002G002082E2U = N3.frac (79553538321098716169) (200802930740815405000) := rfl
  have hBridge2 : q11EdgeS002G002082Y = N3.frac (5803894622000000) (40160586148163081) := rfl
  have hInt3 : (200802930740815405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (40160586148163081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (29019473110000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5803894622000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (79553538321098716169 : Int) * 40160586148163081 * (29019473110000000000 : Int) = (79553538321098716169 : Int) * 200802930740815405000 * (5803894622000000 : Int) := rfl
  have hBridge8 : (q11EdgeS002G002082E2U / q11EdgeS002G002082Y) = N3.frac (79553538321098716169) (29019473110000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS002G002082E2AtanArgument = N3.frac (79553538321098716169) (29019473110000000000) := rfl
  have hInt10 : (29019473110000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (29019473110000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (79553538321098716169 : Int) * 29019473110000000000 = (79553538321098716169 : Int) * 29019473110000000000 := rfl
  have hBridge13 : (q11EdgeS002G002082E2U / q11EdgeS002G002082Y) = q11EdgeS002G002082E2AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS002G002082E2LogK : Int := -2
def q11EdgeS002G002082E2LogDown : Rat := ((97769437597 : Rat) / 137438953472)
def q11EdgeS002G002082E2LogUp : Rat := ((782155500777 : Rat) / 1099511627776)
def q11EdgeS002G002082E2LogY : Rat := ((-39669515875 : Rat) / 235208391069)
theorem q11EdgeS002G002082E2LogK_exact : logRed q11EdgeS002G002082E2LogArgument = q11EdgeS002G002082E2LogK := by
  have hBridge1 : q11EdgeS002G002082E2LogArgument = N3.frac (7170895278988535012207897369380022036561) (40321816994100708375080764285314025000000) := rfl
  have hInt2 : (40321816994100708375080764285314025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (-19847438400088888807064209817266927458959 : Int) * 7170895278988535012207897369380022036561 + (3529699624995468401738629231154239414157 : Int) * 40321816994100708375080764285314025000000 = 1 := rfl
  have hBridge4 : q11EdgeS002G002082E2LogArgument.num = (7170895278988535012207897369380022036561 : Int) ∧ q11EdgeS002G002082E2LogArgument.den = (40321816994100708375080764285314025000000 : Nat) := N3.canonical hInt2 (-19847438400088888807064209817266927458959) (3529699624995468401738629231154239414157) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 132 ≤ 7170895278988535012207897369380022036561 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (7170895278988535012207897369380022036561 : Nat) < 2 ^ (132 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 7170895278988535012207897369380022036561 = 132 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 134 ≤ 40321816994100708375080764285314025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (40321816994100708375080764285314025000000 : Nat) < 2 ^ (134 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 40321816994100708375080764285314025000000 = 134 := N3.log2 hInt8 hInt9
  have hInt11 : (-2 : Int) < 0 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1 rfl
  have hInt12 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge13 : ((2 : Rat) ^ 2) = 4 := by exact_mod_cast hInt12
  have hBridge14 : ((1 : Rat) / 4) = N3.frac (1) (4) := by simp only [N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge15 : pow2z (-2 : Int) = ((1 : Rat) / 4) := by rw [root129_pow2z_neg _ hInt11]; change 1 / (2 : Rat) ^ 2 = ((1 : Rat) / 4); rw [hBridge13]
  have hBridge16 : pow2z (-2 : Int) = ((1 : Rat) / 4) := hBridge15
  have hBridge17 : pow2z (-2 : Int) = N3.frac (1) (4) := hBridge16.trans hBridge14
  have hInt18 : (40321816994100708375080764285314025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (10080454248525177093770191071328506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (7170895278988535012207897369380022036561 : Int) * 4 * (10080454248525177093770191071328506250000 : Int) = (7170895278988535012207897369380022036561 : Int) * 40321816994100708375080764285314025000000 * (1 : Int) := rfl
  have hBridge23 : (q11EdgeS002G002082E2LogArgument / pow2z (-2 : Int)) = N3.frac (7170895278988535012207897369380022036561) (10080454248525177093770191071328506250000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge17).trans (N3.div hInt18 hInt21 hInt19 hInt20 hInt22)
  have hBridge24 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hBridge25 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (4 : Int) * 1 * (3 : Int) = (4 : Int) * 1 * (3 : Int) := rfl
  have hBridge31 : ((4 : Rat) / (3 : Rat)) = N3.frac (4) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge24 hBridge25).trans (N3.div hInt26 hInt29 hInt27 hInt28 hInt30)
  have hBridge32 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge33 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt34 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (2 : Int) * 1 * (3 : Int) = (2 : Int) * 1 * (3 : Int) := rfl
  have hBridge39 : ((2 : Rat) / (3 : Rat)) = N3.frac (2) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge33).trans (N3.div hInt34 hInt37 hInt35 hInt36 hInt38)
  have hInt40 : 0 < (10080454248525177093770191071328506250000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 10080454248525177093770191071328506249999 rfl
  have hInt41 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt42 : (7170895278988535012207897369380022036561 : Int) * 3 ≤ (4 : Int) * 10080454248525177093770191071328506250000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 18809131157135103338457072177173958890317 rfl
  have hBridge43 : (q11EdgeS002G002082E2LogArgument / pow2z (-2 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge23, hBridge31] using N3.le hInt40 hInt41 hInt42
  have hInt44 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt45 : 0 < (10080454248525177093770191071328506250000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 10080454248525177093770191071328506249999 rfl
  have hInt46 : (2 : Int) * 10080454248525177093770191071328506250000 ≤ (7170895278988535012207897369380022036561 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1351777339915250849083309965483053609683 rfl
  have hBridge47 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS002G002082E2LogArgument / pow2z (-2 : Int)) := by simpa only [hBridge39, hBridge23] using N3.le hInt44 hInt45 hInt46
  have hInt48 : (132 : Int) - 134 = -2 := rfl
  have he : (Nat.log2 q11EdgeS002G002082E2LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS002G002082E2LogArgument.den : Int) = -2 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 7170895278988535012207897369380022036561 : Int) - (Nat.log2 40321816994100708375080764285314025000000 : Int)) = -2
    rw [hBridge7, hBridge10]
    exact hInt48
  exact root129_logRed_middle q11EdgeS002G002082E2LogArgument (-2) he hBridge43 hBridge47
theorem q11EdgeS002G002082E2LogDown_exact : rdn (q11EdgeS002G002082E2LogArgument / pow2z q11EdgeS002G002082E2LogK) = q11EdgeS002G002082E2LogDown := by
  have hInt1 : (-2 : Int) < 0 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1 rfl
  have hInt2 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge3 : ((2 : Rat) ^ 2) = 4 := by exact_mod_cast hInt2
  have hBridge4 : ((1 : Rat) / 4) = N3.frac (1) (4) := by simp only [N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : pow2z (-2 : Int) = ((1 : Rat) / 4) := by rw [root129_pow2z_neg _ hInt1]; change 1 / (2 : Rat) ^ 2 = ((1 : Rat) / 4); rw [hBridge3]
  have hBridge6 : pow2z (-2 : Int) = ((1 : Rat) / 4) := hBridge5
  have hBridge7 : pow2z (-2 : Int) = N3.frac (1) (4) := hBridge6.trans hBridge4
  have hBridge8 : pow2z q11EdgeS002G002082E2LogK = pow2z (-2 : Int) := by simp only [q11EdgeS002G002082E2LogK]
  have hBridge9 : pow2z q11EdgeS002G002082E2LogK = N3.frac (1) (4) := hBridge8.trans hBridge7
  have hBridge10 : q11EdgeS002G002082E2LogArgument = N3.frac (7170895278988535012207897369380022036561) (40321816994100708375080764285314025000000) := rfl
  have hInt11 : (40321816994100708375080764285314025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (10080454248525177093770191071328506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7170895278988535012207897369380022036561 : Int) * 4 * (10080454248525177093770191071328506250000 : Int) = (7170895278988535012207897369380022036561 : Int) * 40321816994100708375080764285314025000000 * (1 : Int) := rfl
  have hBridge16 : (q11EdgeS002G002082E2LogArgument / pow2z q11EdgeS002G002082E2LogK) = N3.frac (7170895278988535012207897369380022036561) (10080454248525177093770191071328506250000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge9).trans (N3.div hInt11 hInt14 hInt12 hInt13 hInt15)
  have hInt17 : 0 < (10080454248525177093770191071328506250000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt18 : (782155500776 : Int) * 10080454248525177093770191071328506250000 ≤ (7170895278988535012207897369380022036561 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 7151132892365161073224627781139845118336 rfl
  have hInt19 : (7170895278988535012207897369380022036561 : Int) * 1099511627776 < ((782155500776 : Int)+1) * 10080454248525177093770191071328506250000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2929321356160016020545563290188661131663 rfl
  have hBridge20 : (rdn (q11EdgeS002G002082E2LogArgument / pow2z q11EdgeS002G002082E2LogK)) = N3.frac (782155500776) 1099511627776 := root129_rdn_cert (782155500776 : Int) hInt17 hBridge16 hInt18 hInt19
  have hBridge21 : q11EdgeS002G002082E2LogDown = N3.frac (97769437597) (137438953472) := rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (782155500776 : Int) * 137438953472 = (97769437597 : Int) * 1099511627776 := rfl
  have hBridge25 : (rdn (q11EdgeS002G002082E2LogArgument / pow2z q11EdgeS002G002082E2LogK)) = q11EdgeS002G002082E2LogDown := by simpa only [hBridge20, hBridge21] using N3.eq hInt22 hInt23 hInt24
  exact hBridge25
theorem q11EdgeS002G002082E2LogUp_exact : rup (q11EdgeS002G002082E2LogArgument / pow2z q11EdgeS002G002082E2LogK) = q11EdgeS002G002082E2LogUp := by
  have hBridge1 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge2 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) * 1 * (4 : Int) = (1 : Int) * 1 * (4 : Int) := rfl
  have hBridge8 : ((1 : Rat) / (4 : Rat)) = N3.frac (1) (4) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hInt9 : (-2 : Int) < 0 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1 rfl
  have hInt10 : (-(-2 : Int)).toNat = 2 := by decide +kernel
  have hInt11 : (2 : Nat) ^ 2 = 4 := rfl
  have hBridge12 : (2 : Rat) ^ 2 = 4 := by exact_mod_cast hInt11
  have hBridge13 : pow2z (-2 : Int) = ((1 : Rat) / (4 : Rat)) := by rw [root129_pow2z_neg _ hInt9, hInt10, hBridge12]
  have hBridge14 : pow2z (-2 : Int) = N3.frac (1) (4) := hBridge13.trans hBridge8
  have hBridge15 : pow2z q11EdgeS002G002082E2LogK = pow2z (-2 : Int) := by simp only [q11EdgeS002G002082E2LogK]
  have hBridge16 : pow2z q11EdgeS002G002082E2LogK = N3.frac (1) (4) := hBridge15.trans hBridge14
  have hBridge17 : q11EdgeS002G002082E2LogArgument = N3.frac (7170895278988535012207897369380022036561) (40321816994100708375080764285314025000000) := rfl
  have hInt18 : (40321816994100708375080764285314025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (10080454248525177093770191071328506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (7170895278988535012207897369380022036561 : Int) * 4 * (10080454248525177093770191071328506250000 : Int) = (7170895278988535012207897369380022036561 : Int) * 40321816994100708375080764285314025000000 * (1 : Int) := rfl
  have hBridge23 : (q11EdgeS002G002082E2LogArgument / pow2z q11EdgeS002G002082E2LogK) = N3.frac (7170895278988535012207897369380022036561) (10080454248525177093770191071328506250000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge17 hBridge16).trans (N3.div hInt18 hInt21 hInt19 hInt20 hInt22)
  have hInt24 : 0 < (10080454248525177093770191071328506250000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt25 : ((782155500777 : Int)-1) * 10080454248525177093770191071328506250000 < (7170895278988535012207897369380022036561 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7151132892365161073224627781139845118335 rfl
  have hInt26 : (7170895278988535012207897369380022036561 : Int) * 1099511627776 ≤ (782155500777 : Int) * 10080454248525177093770191071328506250000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2929321356160016020545563290188661131664 rfl
  have hBridge27 : (rup (q11EdgeS002G002082E2LogArgument / pow2z q11EdgeS002G002082E2LogK)) = N3.frac (782155500777) 1099511627776 := root129_rup_cert (782155500777 : Int) hInt24 hBridge23 hInt25 hInt26
  have hBridge28 : q11EdgeS002G002082E2LogUp = N3.frac (782155500777) (1099511627776) := rfl
  have hInt29 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (782155500777 : Int) * 1099511627776 = (782155500777 : Int) * 1099511627776 := rfl
  have hBridge32 : (rup (q11EdgeS002G002082E2LogArgument / pow2z q11EdgeS002G002082E2LogK)) = q11EdgeS002G002082E2LogUp := by simpa only [hBridge27, hBridge28] using N3.eq hInt29 hInt30 hInt31
  exact hBridge32
theorem q11EdgeS002G002082E2LogY_exact : logCoordinate q11EdgeS002G002082E2LogDown = q11EdgeS002G002082E2LogY := by
  have hBridge1 : q11EdgeS002G002082E2LogDown = N3.frac (97769437597) (137438953472) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((97769437597 : Int) * 1 - (1 : Int) * 137438953472) * (137438953472 : Int) = (-39669515875 : Int) * 137438953472 * 1 := rfl
  have hBridge7 : (q11EdgeS002G002082E2LogDown - (1 : Rat)) = N3.frac (-39669515875) (137438953472) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((97769437597 : Int) * 1 + (1 : Int) * 137438953472) * (137438953472 : Int) = (235208391069 : Int) * 137438953472 * 1 := rfl
  have hBridge13 : (q11EdgeS002G002082E2LogDown + (1 : Rat)) = N3.frac (235208391069) (137438953472) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (235208391069 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (235208391069 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-39669515875 : Int) * 137438953472 * (235208391069 : Int) = (-39669515875 : Int) * 137438953472 * (235208391069 : Int) := rfl
  have hBridge19 : ((q11EdgeS002G002082E2LogDown - (1 : Rat)) / (q11EdgeS002G002082E2LogDown + (1 : Rat))) = N3.frac (-39669515875) (235208391069) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS002G002082E2LogDown = ((q11EdgeS002G002082E2LogDown - (1 : Rat)) / (q11EdgeS002G002082E2LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS002G002082E2LogDown = N3.frac (-39669515875) (235208391069) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS002G002082E2LogY = N3.frac (-39669515875) (235208391069) := rfl
  have hInt23 : (235208391069 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (235208391069 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-39669515875 : Int) * 235208391069 = (-39669515875 : Int) * 235208391069 := rfl
  have hBridge26 : logCoordinate q11EdgeS002G002082E2LogDown = q11EdgeS002G002082E2LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS002G002082E2LogH0 : Rat := ((1220884034201934935900163273462503352231587793096949544851973444609225891671421520826313897478992258543183446917244 : Rat) / 1209218817264051810678092261937732200096278643904784306491508752098270452639609728323563417772651188589559108682869)
def q11EdgeS002G002082E2LogH1 : Rat := ((7412744290378943139714516588893382625425830635451224010541683835696118103024178773003604943 : Rat) / 21857438974740253688159730612026802075857706951250752536684719684367922088902273118245914829)
def q11EdgeS002G002082E2LogH2 : Rat := ((403296940576386890724035968895685163418426459677016994820197932020064 : Rat) / 1975439150109465321903141738640252674737787185296244398023168682365945)
def q11EdgeS002G002082E2LogH3 : Rat := ((1043307427816364075145644725750605898876435207 : Rat) / 7141476803929323968650278649470160162537733949)
def q11EdgeS002G002082E2LogH4 : Rat := ((2096686511547999736468 : Rat) / 18440995743089212987587)
def q11EdgeS002G002082E2LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS002G002082E2LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS002G002082E2LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS002G002082E2LogP1 : Rat := ((1573670489756877015625 : Rat) / 55322987229267638962761)
def q11EdgeS002G002082E2LogP2 : Rat := ((2476438810331649168155771598031406494140625 : Rat) / 3060632915969710272278690849772925783944743121)
def q11EdgeS002G002082E2LogP3 : Rat := ((3897098675507544214769880357724649087229201050822025299072265625 : Rat) / 169323355723668456163126434740593086406096044453963805544843029917081)
def q11EdgeS002G002082E2LogP4 : Rat := ((6132749181316833842760328992459804547746320289368828396060711953811705112457275390625 : Rat) / 9367473846317251580639884548011486603939017264821751087150594150443395180958117050676820641)
def q11EdgeS002G002082E2LogP5 : Rat := ((9650926407718948475200143241847536255452515691590703403578811505356198568158206764281727373600006103515625 : Rat) / 518236635970307918862039540830456657184119418816336131353503750899258765416975597852955750473993366538382475149801)
def q11EdgeS002G002082E2LogP6 : Rat := ((15187378086642655399024833473940886384025265136951603123513487152767975916593038342972815338379048956572660245001316070556640625 : Rat) / 28670398793523967334118024884454398509799901837073791171694316843961069139643448396803647570045858649288539529755777755635221597735560561)
theorem q11EdgeS002G002082E2LogH6_exact : hsum (q11EdgeS002G002082E2LogY ^ 2) 6 0 = q11EdgeS002G002082E2LogH6 := by
  have hBridge1 : q11EdgeS002G002082E2LogY = N3.frac (-39669515875) (235208391069) := rfl
  have hInt2 : (235208391069 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (235208391069 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (55322987229267638962761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-39669515875 : Int) * (-39669515875 : Int) * (55322987229267638962761 : Int) = (1573670489756877015625 : Int) * 235208391069 * 235208391069 := rfl
  have hBridge6 : (q11EdgeS002G002082E2LogY * q11EdgeS002G002082E2LogY) = N3.frac (1573670489756877015625) (55322987229267638962761) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G002082E2LogY ^ 2) = (q11EdgeS002G002082E2LogY * q11EdgeS002G002082E2LogY) := pow_two q11EdgeS002G002082E2LogY
  have hBridge8 : (q11EdgeS002G002082E2LogY ^ 2) = N3.frac (1573670489756877015625) (55322987229267638962761) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G002082E2LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS002G002082E2LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS002G002082E2LogH5_exact : hsum (q11EdgeS002G002082E2LogY ^ 2) 5 1 = q11EdgeS002G002082E2LogH5 := by
  have hBridge1 : q11EdgeS002G002082E2LogY = N3.frac (-39669515875) (235208391069) := rfl
  have hInt2 : (235208391069 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (235208391069 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (55322987229267638962761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-39669515875 : Int) * (-39669515875 : Int) * (55322987229267638962761 : Int) = (1573670489756877015625 : Int) * 235208391069 * 235208391069 := rfl
  have hBridge6 : (q11EdgeS002G002082E2LogY * q11EdgeS002G002082E2LogY) = N3.frac (1573670489756877015625) (55322987229267638962761) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G002082E2LogY ^ 2) = (q11EdgeS002G002082E2LogY * q11EdgeS002G002082E2LogY) := pow_two q11EdgeS002G002082E2LogY
  have hBridge8 : (q11EdgeS002G002082E2LogY ^ 2) = N3.frac (1573670489756877015625) (55322987229267638962761) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G002082E2LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G002082E2LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (55322987229267638962761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1573670489756877015625 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 55322987229267638962761 * 1 := rfl
  have hBridge23 : ((q11EdgeS002G002082E2LogY ^ 2) * q11EdgeS002G002082E2LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS002G002082E2LogY ^ 2) * q11EdgeS002G002082E2LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS002G002082E2LogY ^ 2) * q11EdgeS002G002082E2LogH6)) = q11EdgeS002G002082E2LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G002082E2LogY ^ 2) 5 0 q11EdgeS002G002082E2LogH6 q11EdgeS002G002082E2LogH5 q11EdgeS002G002082E2LogH6_exact hBridge32
theorem q11EdgeS002G002082E2LogH4_exact : hsum (q11EdgeS002G002082E2LogY ^ 2) 4 2 = q11EdgeS002G002082E2LogH4 := by
  have hBridge1 : q11EdgeS002G002082E2LogY = N3.frac (-39669515875) (235208391069) := rfl
  have hInt2 : (235208391069 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (235208391069 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (55322987229267638962761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-39669515875 : Int) * (-39669515875 : Int) * (55322987229267638962761 : Int) = (1573670489756877015625 : Int) * 235208391069 * 235208391069 := rfl
  have hBridge6 : (q11EdgeS002G002082E2LogY * q11EdgeS002G002082E2LogY) = N3.frac (1573670489756877015625) (55322987229267638962761) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G002082E2LogY ^ 2) = (q11EdgeS002G002082E2LogY * q11EdgeS002G002082E2LogY) := pow_two q11EdgeS002G002082E2LogY
  have hBridge8 : (q11EdgeS002G002082E2LogY ^ 2) = N3.frac (1573670489756877015625) (55322987229267638962761) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G002082E2LogH4 = N3.frac (2096686511547999736468) (18440995743089212987587) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G002082E2LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (55322987229267638962761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (55322987229267638962761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1573670489756877015625 : Int) * (1 : Int) * (55322987229267638962761 : Int) = (143060953614261546875 : Int) * 55322987229267638962761 * 11 := rfl
  have hBridge23 : ((q11EdgeS002G002082E2LogY ^ 2) * q11EdgeS002G002082E2LogH5) = N3.frac (143060953614261546875) (55322987229267638962761) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (55322987229267638962761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (18440995743089212987587 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 55322987229267638962761 + (143060953614261546875 : Int) * 9) * (18440995743089212987587 : Int) = (2096686511547999736468 : Int) * 9 * 55322987229267638962761 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS002G002082E2LogY ^ 2) * q11EdgeS002G002082E2LogH5)) = N3.frac (2096686511547999736468) (18440995743089212987587) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (18440995743089212987587 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (18440995743089212987587 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (2096686511547999736468 : Int) * 18440995743089212987587 = (2096686511547999736468 : Int) * 18440995743089212987587 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS002G002082E2LogY ^ 2) * q11EdgeS002G002082E2LogH5)) = q11EdgeS002G002082E2LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G002082E2LogY ^ 2) 4 1 q11EdgeS002G002082E2LogH5 q11EdgeS002G002082E2LogH4 q11EdgeS002G002082E2LogH5_exact hBridge32
theorem q11EdgeS002G002082E2LogH3_exact : hsum (q11EdgeS002G002082E2LogY ^ 2) 3 3 = q11EdgeS002G002082E2LogH3 := by
  have hBridge1 : q11EdgeS002G002082E2LogY = N3.frac (-39669515875) (235208391069) := rfl
  have hInt2 : (235208391069 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (235208391069 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (55322987229267638962761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-39669515875 : Int) * (-39669515875 : Int) * (55322987229267638962761 : Int) = (1573670489756877015625 : Int) * 235208391069 * 235208391069 := rfl
  have hBridge6 : (q11EdgeS002G002082E2LogY * q11EdgeS002G002082E2LogY) = N3.frac (1573670489756877015625) (55322987229267638962761) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G002082E2LogY ^ 2) = (q11EdgeS002G002082E2LogY * q11EdgeS002G002082E2LogY) := pow_two q11EdgeS002G002082E2LogY
  have hBridge8 : (q11EdgeS002G002082E2LogY ^ 2) = N3.frac (1573670489756877015625) (55322987229267638962761) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G002082E2LogH3 = N3.frac (1043307427816364075145644725750605898876435207) (7141476803929323968650278649470160162537733949) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G002082E2LogH4 = N3.frac (2096686511547999736468) (18440995743089212987587) := rfl
  have hInt19 : (55322987229267638962761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (18440995743089212987587 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1020210971989903424092896949924308594648247707 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1573670489756877015625 : Int) * (2096686511547999736468 : Int) * (1020210971989903424092896949924308594648247707 : Int) = (3299493689494378721821110832328186318312500 : Int) * 55322987229267638962761 * 18440995743089212987587 := rfl
  have hBridge23 : ((q11EdgeS002G002082E2LogY ^ 2) * q11EdgeS002G002082E2LogH4) = N3.frac (3299493689494378721821110832328186318312500) (1020210971989903424092896949924308594648247707) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1020210971989903424092896949924308594648247707 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (7141476803929323968650278649470160162537733949 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1020210971989903424092896949924308594648247707 + (3299493689494378721821110832328186318312500 : Int) * 7) * (7141476803929323968650278649470160162537733949 : Int) = (1043307427816364075145644725750605898876435207 : Int) * 7 * 1020210971989903424092896949924308594648247707 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS002G002082E2LogY ^ 2) * q11EdgeS002G002082E2LogH4)) = N3.frac (1043307427816364075145644725750605898876435207) (7141476803929323968650278649470160162537733949) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (7141476803929323968650278649470160162537733949 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (7141476803929323968650278649470160162537733949 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1043307427816364075145644725750605898876435207 : Int) * 7141476803929323968650278649470160162537733949 = (1043307427816364075145644725750605898876435207 : Int) * 7141476803929323968650278649470160162537733949 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS002G002082E2LogY ^ 2) * q11EdgeS002G002082E2LogH4)) = q11EdgeS002G002082E2LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G002082E2LogY ^ 2) 3 2 q11EdgeS002G002082E2LogH4 q11EdgeS002G002082E2LogH3 q11EdgeS002G002082E2LogH4_exact hBridge32
theorem q11EdgeS002G002082E2LogH2_exact : hsum (q11EdgeS002G002082E2LogY ^ 2) 2 4 = q11EdgeS002G002082E2LogH2 := by
  have hBridge1 : q11EdgeS002G002082E2LogY = N3.frac (-39669515875) (235208391069) := rfl
  have hInt2 : (235208391069 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (235208391069 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (55322987229267638962761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-39669515875 : Int) * (-39669515875 : Int) * (55322987229267638962761 : Int) = (1573670489756877015625 : Int) * 235208391069 * 235208391069 := rfl
  have hBridge6 : (q11EdgeS002G002082E2LogY * q11EdgeS002G002082E2LogY) = N3.frac (1573670489756877015625) (55322987229267638962761) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G002082E2LogY ^ 2) = (q11EdgeS002G002082E2LogY * q11EdgeS002G002082E2LogY) := pow_two q11EdgeS002G002082E2LogY
  have hBridge8 : (q11EdgeS002G002082E2LogY ^ 2) = N3.frac (1573670489756877015625) (55322987229267638962761) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G002082E2LogH2 = N3.frac (403296940576386890724035968895685163418426459677016994820197932020064) (1975439150109465321903141738640252674737787185296244398023168682365945) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G002082E2LogH3 = N3.frac (1043307427816364075145644725750605898876435207) (7141476803929323968650278649470160162537733949) := rfl
  have hInt19 : (55322987229267638962761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (7141476803929323968650278649470160162537733949 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (395087830021893064380628347728050534947557437059248879604633736473189 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1573670489756877015625 : Int) * (1043307427816364075145644725750605898876435207 : Int) * (395087830021893064380628347728050534947557437059248879604633736473189 : Int) = (1641822110898765268681524233526925694173804523553623043112839109375 : Int) * 55322987229267638962761 * 7141476803929323968650278649470160162537733949 := rfl
  have hBridge23 : ((q11EdgeS002G002082E2LogY ^ 2) * q11EdgeS002G002082E2LogH3) = N3.frac (1641822110898765268681524233526925694173804523553623043112839109375) (395087830021893064380628347728050534947557437059248879604633736473189) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (395087830021893064380628347728050534947557437059248879604633736473189 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1975439150109465321903141738640252674737787185296244398023168682365945 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 395087830021893064380628347728050534947557437059248879604633736473189 + (1641822110898765268681524233526925694173804523553623043112839109375 : Int) * 5) * (1975439150109465321903141738640252674737787185296244398023168682365945 : Int) = (403296940576386890724035968895685163418426459677016994820197932020064 : Int) * 5 * 395087830021893064380628347728050534947557437059248879604633736473189 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS002G002082E2LogY ^ 2) * q11EdgeS002G002082E2LogH3)) = N3.frac (403296940576386890724035968895685163418426459677016994820197932020064) (1975439150109465321903141738640252674737787185296244398023168682365945) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1975439150109465321903141738640252674737787185296244398023168682365945 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1975439150109465321903141738640252674737787185296244398023168682365945 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (403296940576386890724035968895685163418426459677016994820197932020064 : Int) * 1975439150109465321903141738640252674737787185296244398023168682365945 = (403296940576386890724035968895685163418426459677016994820197932020064 : Int) * 1975439150109465321903141738640252674737787185296244398023168682365945 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS002G002082E2LogY ^ 2) * q11EdgeS002G002082E2LogH3)) = q11EdgeS002G002082E2LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G002082E2LogY ^ 2) 2 3 q11EdgeS002G002082E2LogH3 q11EdgeS002G002082E2LogH2 q11EdgeS002G002082E2LogH3_exact hBridge32
theorem q11EdgeS002G002082E2LogH1_exact : hsum (q11EdgeS002G002082E2LogY ^ 2) 1 5 = q11EdgeS002G002082E2LogH1 := by
  have hBridge1 : q11EdgeS002G002082E2LogY = N3.frac (-39669515875) (235208391069) := rfl
  have hInt2 : (235208391069 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (235208391069 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (55322987229267638962761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-39669515875 : Int) * (-39669515875 : Int) * (55322987229267638962761 : Int) = (1573670489756877015625 : Int) * 235208391069 * 235208391069 := rfl
  have hBridge6 : (q11EdgeS002G002082E2LogY * q11EdgeS002G002082E2LogY) = N3.frac (1573670489756877015625) (55322987229267638962761) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G002082E2LogY ^ 2) = (q11EdgeS002G002082E2LogY * q11EdgeS002G002082E2LogY) := pow_two q11EdgeS002G002082E2LogY
  have hBridge8 : (q11EdgeS002G002082E2LogY ^ 2) = N3.frac (1573670489756877015625) (55322987229267638962761) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G002082E2LogH1 = N3.frac (7412744290378943139714516588893382625425830635451224010541683835696118103024178773003604943) (21857438974740253688159730612026802075857706951250752536684719684367922088902273118245914829) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G002082E2LogH2 = N3.frac (403296940576386890724035968895685163418426459677016994820197932020064) (1975439150109465321903141738640252674737787185296244398023168682365945) := rfl
  have hInt19 : (55322987229267638962761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1975439150109465321903141738640252674737787185296244398023168682365945 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (21857438974740253688159730612026802075857706951250752536684719684367922088902273118245914829 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1573670489756877015625 : Int) * (403296940576386890724035968895685163418426459677016994820197932020064 : Int) * (21857438974740253688159730612026802075857706951250752536684719684367922088902273118245914829 : Int) = (126931298798858576994606384884448600139928318367639831646777274240144073390087733588300000 : Int) * 55322987229267638962761 * 1975439150109465321903141738640252674737787185296244398023168682365945 := rfl
  have hBridge23 : ((q11EdgeS002G002082E2LogY ^ 2) * q11EdgeS002G002082E2LogH2) = N3.frac (126931298798858576994606384884448600139928318367639831646777274240144073390087733588300000) (21857438974740253688159730612026802075857706951250752536684719684367922088902273118245914829) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (21857438974740253688159730612026802075857706951250752536684719684367922088902273118245914829 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (21857438974740253688159730612026802075857706951250752536684719684367922088902273118245914829 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 21857438974740253688159730612026802075857706951250752536684719684367922088902273118245914829 + (126931298798858576994606384884448600139928318367639831646777274240144073390087733588300000 : Int) * 3) * (21857438974740253688159730612026802075857706951250752536684719684367922088902273118245914829 : Int) = (7412744290378943139714516588893382625425830635451224010541683835696118103024178773003604943 : Int) * 3 * 21857438974740253688159730612026802075857706951250752536684719684367922088902273118245914829 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS002G002082E2LogY ^ 2) * q11EdgeS002G002082E2LogH2)) = N3.frac (7412744290378943139714516588893382625425830635451224010541683835696118103024178773003604943) (21857438974740253688159730612026802075857706951250752536684719684367922088902273118245914829) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (21857438974740253688159730612026802075857706951250752536684719684367922088902273118245914829 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (21857438974740253688159730612026802075857706951250752536684719684367922088902273118245914829 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (7412744290378943139714516588893382625425830635451224010541683835696118103024178773003604943 : Int) * 21857438974740253688159730612026802075857706951250752536684719684367922088902273118245914829 = (7412744290378943139714516588893382625425830635451224010541683835696118103024178773003604943 : Int) * 21857438974740253688159730612026802075857706951250752536684719684367922088902273118245914829 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS002G002082E2LogY ^ 2) * q11EdgeS002G002082E2LogH2)) = q11EdgeS002G002082E2LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G002082E2LogY ^ 2) 1 4 q11EdgeS002G002082E2LogH2 q11EdgeS002G002082E2LogH1 q11EdgeS002G002082E2LogH2_exact hBridge32
theorem q11EdgeS002G002082E2LogH0_exact : hsum (q11EdgeS002G002082E2LogY ^ 2) 0 6 = q11EdgeS002G002082E2LogH0 := by
  have hBridge1 : q11EdgeS002G002082E2LogY = N3.frac (-39669515875) (235208391069) := rfl
  have hInt2 : (235208391069 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (235208391069 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (55322987229267638962761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-39669515875 : Int) * (-39669515875 : Int) * (55322987229267638962761 : Int) = (1573670489756877015625 : Int) * 235208391069 * 235208391069 := rfl
  have hBridge6 : (q11EdgeS002G002082E2LogY * q11EdgeS002G002082E2LogY) = N3.frac (1573670489756877015625) (55322987229267638962761) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G002082E2LogY ^ 2) = (q11EdgeS002G002082E2LogY * q11EdgeS002G002082E2LogY) := pow_two q11EdgeS002G002082E2LogY
  have hBridge8 : (q11EdgeS002G002082E2LogY ^ 2) = N3.frac (1573670489756877015625) (55322987229267638962761) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G002082E2LogH0 = N3.frac (1220884034201934935900163273462503352231587793096949544851973444609225891671421520826313897478992258543183446917244) (1209218817264051810678092261937732200096278643904784306491508752098270452639609728323563417772651188589559108682869) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G002082E2LogH1 = N3.frac (7412744290378943139714516588893382625425830635451224010541683835696118103024178773003604943) (21857438974740253688159730612026802075857706951250752536684719684367922088902273118245914829) := rfl
  have hInt19 : (55322987229267638962761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (21857438974740253688159730612026802075857706951250752536684719684367922088902273118245914829 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1209218817264051810678092261937732200096278643904784306491508752098270452639609728323563417772651188589559108682869 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1573670489756877015625 : Int) * (7412744290378943139714516588893382625425830635451224010541683835696118103024178773003604943 : Int) * (1209218817264051810678092261937732200096278643904784306491508752098270452639609728323563417772651188589559108682869 : Int) = (11665216937883125222071011524771152135309149192165238360464692510955439031811792502750479706341069953624338234375 : Int) * 55322987229267638962761 * 21857438974740253688159730612026802075857706951250752536684719684367922088902273118245914829 := rfl
  have hBridge23 : ((q11EdgeS002G002082E2LogY ^ 2) * q11EdgeS002G002082E2LogH1) = N3.frac (11665216937883125222071011524771152135309149192165238360464692510955439031811792502750479706341069953624338234375) (1209218817264051810678092261937732200096278643904784306491508752098270452639609728323563417772651188589559108682869) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1209218817264051810678092261937732200096278643904784306491508752098270452639609728323563417772651188589559108682869 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1209218817264051810678092261937732200096278643904784306491508752098270452639609728323563417772651188589559108682869 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1209218817264051810678092261937732200096278643904784306491508752098270452639609728323563417772651188589559108682869 + (11665216937883125222071011524771152135309149192165238360464692510955439031811792502750479706341069953624338234375 : Int) * 1) * (1209218817264051810678092261937732200096278643904784306491508752098270452639609728323563417772651188589559108682869 : Int) = (1220884034201934935900163273462503352231587793096949544851973444609225891671421520826313897478992258543183446917244 : Int) * 1 * 1209218817264051810678092261937732200096278643904784306491508752098270452639609728323563417772651188589559108682869 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS002G002082E2LogY ^ 2) * q11EdgeS002G002082E2LogH1)) = N3.frac (1220884034201934935900163273462503352231587793096949544851973444609225891671421520826313897478992258543183446917244) (1209218817264051810678092261937732200096278643904784306491508752098270452639609728323563417772651188589559108682869) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1209218817264051810678092261937732200096278643904784306491508752098270452639609728323563417772651188589559108682869 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1209218817264051810678092261937732200096278643904784306491508752098270452639609728323563417772651188589559108682869 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1220884034201934935900163273462503352231587793096949544851973444609225891671421520826313897478992258543183446917244 : Int) * 1209218817264051810678092261937732200096278643904784306491508752098270452639609728323563417772651188589559108682869 = (1220884034201934935900163273462503352231587793096949544851973444609225891671421520826313897478992258543183446917244 : Int) * 1209218817264051810678092261937732200096278643904784306491508752098270452639609728323563417772651188589559108682869 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS002G002082E2LogY ^ 2) * q11EdgeS002G002082E2LogH1)) = q11EdgeS002G002082E2LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G002082E2LogY ^ 2) 0 5 q11EdgeS002G002082E2LogH1 q11EdgeS002G002082E2LogH0 q11EdgeS002G002082E2LogH1_exact hBridge32
theorem q11EdgeS002G002082E2LogP0_exact : (q11EdgeS002G002082E2LogY ^ 2) ^ (0 : Nat) = q11EdgeS002G002082E2LogP0 := by
  have hBridge1 : q11EdgeS002G002082E2LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS002G002082E2LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS002G002082E2LogP1_exact : (q11EdgeS002G002082E2LogY ^ 2) ^ (1 : Nat) = q11EdgeS002G002082E2LogP1 := by
  have hBridge1 : q11EdgeS002G002082E2LogP1 = N3.frac (1573670489756877015625) (55322987229267638962761) := rfl
  have hBridge2 : q11EdgeS002G002082E2LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS002G002082E2LogY = N3.frac (-39669515875) (235208391069) := rfl
  have hInt4 : (235208391069 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (235208391069 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (55322987229267638962761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-39669515875 : Int) * (-39669515875 : Int) * (55322987229267638962761 : Int) = (1573670489756877015625 : Int) * 235208391069 * 235208391069 := rfl
  have hBridge8 : (q11EdgeS002G002082E2LogY * q11EdgeS002G002082E2LogY) = N3.frac (1573670489756877015625) (55322987229267638962761) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G002082E2LogY ^ 2) = (q11EdgeS002G002082E2LogY * q11EdgeS002G002082E2LogY) := pow_two q11EdgeS002G002082E2LogY
  have hBridge10 : (q11EdgeS002G002082E2LogY ^ 2) = N3.frac (1573670489756877015625) (55322987229267638962761) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (55322987229267638962761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (55322987229267638962761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (1573670489756877015625 : Int) * (55322987229267638962761 : Int) = (1573670489756877015625 : Int) * 1 * 55322987229267638962761 := rfl
  have hBridge15 : (q11EdgeS002G002082E2LogP0 * (q11EdgeS002G002082E2LogY ^ 2)) = N3.frac (1573670489756877015625) (55322987229267638962761) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (55322987229267638962761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (55322987229267638962761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1573670489756877015625 : Int) * 55322987229267638962761 = (1573670489756877015625 : Int) * 55322987229267638962761 := rfl
  have hBridge19 : (q11EdgeS002G002082E2LogP0 * (q11EdgeS002G002082E2LogY ^ 2)) = q11EdgeS002G002082E2LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G002082E2LogY ^ 2) 0 q11EdgeS002G002082E2LogP0 q11EdgeS002G002082E2LogP1 q11EdgeS002G002082E2LogP0_exact hBridge19
theorem q11EdgeS002G002082E2LogP2_exact : (q11EdgeS002G002082E2LogY ^ 2) ^ (2 : Nat) = q11EdgeS002G002082E2LogP2 := by
  have hBridge1 : q11EdgeS002G002082E2LogP2 = N3.frac (2476438810331649168155771598031406494140625) (3060632915969710272278690849772925783944743121) := rfl
  have hBridge2 : q11EdgeS002G002082E2LogP1 = N3.frac (1573670489756877015625) (55322987229267638962761) := rfl
  have hBridge3 : q11EdgeS002G002082E2LogY = N3.frac (-39669515875) (235208391069) := rfl
  have hInt4 : (235208391069 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (235208391069 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (55322987229267638962761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-39669515875 : Int) * (-39669515875 : Int) * (55322987229267638962761 : Int) = (1573670489756877015625 : Int) * 235208391069 * 235208391069 := rfl
  have hBridge8 : (q11EdgeS002G002082E2LogY * q11EdgeS002G002082E2LogY) = N3.frac (1573670489756877015625) (55322987229267638962761) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G002082E2LogY ^ 2) = (q11EdgeS002G002082E2LogY * q11EdgeS002G002082E2LogY) := pow_two q11EdgeS002G002082E2LogY
  have hBridge10 : (q11EdgeS002G002082E2LogY ^ 2) = N3.frac (1573670489756877015625) (55322987229267638962761) := hBridge9.trans hBridge8
  have hInt11 : (55322987229267638962761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (55322987229267638962761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (3060632915969710272278690849772925783944743121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1573670489756877015625 : Int) * (1573670489756877015625 : Int) * (3060632915969710272278690849772925783944743121 : Int) = (2476438810331649168155771598031406494140625 : Int) * 55322987229267638962761 * 55322987229267638962761 := rfl
  have hBridge15 : (q11EdgeS002G002082E2LogP1 * (q11EdgeS002G002082E2LogY ^ 2)) = N3.frac (2476438810331649168155771598031406494140625) (3060632915969710272278690849772925783944743121) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (3060632915969710272278690849772925783944743121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (3060632915969710272278690849772925783944743121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (2476438810331649168155771598031406494140625 : Int) * 3060632915969710272278690849772925783944743121 = (2476438810331649168155771598031406494140625 : Int) * 3060632915969710272278690849772925783944743121 := rfl
  have hBridge19 : (q11EdgeS002G002082E2LogP1 * (q11EdgeS002G002082E2LogY ^ 2)) = q11EdgeS002G002082E2LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G002082E2LogY ^ 2) 1 q11EdgeS002G002082E2LogP1 q11EdgeS002G002082E2LogP2 q11EdgeS002G002082E2LogP1_exact hBridge19
theorem q11EdgeS002G002082E2LogP3_exact : (q11EdgeS002G002082E2LogY ^ 2) ^ (3 : Nat) = q11EdgeS002G002082E2LogP3 := by
  have hBridge1 : q11EdgeS002G002082E2LogP3 = N3.frac (3897098675507544214769880357724649087229201050822025299072265625) (169323355723668456163126434740593086406096044453963805544843029917081) := rfl
  have hBridge2 : q11EdgeS002G002082E2LogP2 = N3.frac (2476438810331649168155771598031406494140625) (3060632915969710272278690849772925783944743121) := rfl
  have hBridge3 : q11EdgeS002G002082E2LogY = N3.frac (-39669515875) (235208391069) := rfl
  have hInt4 : (235208391069 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (235208391069 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (55322987229267638962761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-39669515875 : Int) * (-39669515875 : Int) * (55322987229267638962761 : Int) = (1573670489756877015625 : Int) * 235208391069 * 235208391069 := rfl
  have hBridge8 : (q11EdgeS002G002082E2LogY * q11EdgeS002G002082E2LogY) = N3.frac (1573670489756877015625) (55322987229267638962761) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G002082E2LogY ^ 2) = (q11EdgeS002G002082E2LogY * q11EdgeS002G002082E2LogY) := pow_two q11EdgeS002G002082E2LogY
  have hBridge10 : (q11EdgeS002G002082E2LogY ^ 2) = N3.frac (1573670489756877015625) (55322987229267638962761) := hBridge9.trans hBridge8
  have hInt11 : (3060632915969710272278690849772925783944743121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (55322987229267638962761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (169323355723668456163126434740593086406096044453963805544843029917081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (2476438810331649168155771598031406494140625 : Int) * (1573670489756877015625 : Int) * (169323355723668456163126434740593086406096044453963805544843029917081 : Int) = (3897098675507544214769880357724649087229201050822025299072265625 : Int) * 3060632915969710272278690849772925783944743121 * 55322987229267638962761 := rfl
  have hBridge15 : (q11EdgeS002G002082E2LogP2 * (q11EdgeS002G002082E2LogY ^ 2)) = N3.frac (3897098675507544214769880357724649087229201050822025299072265625) (169323355723668456163126434740593086406096044453963805544843029917081) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (169323355723668456163126434740593086406096044453963805544843029917081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (169323355723668456163126434740593086406096044453963805544843029917081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (3897098675507544214769880357724649087229201050822025299072265625 : Int) * 169323355723668456163126434740593086406096044453963805544843029917081 = (3897098675507544214769880357724649087229201050822025299072265625 : Int) * 169323355723668456163126434740593086406096044453963805544843029917081 := rfl
  have hBridge19 : (q11EdgeS002G002082E2LogP2 * (q11EdgeS002G002082E2LogY ^ 2)) = q11EdgeS002G002082E2LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G002082E2LogY ^ 2) 2 q11EdgeS002G002082E2LogP2 q11EdgeS002G002082E2LogP3 q11EdgeS002G002082E2LogP2_exact hBridge19
theorem q11EdgeS002G002082E2LogP4_exact : (q11EdgeS002G002082E2LogY ^ 2) ^ (4 : Nat) = q11EdgeS002G002082E2LogP4 := by
  have hBridge1 : q11EdgeS002G002082E2LogP4 = N3.frac (6132749181316833842760328992459804547746320289368828396060711953811705112457275390625) (9367473846317251580639884548011486603939017264821751087150594150443395180958117050676820641) := rfl
  have hBridge2 : q11EdgeS002G002082E2LogP3 = N3.frac (3897098675507544214769880357724649087229201050822025299072265625) (169323355723668456163126434740593086406096044453963805544843029917081) := rfl
  have hBridge3 : q11EdgeS002G002082E2LogY = N3.frac (-39669515875) (235208391069) := rfl
  have hInt4 : (235208391069 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (235208391069 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (55322987229267638962761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-39669515875 : Int) * (-39669515875 : Int) * (55322987229267638962761 : Int) = (1573670489756877015625 : Int) * 235208391069 * 235208391069 := rfl
  have hBridge8 : (q11EdgeS002G002082E2LogY * q11EdgeS002G002082E2LogY) = N3.frac (1573670489756877015625) (55322987229267638962761) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G002082E2LogY ^ 2) = (q11EdgeS002G002082E2LogY * q11EdgeS002G002082E2LogY) := pow_two q11EdgeS002G002082E2LogY
  have hBridge10 : (q11EdgeS002G002082E2LogY ^ 2) = N3.frac (1573670489756877015625) (55322987229267638962761) := hBridge9.trans hBridge8
  have hInt11 : (169323355723668456163126434740593086406096044453963805544843029917081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (55322987229267638962761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (9367473846317251580639884548011486603939017264821751087150594150443395180958117050676820641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3897098675507544214769880357724649087229201050822025299072265625 : Int) * (1573670489756877015625 : Int) * (9367473846317251580639884548011486603939017264821751087150594150443395180958117050676820641 : Int) = (6132749181316833842760328992459804547746320289368828396060711953811705112457275390625 : Int) * 169323355723668456163126434740593086406096044453963805544843029917081 * 55322987229267638962761 := rfl
  have hBridge15 : (q11EdgeS002G002082E2LogP3 * (q11EdgeS002G002082E2LogY ^ 2)) = N3.frac (6132749181316833842760328992459804547746320289368828396060711953811705112457275390625) (9367473846317251580639884548011486603939017264821751087150594150443395180958117050676820641) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (9367473846317251580639884548011486603939017264821751087150594150443395180958117050676820641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (9367473846317251580639884548011486603939017264821751087150594150443395180958117050676820641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (6132749181316833842760328992459804547746320289368828396060711953811705112457275390625 : Int) * 9367473846317251580639884548011486603939017264821751087150594150443395180958117050676820641 = (6132749181316833842760328992459804547746320289368828396060711953811705112457275390625 : Int) * 9367473846317251580639884548011486603939017264821751087150594150443395180958117050676820641 := rfl
  have hBridge19 : (q11EdgeS002G002082E2LogP3 * (q11EdgeS002G002082E2LogY ^ 2)) = q11EdgeS002G002082E2LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G002082E2LogY ^ 2) 3 q11EdgeS002G002082E2LogP3 q11EdgeS002G002082E2LogP4 q11EdgeS002G002082E2LogP3_exact hBridge19
theorem q11EdgeS002G002082E2LogP5_exact : (q11EdgeS002G002082E2LogY ^ 2) ^ (5 : Nat) = q11EdgeS002G002082E2LogP5 := by
  have hBridge1 : q11EdgeS002G002082E2LogP5 = N3.frac (9650926407718948475200143241847536255452515691590703403578811505356198568158206764281727373600006103515625) (518236635970307918862039540830456657184119418816336131353503750899258765416975597852955750473993366538382475149801) := rfl
  have hBridge2 : q11EdgeS002G002082E2LogP4 = N3.frac (6132749181316833842760328992459804547746320289368828396060711953811705112457275390625) (9367473846317251580639884548011486603939017264821751087150594150443395180958117050676820641) := rfl
  have hBridge3 : q11EdgeS002G002082E2LogY = N3.frac (-39669515875) (235208391069) := rfl
  have hInt4 : (235208391069 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (235208391069 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (55322987229267638962761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-39669515875 : Int) * (-39669515875 : Int) * (55322987229267638962761 : Int) = (1573670489756877015625 : Int) * 235208391069 * 235208391069 := rfl
  have hBridge8 : (q11EdgeS002G002082E2LogY * q11EdgeS002G002082E2LogY) = N3.frac (1573670489756877015625) (55322987229267638962761) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G002082E2LogY ^ 2) = (q11EdgeS002G002082E2LogY * q11EdgeS002G002082E2LogY) := pow_two q11EdgeS002G002082E2LogY
  have hBridge10 : (q11EdgeS002G002082E2LogY ^ 2) = N3.frac (1573670489756877015625) (55322987229267638962761) := hBridge9.trans hBridge8
  have hInt11 : (9367473846317251580639884548011486603939017264821751087150594150443395180958117050676820641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (55322987229267638962761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (518236635970307918862039540830456657184119418816336131353503750899258765416975597852955750473993366538382475149801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (6132749181316833842760328992459804547746320289368828396060711953811705112457275390625 : Int) * (1573670489756877015625 : Int) * (518236635970307918862039540830456657184119418816336131353503750899258765416975597852955750473993366538382475149801 : Int) = (9650926407718948475200143241847536255452515691590703403578811505356198568158206764281727373600006103515625 : Int) * 9367473846317251580639884548011486603939017264821751087150594150443395180958117050676820641 * 55322987229267638962761 := rfl
  have hBridge15 : (q11EdgeS002G002082E2LogP4 * (q11EdgeS002G002082E2LogY ^ 2)) = N3.frac (9650926407718948475200143241847536255452515691590703403578811505356198568158206764281727373600006103515625) (518236635970307918862039540830456657184119418816336131353503750899258765416975597852955750473993366538382475149801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (518236635970307918862039540830456657184119418816336131353503750899258765416975597852955750473993366538382475149801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (518236635970307918862039540830456657184119418816336131353503750899258765416975597852955750473993366538382475149801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (9650926407718948475200143241847536255452515691590703403578811505356198568158206764281727373600006103515625 : Int) * 518236635970307918862039540830456657184119418816336131353503750899258765416975597852955750473993366538382475149801 = (9650926407718948475200143241847536255452515691590703403578811505356198568158206764281727373600006103515625 : Int) * 518236635970307918862039540830456657184119418816336131353503750899258765416975597852955750473993366538382475149801 := rfl
  have hBridge19 : (q11EdgeS002G002082E2LogP4 * (q11EdgeS002G002082E2LogY ^ 2)) = q11EdgeS002G002082E2LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G002082E2LogY ^ 2) 4 q11EdgeS002G002082E2LogP4 q11EdgeS002G002082E2LogP5 q11EdgeS002G002082E2LogP4_exact hBridge19
theorem q11EdgeS002G002082E2LogP6_exact : (q11EdgeS002G002082E2LogY ^ 2) ^ (6 : Nat) = q11EdgeS002G002082E2LogP6 := by
  have hBridge1 : q11EdgeS002G002082E2LogP6 = N3.frac (15187378086642655399024833473940886384025265136951603123513487152767975916593038342972815338379048956572660245001316070556640625) (28670398793523967334118024884454398509799901837073791171694316843961069139643448396803647570045858649288539529755777755635221597735560561) := rfl
  have hBridge2 : q11EdgeS002G002082E2LogP5 = N3.frac (9650926407718948475200143241847536255452515691590703403578811505356198568158206764281727373600006103515625) (518236635970307918862039540830456657184119418816336131353503750899258765416975597852955750473993366538382475149801) := rfl
  have hBridge3 : q11EdgeS002G002082E2LogY = N3.frac (-39669515875) (235208391069) := rfl
  have hInt4 : (235208391069 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (235208391069 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (55322987229267638962761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-39669515875 : Int) * (-39669515875 : Int) * (55322987229267638962761 : Int) = (1573670489756877015625 : Int) * 235208391069 * 235208391069 := rfl
  have hBridge8 : (q11EdgeS002G002082E2LogY * q11EdgeS002G002082E2LogY) = N3.frac (1573670489756877015625) (55322987229267638962761) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G002082E2LogY ^ 2) = (q11EdgeS002G002082E2LogY * q11EdgeS002G002082E2LogY) := pow_two q11EdgeS002G002082E2LogY
  have hBridge10 : (q11EdgeS002G002082E2LogY ^ 2) = N3.frac (1573670489756877015625) (55322987229267638962761) := hBridge9.trans hBridge8
  have hInt11 : (518236635970307918862039540830456657184119418816336131353503750899258765416975597852955750473993366538382475149801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (55322987229267638962761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (28670398793523967334118024884454398509799901837073791171694316843961069139643448396803647570045858649288539529755777755635221597735560561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9650926407718948475200143241847536255452515691590703403578811505356198568158206764281727373600006103515625 : Int) * (1573670489756877015625 : Int) * (28670398793523967334118024884454398509799901837073791171694316843961069139643448396803647570045858649288539529755777755635221597735560561 : Int) = (15187378086642655399024833473940886384025265136951603123513487152767975916593038342972815338379048956572660245001316070556640625 : Int) * 518236635970307918862039540830456657184119418816336131353503750899258765416975597852955750473993366538382475149801 * 55322987229267638962761 := rfl
  have hBridge15 : (q11EdgeS002G002082E2LogP5 * (q11EdgeS002G002082E2LogY ^ 2)) = N3.frac (15187378086642655399024833473940886384025265136951603123513487152767975916593038342972815338379048956572660245001316070556640625) (28670398793523967334118024884454398509799901837073791171694316843961069139643448396803647570045858649288539529755777755635221597735560561) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (28670398793523967334118024884454398509799901837073791171694316843961069139643448396803647570045858649288539529755777755635221597735560561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (28670398793523967334118024884454398509799901837073791171694316843961069139643448396803647570045858649288539529755777755635221597735560561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (15187378086642655399024833473940886384025265136951603123513487152767975916593038342972815338379048956572660245001316070556640625 : Int) * 28670398793523967334118024884454398509799901837073791171694316843961069139643448396803647570045858649288539529755777755635221597735560561 = (15187378086642655399024833473940886384025265136951603123513487152767975916593038342972815338379048956572660245001316070556640625 : Int) * 28670398793523967334118024884454398509799901837073791171694316843961069139643448396803647570045858649288539529755777755635221597735560561 := rfl
  have hBridge19 : (q11EdgeS002G002082E2LogP5 * (q11EdgeS002G002082E2LogY ^ 2)) = q11EdgeS002G002082E2LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G002082E2LogY ^ 2) 5 q11EdgeS002G002082E2LogP5 q11EdgeS002G002082E2LogP6 q11EdgeS002G002082E2LogP5_exact hBridge19
def q11EdgeS002G002082E2LogPositive : QI := ⟨((-474676260483 : Rat) / 274877906944), ((-949352520763 : Rat) / 549755813888)⟩
theorem q11EdgeS002G002082E2LogPositive_exact : logPos q11EdgeS002G002082E2LogArgument q11EdgeS002G002082E2LogK = q11EdgeS002G002082E2LogPositive := by
  refine q11LogPos082_exact q11EdgeS002G002082E2LogArgument q11EdgeS002G002082E2LogK q11EdgeS002G002082E2LogDown q11EdgeS002G002082E2LogUp q11EdgeS002G002082E2LogY q11EdgeS002G002082E2LogH0 q11EdgeS002G002082E2LogP6 q11EdgeS002G002082E2LogPositive
    q11EdgeS002G002082E2LogDown_exact q11EdgeS002G002082E2LogUp_exact q11EdgeS002G002082E2LogY_exact q11EdgeS002G002082E2LogH0_exact q11EdgeS002G002082E2LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G002082E2LogDown = N3.frac (97769437597) (137438953472) := rfl
  have hBridge5 : q11EdgeS002G002082E2LogUp = N3.frac (782155500777) (1099511627776) := rfl
  have hBridge6 : q11EdgeS002G002082E2LogY = N3.frac (-39669515875) (235208391069) := rfl
  have hBridge7 : q11EdgeS002G002082E2LogH0 = N3.frac (1220884034201934935900163273462503352231587793096949544851973444609225891671421520826313897478992258543183446917244) (1209218817264051810678092261937732200096278643904784306491508752098270452639609728323563417772651188589559108682869) := rfl
  have hBridge8 : q11EdgeS002G002082E2LogP6 = N3.frac (15187378086642655399024833473940886384025265136951603123513487152767975916593038342972815338379048956572660245001316070556640625) (28670398793523967334118024884454398509799901837073791171694316843961069139643448396803647570045858649288539529755777755635221597735560561) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (137438953472 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 137438953471 rfl
  have hInt11 : (0 : Int) * 137438953472 < (97769437597 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 97769437596 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS002G002082E2LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (235208391069 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 235208391068 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-39669515875 : Int) * 1 < (0 : Int) * 235208391069 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 39669515874 rfl
  have hBridge16 : q11EdgeS002G002082E2LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS002G002082E2LogY) = N3.frac (39669515875) (235208391069) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-39669515875) (235208391069))
  have hInt18 : (235208391069 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1209218817264051810678092261937732200096278643904784306491508752098270452639609728323563417772651188589559108682869 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (284418412459036746921450274816712899047239266727149500361348745891366170942984968299065550135091965698700689365371325252896961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-39669515875 : Int) * (1220884034201934935900163273462503352231587793096949544851973444609225891671421520826313897478992258543183446917244 : Int) * (284418412459036746921450274816712899047239266727149500361348745891366170942984968299065550135091965698700689365371325252896961 : Int) = (-48431878576307700895408634391712742948591688634715655383579385086004119681120486304236102273776005879280920120520830669248500 : Int) * 235208391069 * 1209218817264051810678092261937732200096278643904784306491508752098270452639609728323563417772651188589559108682869 := rfl
  have hBridge22 : (q11EdgeS002G002082E2LogY * q11EdgeS002G002082E2LogH0) = N3.frac (-48431878576307700895408634391712742948591688634715655383579385086004119681120486304236102273776005879280920120520830669248500) (284418412459036746921450274816712899047239266727149500361348745891366170942984968299065550135091965698700689365371325252896961) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (284418412459036746921450274816712899047239266727149500361348745891366170942984968299065550135091965698700689365371325252896961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (284418412459036746921450274816712899047239266727149500361348745891366170942984968299065550135091965698700689365371325252896961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-48431878576307700895408634391712742948591688634715655383579385086004119681120486304236102273776005879280920120520830669248500 : Int) * (284418412459036746921450274816712899047239266727149500361348745891366170942984968299065550135091965698700689365371325252896961 : Int) = (-96863757152615401790817268783425485897183377269431310767158770172008239362240972608472204547552011758561840241041661338497000 : Int) * 1 * 284418412459036746921450274816712899047239266727149500361348745891366170942984968299065550135091965698700689365371325252896961 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS002G002082E2LogY * q11EdgeS002G002082E2LogH0)) = N3.frac (-96863757152615401790817268783425485897183377269431310767158770172008239362240972608472204547552011758561840241041661338497000) (284418412459036746921450274816712899047239266727149500361348745891366170942984968299065550135091965698700689365371325252896961) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (235208391069 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (28670398793523967334118024884454398509799901837073791171694316843961069139643448396803647570045858649288539529755777755635221597735560561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (6743518371531371093347613783224623703390186140232263796522316599559189001208603581739113427260997891445754924334662336409700320070660733279621029709 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (39669515875 : Int) * (15187378086642655399024833473940886384025265136951603123513487152767975916593038342972815338379048956572660245001316070556640625 : Int) * (6743518371531371093347613783224623703390186140232263796522316599559189001208603581739113427260997891445754924334662336409700320070660733279621029709 : Int) = (602475936107697943803770091013729391222661601751385669214917864383337770814905210461043792759271179350161331180061097256839275360107421875 : Int) * 235208391069 * 28670398793523967334118024884454398509799901837073791171694316843961069139643448396803647570045858649288539529755777755635221597735560561 := rfl
  have hBridge32 : ((-q11EdgeS002G002082E2LogY) * q11EdgeS002G002082E2LogP6) = N3.frac (602475936107697943803770091013729391222661601751385669214917864383337770814905210461043792759271179350161331180061097256839275360107421875) (6743518371531371093347613783224623703390186140232263796522316599559189001208603581739113427260997891445754924334662336409700320070660733279621029709) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (235208391069 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (235208391069 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (55322987229267638962761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-39669515875 : Int) * (-39669515875 : Int) * (55322987229267638962761 : Int) = (1573670489756877015625 : Int) * 235208391069 * 235208391069 := rfl
  have hBridge37 : (q11EdgeS002G002082E2LogY * q11EdgeS002G002082E2LogY) = N3.frac (1573670489756877015625) (55322987229267638962761) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS002G002082E2LogY ^ 2) = (q11EdgeS002G002082E2LogY * q11EdgeS002G002082E2LogY) := pow_two q11EdgeS002G002082E2LogY
  have hBridge39 : (q11EdgeS002G002082E2LogY ^ 2) = N3.frac (1573670489756877015625) (55322987229267638962761) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (55322987229267638962761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (55322987229267638962761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 55322987229267638962761 - (1573670489756877015625 : Int) * 1) * (55322987229267638962761 : Int) = (53749316739510761947136 : Int) * 1 * 55322987229267638962761 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS002G002082E2LogY ^ 2)) = N3.frac (53749316739510761947136) (55322987229267638962761) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (6743518371531371093347613783224623703390186140232263796522316599559189001208603581739113427260997891445754924334662336409700320070660733279621029709 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (55322987229267638962761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (6551698001918391460830052090739430847597449110000621876848527614140713097924604244267577696964036681824236597299867291216430248716011685039344451584 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (53749316739510761947136 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (602475936107697943803770091013729391222661601751385669214917864383337770814905210461043792759271179350161331180061097256839275360107421875 : Int) * 55322987229267638962761 * (6551698001918391460830052090739430847597449110000621876848527614140713097924604244267577696964036681824236597299867291216430248716011685039344451584 : Int) = (602475936107697943803770091013729391222661601751385669214917864383337770814905210461043792759271179350161331180061097256839275360107421875 : Int) * 6743518371531371093347613783224623703390186140232263796522316599559189001208603581739113427260997891445754924334662336409700320070660733279621029709 * (53749316739510761947136 : Int) := rfl
  have hBridge50 : (((-q11EdgeS002G002082E2LogY) * q11EdgeS002G002082E2LogP6) / ((1 : Rat) - (q11EdgeS002G002082E2LogY ^ 2))) = N3.frac (602475936107697943803770091013729391222661601751385669214917864383337770814905210461043792759271179350161331180061097256839275360107421875) (6551698001918391460830052090739430847597449110000621876848527614140713097924604244267577696964036681824236597299867291216430248716011685039344451584) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (6551698001918391460830052090739430847597449110000621876848527614140713097924604244267577696964036681824236597299867291216430248716011685039344451584 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (3275849000959195730415026045369715423798724555000310938424263807070356548962302122133788848482018340912118298649933645608215124358005842519672225792 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (602475936107697943803770091013729391222661601751385669214917864383337770814905210461043792759271179350161331180061097256839275360107421875 : Int) * (3275849000959195730415026045369715423798724555000310938424263807070356548962302122133788848482018340912118298649933645608215124358005842519672225792 : Int) = (602475936107697943803770091013729391222661601751385669214917864383337770814905210461043792759271179350161331180061097256839275360107421875 : Int) * 1 * 6551698001918391460830052090739430847597449110000621876848527614140713097924604244267577696964036681824236597299867291216430248716011685039344451584 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS002G002082E2LogY) * q11EdgeS002G002082E2LogP6) / ((1 : Rat) - (q11EdgeS002G002082E2LogY ^ 2)))) = N3.frac (602475936107697943803770091013729391222661601751385669214917864383337770814905210461043792759271179350161331180061097256839275360107421875) (3275849000959195730415026045369715423798724555000310938424263807070356548962302122133788848482018340912118298649933645608215124358005842519672225792) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (-2 : Rat) = N3.frac (-2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (-2 : Int)
  have hBridge61 : (q11EdgeS002G002082E2LogK : Rat) = (-2 : Rat) := by simp only [q11EdgeS002G002082E2LogK, Int.cast_ofNat, Int.cast_neg]
  have hBridge62 : (q11EdgeS002G002082E2LogK : Rat) = N3.frac (-2) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (-2 : Int) * 1 < (0 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1 rfl
  have hBridge66 : (q11EdgeS002G002082E2LogK : Rat) < (0 : Rat) := by simpa only [hBridge62, hBridge1] using N3.lt hInt63 hInt64 hInt65
  have hInt67 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((782155500777 : Int) * 137438953472 - (97769437597 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 137438953472 := rfl
  have hBridge71 : (q11EdgeS002G002082E2LogUp - q11EdgeS002G002082E2LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (782155500776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (97769437597 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 137438953472 * (782155500776 : Int) = (1 : Int) * 1099511627776 * (97769437597 : Int) := rfl
  have hBridge77 : ((q11EdgeS002G002082E2LogUp - q11EdgeS002G002082E2LogDown) / q11EdgeS002G002082E2LogDown) = N3.frac (1) (782155500776) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (284418412459036746921450274816712899047239266727149500361348745891366170942984968299065550135091965698700689365371325252896961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (3275849000959195730415026045369715423798724555000310938424263807070356548962302122133788848482018340912118298649933645608215124358005842519672225792 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (22930943006714370112905182317588007966591071885002176568969846649492495842736114854936521939374128386384828090549535519257505870506040897637705580544 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-96863757152615401790817268783425485897183377269431310767158770172008239362240972608472204547552011758561840241041661338497000 : Int) * 3275849000959195730415026045369715423798724555000310938424263807070356548962302122133788848482018340912118298649933645608215124358005842519672225792 - (602475936107697943803770091013729391222661601751385669214917864383337770814905210461043792759271179350161331180061097256839275360107421875 : Int) * 284418412459036746921450274816712899047239266727149500361348745891366170942984968299065550135091965698700689365371325252896961) * (22930943006714370112905182317588007966591071885002176568969846649492495842736114854936521939374128386384828090549535519257505870506040897637705580544 : Int) = (-7809541149879796024225731143493672303788029944380444344009917238888147707544861555038769845892173006193550583944881381687769299389019957094293841125 : Int) * 284418412459036746921450274816712899047239266727149500361348745891366170942984968299065550135091965698700689365371325252896961 * 3275849000959195730415026045369715423798724555000310938424263807070356548962302122133788848482018340912118298649933645608215124358005842519672225792 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS002G002082E2LogY * q11EdgeS002G002082E2LogH0)) - ((2 : Rat) * (((-q11EdgeS002G002082E2LogY) * q11EdgeS002G002082E2LogP6) / ((1 : Rat) - (q11EdgeS002G002082E2LogY ^ 2))))) = N3.frac (-7809541149879796024225731143493672303788029944380444344009917238888147707544861555038769845892173006193550583944881381687769299389019957094293841125) (22930943006714370112905182317588007966591071885002176568969846649492495842736114854936521939374128386384828090549535519257505870506040897637705580544) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (-2 : Int) * (693147180559945309418 : Int) * (250000000000000000000 : Int) = (-346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS002G002082E2LogK : Rat) * L2.hi) = N3.frac (-346573590279972654709) (250000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (22930943006714370112905182317588007966591071885002176568969846649492495842736114854936521939374128386384828090549535519257505870506040897637705580544 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (10934325698239502960636702688974384291930709784031952175602839779611823960655267169445286721884788697426237149500625381115677771809597443407872000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-7809541149879796024225731143493672303788029944380444344009917238888147707544861555038769845892173006193550583944881381687769299389019957094293841125 : Int) * 250000000000000000000 + (-346573590279972654709 : Int) * 22930943006714370112905182317588007966591071885002176568969846649492495842736114854936521939374128386384828090549535519257505870506040897637705580544) * (10934325698239502960636702688974384291930709784031952175602839779611823960655267169445286721884788697426237149500625381115677771809597443407872000000000000000000000 : Int) = (-18882073466896780680170608069406978782149953963046886356327350236976181200016764116959282574083339234513245615291543493185575795799296209324691501667732222062392617 : Int) * 22930943006714370112905182317588007966591071885002176568969846649492495842736114854936521939374128386384828090549535519257505870506040897637705580544 * 250000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS002G002082E2LogY * q11EdgeS002G002082E2LogH0)) - ((2 : Rat) * (((-q11EdgeS002G002082E2LogY) * q11EdgeS002G002082E2LogP6) / ((1 : Rat) - (q11EdgeS002G002082E2LogY ^ 2))))) + ((q11EdgeS002G002082E2LogK : Rat) * L2.hi)) = N3.frac (-18882073466896780680170608069406978782149953963046886356327350236976181200016764116959282574083339234513245615291543493185575795799296209324691501667732222062392617) (10934325698239502960636702688974384291930709784031952175602839779611823960655267169445286721884788697426237149500625381115677771809597443407872000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (284418412459036746921450274816712899047239266727149500361348745891366170942984968299065550135091965698700689365371325252896961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (3275849000959195730415026045369715423798724555000310938424263807070356548962302122133788848482018340912118298649933645608215124358005842519672225792 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (22930943006714370112905182317588007966591071885002176568969846649492495842736114854936521939374128386384828090549535519257505870506040897637705580544 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-96863757152615401790817268783425485897183377269431310767158770172008239362240972608472204547552011758561840241041661338497000 : Int) * 3275849000959195730415026045369715423798724555000310938424263807070356548962302122133788848482018340912118298649933645608215124358005842519672225792 + (602475936107697943803770091013729391222661601751385669214917864383337770814905210461043792759271179350161331180061097256839275360107421875 : Int) * 284418412459036746921450274816712899047239266727149500361348745891366170942984968299065550135091965698700689365371325252896961) * (22930943006714370112905182317588007966591071885002176568969846649492495842736114854936521939374128386384828090549535519257505870506040897637705580544 : Int) = (-7809541141445132918717959930240891029595818467263181919490517869879297606178132763630096899437559907563754073042622745166913937793270102052789934875 : Int) * 284418412459036746921450274816712899047239266727149500361348745891366170942984968299065550135091965698700689365371325252896961 * 3275849000959195730415026045369715423798724555000310938424263807070356548962302122133788848482018340912118298649933645608215124358005842519672225792 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS002G002082E2LogY * q11EdgeS002G002082E2LogH0)) + ((2 : Rat) * (((-q11EdgeS002G002082E2LogY) * q11EdgeS002G002082E2LogP6) / ((1 : Rat) - (q11EdgeS002G002082E2LogY ^ 2))))) = N3.frac (-7809541141445132918717959930240891029595818467263181919490517869879297606178132763630096899437559907563754073042622745166913937793270102052789934875) (22930943006714370112905182317588007966591071885002176568969846649492495842736114854936521939374128386384828090549535519257505870506040897637705580544) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (22930943006714370112905182317588007966591071885002176568969846649492495842736114854936521939374128386384828090549535519257505870506040897637705580544 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (782155500776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (22930943006714370112905182317588007966591071885002176568969846649492495842736114854936521939374128386384828090549535519257505870506040897637705580544 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-7809541141445132918717959930240891029595818467263181919490517869879297606178132763630096899437559907563754073042622745166913937793270102052789934875 : Int) * 782155500776 + (1 : Int) * 22930943006714370112905182317588007966591071885002176568969846649492495842736114854936521939374128386384828090549535519257505870506040897637705580544) * (22930943006714370112905182317588007966591071885002176568969846649492495842736114854936521939374128386384828090549535519257505870506040897637705580544 : Int) = (-7809541141415815292000556687816334446926346604168080106458194796454784013072835993879036117370421908719182832051544187154507741708693189010723035931 : Int) * 22930943006714370112905182317588007966591071885002176568969846649492495842736114854936521939374128386384828090549535519257505870506040897637705580544 * 782155500776 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS002G002082E2LogY * q11EdgeS002G002082E2LogH0)) + ((2 : Rat) * (((-q11EdgeS002G002082E2LogY) * q11EdgeS002G002082E2LogP6) / ((1 : Rat) - (q11EdgeS002G002082E2LogY ^ 2))))) + ((q11EdgeS002G002082E2LogUp - q11EdgeS002G002082E2LogDown) / q11EdgeS002G002082E2LogDown)) = N3.frac (-7809541141415815292000556687816334446926346604168080106458194796454784013072835993879036117370421908719182832051544187154507741708693189010723035931) (22930943006714370112905182317588007966591071885002176568969846649492495842736114854936521939374128386384828090549535519257505870506040897637705580544) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (-2 : Int) * (693147180559945309417 : Int) * (500000000000000000000 : Int) = (-693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS002G002082E2LogK : Rat) * L2.lo) = N3.frac (-693147180559945309417) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (22930943006714370112905182317588007966591071885002176568969846649492495842736114854936521939374128386384828090549535519257505870506040897637705580544 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (10934325698239502960636702688974384291930709784031952175602839779611823960655267169445286721884788697426237149500625381115677771809597443407872000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-7809541141415815292000556687816334446926346604168080106458194796454784013072835993879036117370421908719182832051544187154507741708693189010723035931 : Int) * 500000000000000000000 + (-693147180559945309417 : Int) * 22930943006714370112905182317588007966591071885002176568969846649492495842736114854936521939374128386384828090549535519257505870506040897637705580544) * (10934325698239502960636702688974384291930709784031952175602839779611823960655267169445286721884788697426237149500625381115677771809597443407872000000000000000000000 : Int) = (-18882073462860840160708482128277882466247485422451097279767852124200679926093860457873666118906402452065315853513624939210455626225786116054348762116659108718545623 : Int) * 22930943006714370112905182317588007966591071885002176568969846649492495842736114854936521939374128386384828090549535519257505870506040897637705580544 * 500000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS002G002082E2LogY * q11EdgeS002G002082E2LogH0)) + ((2 : Rat) * (((-q11EdgeS002G002082E2LogY) * q11EdgeS002G002082E2LogP6) / ((1 : Rat) - (q11EdgeS002G002082E2LogY ^ 2))))) + ((q11EdgeS002G002082E2LogUp - q11EdgeS002G002082E2LogDown) / q11EdgeS002G002082E2LogDown)) + ((q11EdgeS002G002082E2LogK : Rat) * L2.lo)) = N3.frac (-18882073462860840160708482128277882466247485422451097279767852124200679926093860457873666118906402452065315853513624939210455626225786116054348762116659108718545623) (10934325698239502960636702688974384291930709784031952175602839779611823960655267169445286721884788697426237149500625381115677771809597443407872000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (10934325698239502960636702688974384291930709784031952175602839779611823960655267169445286721884788697426237149500625381115677771809597443407872000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (-1898705041932 : Int) * 10934325698239502960636702688974384291930709784031952175602839779611823960655267169445286721884788697426237149500625381115677771809597443407872000000000000000000000 ≤ (-18882073466896780680170608069406978782149953963046886356327350236976181200016764116959282574083339234513245615291543493185575795799296209324691501667732222062392617 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 281670426095000701937453308190474895766249351838114959605516528200016432148043912496912998378781917461404111492837783231283196005620031166629825693193849125470208 rfl
  have hInt115 : (-18882073466896780680170608069406978782149953963046886356327350236976181200016764116959282574083339234513245615291543493185575795799296209324691501667732222062392617 : Int) * 1099511627776 < ((-1898705041932 : Int)+1) * 10934325698239502960636702688974384291930709784031952175602839779611823960655267169445286721884788697426237149500625381115677771809597443407872000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 10652655272144502258699249380783909396164460432193837215997323251411807528507223256948373723506006779964833038007787597884394575803977412241242174306806150874529791 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS002G002082E2LogY * q11EdgeS002G002082E2LogH0)) - ((2 : Rat) * (((-q11EdgeS002G002082E2LogY) * q11EdgeS002G002082E2LogP6) / ((1 : Rat) - (q11EdgeS002G002082E2LogY ^ 2))))) + ((q11EdgeS002G002082E2LogK : Rat) * L2.hi))) = N3.frac (-1898705041932) 1099511627776 := root129_rdn_cert (-1898705041932 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (10934325698239502960636702688974384291930709784031952175602839779611823960655267169445286721884788697426237149500625381115677771809597443407872000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((-1898705041526 : Int)-1) * 10934325698239502960636702688974384291930709784031952175602839779611823960655267169445286721884788697426237149500625381115677771809597443407872000000000000000000000 < (-18882073462860840160708482128277882466247485422451097279767852124200679926093860457873666118906402452065315853513624939210455626225786116054348762116659108718545623 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 9443292800013403156441501927372736190935971237991139531846832730744775696417560667160494397810597793590495658076051484361015954758784240202084165974548615949975551 rfl
  have hInt119 : (-18882073462860840160708482128277882466247485422451097279767852124200679926093860457873666118906402452065315853513624939210455626225786116054348762116659108718545623 : Int) * 1099511627776 ≤ (-1898705041526 : Int) * 10934325698239502960636702688974384291930709784031952175602839779611823960655267169445286721884788697426237149500625381115677771809597443407872000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1491032898226099804195200761601648100994738546040812643756007048867048264237706502284792324074190903835741491424573896754661817050813203205787834025451384050024448 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS002G002082E2LogY * q11EdgeS002G002082E2LogH0)) + ((2 : Rat) * (((-q11EdgeS002G002082E2LogY) * q11EdgeS002G002082E2LogP6) / ((1 : Rat) - (q11EdgeS002G002082E2LogY ^ 2))))) + ((q11EdgeS002G002082E2LogUp - q11EdgeS002G002082E2LogDown) / q11EdgeS002G002082E2LogDown)) + ((q11EdgeS002G002082E2LogK : Rat) * L2.lo))) = N3.frac (-1898705041526) 1099511627776 := root129_rup_cert (-1898705041526 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS002G002082E2LogPositive.lo = N3.frac (-474676260483) (274877906944) := rfl
  have hBridge122 : q11EdgeS002G002082E2LogPositive.hi = N3.frac (-949352520763) (549755813888) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (-1898705041932 : Int) * 274877906944 = (-474676260483 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS002G002082E2LogY * q11EdgeS002G002082E2LogH0)) - ((2 : Rat) * (((-q11EdgeS002G002082E2LogY) * q11EdgeS002G002082E2LogP6) / ((1 : Rat) - (q11EdgeS002G002082E2LogY ^ 2))))) + ((q11EdgeS002G002082E2LogK : Rat) * L2.hi))) = q11EdgeS002G002082E2LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (-1898705041526 : Int) * 549755813888 = (-949352520763 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS002G002082E2LogY * q11EdgeS002G002082E2LogH0)) + ((2 : Rat) * (((-q11EdgeS002G002082E2LogY) * q11EdgeS002G002082E2LogP6) / ((1 : Rat) - (q11EdgeS002G002082E2LogY ^ 2))))) + ((q11EdgeS002G002082E2LogUp - q11EdgeS002G002082E2LogDown) / q11EdgeS002G002082E2LogDown)) + ((q11EdgeS002G002082E2LogK : Rat) * L2.lo))) = q11EdgeS002G002082E2LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_neg (not_le_of_gt hBridge66), abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS002G002082E2LogValue : QI := ⟨((-474676260483 : Rat) / 274877906944), ((-949352520763 : Rat) / 549755813888)⟩
theorem q11EdgeS002G002082E2LogValue_exact : logI q11EdgeS002G002082E2LogArgument = q11EdgeS002G002082E2LogValue := by
  refine q11LogI082_exact q11EdgeS002G002082E2LogArgument q11EdgeS002G002082E2LogK q11EdgeS002G002082E2LogPositive q11EdgeS002G002082E2LogValue q11EdgeS002G002082E2LogK_exact q11EdgeS002G002082E2LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G002082E2LogArgument = N3.frac (7170895278988535012207897369380022036561) (40321816994100708375080764285314025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (40321816994100708375080764285314025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 40321816994100708375080764285314024999999 rfl
  have hInt7 : (0 : Int) * 40321816994100708375080764285314025000000 < (7170895278988535012207897369380022036561 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7170895278988535012207897369380022036560 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS002G002082E2LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS002G002082E2LogPositive.lo = N3.frac (-474676260483) (274877906944) := rfl
  have hBridge10 : q11EdgeS002G002082E2LogPositive.hi = N3.frac (-949352520763) (549755813888) := rfl
  have hBridge11 : q11EdgeS002G002082E2LogValue.lo = N3.frac (-474676260483) (274877906944) := rfl
  have hBridge12 : q11EdgeS002G002082E2LogValue.hi = N3.frac (-949352520763) (549755813888) := rfl
  have hInt13 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (-474676260483 : Int) * 274877906944 = (-474676260483 : Int) * 274877906944 := rfl
  have hBridge16 : q11EdgeS002G002082E2LogPositive.lo = q11EdgeS002G002082E2LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (-949352520763 : Int) * 549755813888 = (-949352520763 : Int) * 549755813888 := rfl
  have hBridge20 : q11EdgeS002G002082E2LogPositive.hi = q11EdgeS002G002082E2LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS002G002082E2AtanMagnitude : Rat := ((79553538321098716169 : Rat) / 29019473110000000000)
def q11EdgeS002G002082E2AtanReduced : Rat := ((29019473110000000000 : Rat) / 79553538321098716169)
def q11EdgeS002G002082E2AtanRatio : Rat := ((36524354118901283831 : Rat) / 347233626394394864676)
def q11EdgeS002G002082E2AtanDown : Rat := ((28913495841 : Rat) / 274877906944)
def q11EdgeS002G002082E2AtanUp : Rat := ((115653983365 : Rat) / 1099511627776)
def q11EdgeS002G002082E2AtanIndex : Nat := 1
theorem q11EdgeS002G002082E2AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS002G002082E2AtanArgument = q11EdgeS002G002082E2AtanMagnitude := by
  have hBridge1 : q11EdgeS002G002082E2AtanArgument = N3.frac (79553538321098716169) (29019473110000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (29019473110000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 29019473109999999999 rfl
  have hInt5 : (0 : Int) * 29019473110000000000 ≤ (79553538321098716169 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 79553538321098716169 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS002G002082E2AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS002G002082E2AtanMagnitude = N3.frac (79553538321098716169) (29019473110000000000) := rfl
  have hInt8 : (29019473110000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (29019473110000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (79553538321098716169 : Int) * 29019473110000000000 = (79553538321098716169 : Int) * 29019473110000000000 := rfl
  have hBridge11 : q11EdgeS002G002082E2AtanArgument = q11EdgeS002G002082E2AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS002G002082E2AtanReduced_exact : q11AtanPArg082 q11EdgeS002G002082E2AtanMagnitude = q11EdgeS002G002082E2AtanReduced := by
  have hBridge1 : q11EdgeS002G002082E2AtanMagnitude = N3.frac (79553538321098716169) (29019473110000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (29019473110000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 29019473109999999999 rfl
  have hInt5 : (1 : Int) * 29019473110000000000 < (79553538321098716169 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 50534065211098716168 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS002G002082E2AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (29019473110000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (79553538321098716169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (79553538321098716169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 29019473110000000000 * (79553538321098716169 : Int) = (29019473110000000000 : Int) * 1 * (79553538321098716169 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS002G002082E2AtanMagnitude) = N3.frac (29019473110000000000) (79553538321098716169) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS002G002082E2AtanReduced = N3.frac (29019473110000000000) (79553538321098716169) := rfl
  have hInt14 : (79553538321098716169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (79553538321098716169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (29019473110000000000 : Int) * 79553538321098716169 = (29019473110000000000 : Int) * 79553538321098716169 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS002G002082E2AtanMagnitude) = q11EdgeS002G002082E2AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS002G002082E2AtanIndex_exact : atIdx q11EdgeS002G002082E2AtanReduced = q11EdgeS002G002082E2AtanIndex := by
  have hBridge1 : q11EdgeS002G002082E2AtanReduced = N3.frac (29019473110000000000) (79553538321098716169) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt11 : 0 < (79553538321098716169 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 79553538321098716168 rfl
  have hInt12 : (1 : Int) * 79553538321098716169 ≤ (29019473110000000000 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 152602246558901283831 rfl
  have hBridge13 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS002G002082E2AtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt10 hInt11 hInt12
  have hBridge14 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge15 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3 : Int) * 1 * (8 : Int) = (3 : Int) * 1 * (8 : Int) := rfl
  have hBridge21 : ((3 : Rat) / (8 : Rat)) = N3.frac (3) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge14 hBridge15).trans (N3.div hInt16 hInt19 hInt17 hInt18 hInt20)
  have hInt22 : 0 < (79553538321098716169 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 79553538321098716168 rfl
  have hInt23 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt24 : (29019473110000000000 : Int) * 8 < (3 : Int) * 79553538321098716169 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6504830083296148506 rfl
  have hBridge25 : q11EdgeS002G002082E2AtanReduced < ((3 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge21] using N3.lt hInt22 hInt23 hInt24
  simp only [atIdx, if_neg (not_lt_of_ge hBridge13), if_pos hBridge25, q11EdgeS002G002082E2AtanIndex]
theorem q11EdgeS002G002082E2AtanRatio_exact : (q11EdgeS002G002082E2AtanReduced - (q11EdgeS002G002082E2AtanIndex : Rat) / 4) / (1 + q11EdgeS002G002082E2AtanReduced * ((q11EdgeS002G002082E2AtanIndex : Rat) / 4)) = q11EdgeS002G002082E2AtanRatio := by
  have hBridge1 : q11EdgeS002G002082E2AtanReduced = N3.frac (29019473110000000000) (79553538321098716169) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (q11EdgeS002G002082E2AtanIndex : Rat) = (1 : Rat) := by simp only [q11EdgeS002G002082E2AtanIndex, Nat.cast_one]
  have hBridge4 : (q11EdgeS002G002082E2AtanIndex : Rat) = N3.frac (1) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) * 1 * (4 : Int) = (1 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS002G002082E2AtanIndex : Rat) / (4 : Rat)) = N3.frac (1) (4) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (79553538321098716169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (318214153284394864676 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((29019473110000000000 : Int) * 4 - (1 : Int) * 79553538321098716169) * (318214153284394864676 : Int) = (36524354118901283831 : Int) * 79553538321098716169 * 4 := rfl
  have hBridge16 : (q11EdgeS002G002082E2AtanReduced - ((q11EdgeS002G002082E2AtanIndex : Rat) / (4 : Rat))) = N3.frac (36524354118901283831) (318214153284394864676) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (79553538321098716169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (79553538321098716169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (29019473110000000000 : Int) * (1 : Int) * (79553538321098716169 : Int) = (7254868277500000000 : Int) * 79553538321098716169 * 4 := rfl
  have hBridge22 : (q11EdgeS002G002082E2AtanReduced * ((q11EdgeS002G002082E2AtanIndex : Rat) / (4 : Rat))) = N3.frac (7254868277500000000) (79553538321098716169) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (79553538321098716169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (79553538321098716169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 79553538321098716169 + (7254868277500000000 : Int) * 1) * (79553538321098716169 : Int) = (86808406598598716169 : Int) * 1 * 79553538321098716169 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS002G002082E2AtanReduced * ((q11EdgeS002G002082E2AtanIndex : Rat) / (4 : Rat)))) = N3.frac (86808406598598716169) (79553538321098716169) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (318214153284394864676 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (79553538321098716169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (347233626394394864676 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (86808406598598716169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (36524354118901283831 : Int) * 79553538321098716169 * (347233626394394864676 : Int) = (36524354118901283831 : Int) * 318214153284394864676 * (86808406598598716169 : Int) := rfl
  have hBridge33 : ((q11EdgeS002G002082E2AtanReduced - ((q11EdgeS002G002082E2AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS002G002082E2AtanReduced * ((q11EdgeS002G002082E2AtanIndex : Rat) / (4 : Rat))))) = N3.frac (36524354118901283831) (347233626394394864676) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS002G002082E2AtanRatio = N3.frac (36524354118901283831) (347233626394394864676) := rfl
  have hInt35 : (347233626394394864676 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (347233626394394864676 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (36524354118901283831 : Int) * 347233626394394864676 = (36524354118901283831 : Int) * 347233626394394864676 := rfl
  have hBridge38 : ((q11EdgeS002G002082E2AtanReduced - ((q11EdgeS002G002082E2AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS002G002082E2AtanReduced * ((q11EdgeS002G002082E2AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS002G002082E2AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS002G002082E2AtanDown_exact : rdn q11EdgeS002G002082E2AtanRatio = q11EdgeS002G002082E2AtanDown := by
  have hBridge1 : q11EdgeS002G002082E2AtanRatio = N3.frac (36524354118901283831) (347233626394394864676) := rfl
  have hInt2 : 0 < (347233626394394864676 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (115653983364 : Int) * 347233626394394864676 ≤ (36524354118901283831 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 301465851593864039792 rfl
  have hInt4 : (36524354118901283831 : Int) * 1099511627776 < ((115653983364 : Int)+1) * 347233626394394864676 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 45767774800530824883 rfl
  have hBridge5 : (rdn q11EdgeS002G002082E2AtanRatio) = N3.frac (115653983364) 1099511627776 := root129_rdn_cert (115653983364 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS002G002082E2AtanDown = N3.frac (28913495841) (274877906944) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (115653983364 : Int) * 274877906944 = (28913495841 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS002G002082E2AtanRatio) = q11EdgeS002G002082E2AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS002G002082E2AtanUp_exact : rup q11EdgeS002G002082E2AtanRatio = q11EdgeS002G002082E2AtanUp := by
  have hBridge1 : q11EdgeS002G002082E2AtanRatio = N3.frac (36524354118901283831) (347233626394394864676) := rfl
  have hInt2 : 0 < (347233626394394864676 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((115653983365 : Int)-1) * 347233626394394864676 < (36524354118901283831 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 301465851593864039791 rfl
  have hInt4 : (36524354118901283831 : Int) * 1099511627776 ≤ (115653983365 : Int) * 347233626394394864676 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 45767774800530824884 rfl
  have hBridge5 : (rup q11EdgeS002G002082E2AtanRatio) = N3.frac (115653983365) 1099511627776 := root129_rup_cert (115653983365 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS002G002082E2AtanUp = N3.frac (115653983365) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (115653983365 : Int) * 1099511627776 = (115653983365 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS002G002082E2AtanRatio) = q11EdgeS002G002082E2AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS002G002082E2AtanH0 : Rat := ((944637097278397611665471092321587794410804380266500197474532168770588989023863086726302941775789273188430887569274397 : Rat) / (385 * 2 ^ 380))
def q11EdgeS002G002082E2AtanH1 : Rat := ((12465492952704664742908306251484711007435659680715258313970659746751473162619469422873167761769 : Rat) / (1155 * 2 ^ 304))
def q11EdgeS002G002082E2AtanH2 : Rat := ((32954396430514835959350589528545643985999650537070887584623113172673437 : Rat) / (385 * 2 ^ 228))
def q11EdgeS002G002082E2AtanH3 : Rat := ((62263373522331666784623638637330655796292243335 : Rat) / (77 * 2 ^ 152))
def q11EdgeS002G002082E2AtanH4 : Rat := ((823612588809329838934967 : Rat) / (99 * 2 ^ 76))
def q11EdgeS002G002082E2AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS002G002082E2AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS002G002082E2AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS002G002082E2AtanP1 : Rat := ((835990241747524297281 : Rat) / (1 * 2 ^ 76))
def q11EdgeS002G002082E2AtanP2 : Rat := ((698879684297084116433390244467452863992961 : Rat) / (1 * 2 ^ 152))
def q11EdgeS002G002082E2AtanP3 : Rat := ((584256596227952810982566905493611662965589188925930039255439041 : Rat) / (1 * 2 ^ 228))
def q11EdgeS002G002082E2AtanP4 : Rat := ((488432813123191962917032934441200583253692477550240655602280544200189694580657547521 : Rat) / (1 * 2 ^ 304))
def q11EdgeS002G002082E2AtanP5 : Rat := ((408325065520280607167169492831658531147286746857796581114168026747059234642465358718853789746544388590401 : Rat) / (1 * 2 ^ 380))
def q11EdgeS002G002082E2AtanP6 : Rat := ((341355770235873082838574395126756375106332964327379532729288301328181265837084030778916639491673737960956299455754301666999681 : Rat) / (1 * 2 ^ 456))
theorem q11EdgeS002G002082E2AtanH6_exact : hsum (-q11EdgeS002G002082E2AtanDown ^ 2) 6 0 = q11EdgeS002G002082E2AtanH6 := by
  have hBridge1 : q11EdgeS002G002082E2AtanDown = N3.frac (28913495841) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (28913495841 : Int) * (28913495841 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (835990241747524297281 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS002G002082E2AtanDown * q11EdgeS002G002082E2AtanDown) = N3.frac (835990241747524297281) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G002082E2AtanDown ^ 2) = (q11EdgeS002G002082E2AtanDown * q11EdgeS002G002082E2AtanDown) := pow_two q11EdgeS002G002082E2AtanDown
  have hBridge8 : (q11EdgeS002G002082E2AtanDown ^ 2) = N3.frac (835990241747524297281) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G002082E2AtanDown ^ 2)) = N3.frac (-835990241747524297281) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (835990241747524297281) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G002082E2AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS002G002082E2AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS002G002082E2AtanH5_exact : hsum (-q11EdgeS002G002082E2AtanDown ^ 2) 5 1 = q11EdgeS002G002082E2AtanH5 := by
  have hBridge1 : q11EdgeS002G002082E2AtanDown = N3.frac (28913495841) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (28913495841 : Int) * (28913495841 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (835990241747524297281 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS002G002082E2AtanDown * q11EdgeS002G002082E2AtanDown) = N3.frac (835990241747524297281) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G002082E2AtanDown ^ 2) = (q11EdgeS002G002082E2AtanDown * q11EdgeS002G002082E2AtanDown) := pow_two q11EdgeS002G002082E2AtanDown
  have hBridge8 : (q11EdgeS002G002082E2AtanDown ^ 2) = N3.frac (835990241747524297281) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G002082E2AtanDown ^ 2)) = N3.frac (-835990241747524297281) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (835990241747524297281) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G002082E2AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G002082E2AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-835990241747524297281 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS002G002082E2AtanDown ^ 2)) * q11EdgeS002G002082E2AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS002G002082E2AtanDown ^ 2)) * q11EdgeS002G002082E2AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS002G002082E2AtanDown ^ 2)) * q11EdgeS002G002082E2AtanH6)) = q11EdgeS002G002082E2AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G002082E2AtanDown ^ 2) 5 0 q11EdgeS002G002082E2AtanH6 q11EdgeS002G002082E2AtanH5 q11EdgeS002G002082E2AtanH6_exact hBridge33
private theorem root158SharedFracBridge_354f3652edd92518 : q11EdgeS002G002082E2AtanH4 = N3.frac (823612588809329838934967) (((99 * 2 ^ 76 : Nat) : Int)) := by simp only [q11EdgeS002G002082E2AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G002082E2AtanH4_exact : hsum (-q11EdgeS002G002082E2AtanDown ^ 2) 4 2 = q11EdgeS002G002082E2AtanH4 := by
  have hBridge1 : q11EdgeS002G002082E2AtanDown = N3.frac (28913495841) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (28913495841 : Int) * (28913495841 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (835990241747524297281 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS002G002082E2AtanDown * q11EdgeS002G002082E2AtanDown) = N3.frac (835990241747524297281) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G002082E2AtanDown ^ 2) = (q11EdgeS002G002082E2AtanDown * q11EdgeS002G002082E2AtanDown) := pow_two q11EdgeS002G002082E2AtanDown
  have hBridge8 : (q11EdgeS002G002082E2AtanDown ^ 2) = N3.frac (835990241747524297281) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G002082E2AtanDown ^ 2)) = N3.frac (-835990241747524297281) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (835990241747524297281) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G002082E2AtanH4 = N3.frac (823612588809329838934967) (((99 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_354f3652edd92518
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G002082E2AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-835990241747524297281 : Int) * (1 : Int) * (((11 * 2 ^ 76 : Nat) : Int) : Int) = (-835990241747524297281 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS002G002082E2AtanDown ^ 2)) * q11EdgeS002G002082E2AtanH5) = N3.frac (-835990241747524297281) (((11 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 76 : Nat) : Int) + (-835990241747524297281 : Int) * 9) * (((99 * 2 ^ 76 : Nat) : Int) : Int) = (823612588809329838934967 : Int) * 9 * ((11 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS002G002082E2AtanDown ^ 2)) * q11EdgeS002G002082E2AtanH5)) = N3.frac (823612588809329838934967) (((99 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (823612588809329838934967 : Int) * ((99 * 2 ^ 76 : Nat) : Int) = (823612588809329838934967 : Int) * ((99 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS002G002082E2AtanDown ^ 2)) * q11EdgeS002G002082E2AtanH5)) = q11EdgeS002G002082E2AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G002082E2AtanDown ^ 2) 4 1 q11EdgeS002G002082E2AtanH5 q11EdgeS002G002082E2AtanH4 q11EdgeS002G002082E2AtanH5_exact hBridge33
private theorem root158SharedFracBridge_7b7c8a563fb3fdfd : q11EdgeS002G002082E2AtanH3 = N3.frac (62263373522331666784623638637330655796292243335) (((77 * 2 ^ 152 : Nat) : Int)) := by simp only [q11EdgeS002G002082E2AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G002082E2AtanH3_exact : hsum (-q11EdgeS002G002082E2AtanDown ^ 2) 3 3 = q11EdgeS002G002082E2AtanH3 := by
  have hBridge1 : q11EdgeS002G002082E2AtanDown = N3.frac (28913495841) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (28913495841 : Int) * (28913495841 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (835990241747524297281 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS002G002082E2AtanDown * q11EdgeS002G002082E2AtanDown) = N3.frac (835990241747524297281) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G002082E2AtanDown ^ 2) = (q11EdgeS002G002082E2AtanDown * q11EdgeS002G002082E2AtanDown) := pow_two q11EdgeS002G002082E2AtanDown
  have hBridge8 : (q11EdgeS002G002082E2AtanDown ^ 2) = N3.frac (835990241747524297281) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G002082E2AtanDown ^ 2)) = N3.frac (-835990241747524297281) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (835990241747524297281) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G002082E2AtanH3 = N3.frac (62263373522331666784623638637330655796292243335) (((77 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_7b7c8a563fb3fdfd
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G002082E2AtanH4 = N3.frac (823612588809329838934967) (((99 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_354f3652edd92518
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((11 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-835990241747524297281 : Int) * (823612588809329838934967 : Int) * (((11 * 2 ^ 152 : Nat) : Int) : Int) = (-76503565247223997420134859778161457792658303 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((99 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G002082E2AtanDown ^ 2)) * q11EdgeS002G002082E2AtanH4) = N3.frac (-76503565247223997420134859778161457792658303) (((11 * 2 ^ 152 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((77 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 152 : Nat) : Int) + (-76503565247223997420134859778161457792658303 : Int) * 7) * (((77 * 2 ^ 152 : Nat) : Int) : Int) = (62263373522331666784623638637330655796292243335 : Int) * 7 * ((11 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS002G002082E2AtanDown ^ 2)) * q11EdgeS002G002082E2AtanH4)) = N3.frac (62263373522331666784623638637330655796292243335) (((77 * 2 ^ 152 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((77 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt31 : (((77 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt32 : (62263373522331666784623638637330655796292243335 : Int) * ((77 * 2 ^ 152 : Nat) : Int) = (62263373522331666784623638637330655796292243335 : Int) * ((77 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS002G002082E2AtanDown ^ 2)) * q11EdgeS002G002082E2AtanH4)) = q11EdgeS002G002082E2AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G002082E2AtanDown ^ 2) 3 2 q11EdgeS002G002082E2AtanH4 q11EdgeS002G002082E2AtanH3 q11EdgeS002G002082E2AtanH4_exact hBridge33
private theorem root158SharedFracBridge_d16f28d17bada712 : q11EdgeS002G002082E2AtanH2 = N3.frac (32954396430514835959350589528545643985999650537070887584623113172673437) (((385 * 2 ^ 228 : Nat) : Int)) := by simp only [q11EdgeS002G002082E2AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G002082E2AtanH2_exact : hsum (-q11EdgeS002G002082E2AtanDown ^ 2) 2 4 = q11EdgeS002G002082E2AtanH2 := by
  have hBridge1 : q11EdgeS002G002082E2AtanDown = N3.frac (28913495841) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (28913495841 : Int) * (28913495841 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (835990241747524297281 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS002G002082E2AtanDown * q11EdgeS002G002082E2AtanDown) = N3.frac (835990241747524297281) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G002082E2AtanDown ^ 2) = (q11EdgeS002G002082E2AtanDown * q11EdgeS002G002082E2AtanDown) := pow_two q11EdgeS002G002082E2AtanDown
  have hBridge8 : (q11EdgeS002G002082E2AtanDown ^ 2) = N3.frac (835990241747524297281) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G002082E2AtanDown ^ 2)) = N3.frac (-835990241747524297281) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (835990241747524297281) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G002082E2AtanH2 = N3.frac (32954396430514835959350589528545643985999650537070887584623113172673437) (((385 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_d16f28d17bada712
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G002082E2AtanH3 = N3.frac (62263373522331666784623638637330655796292243335) (((77 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_7b7c8a563fb3fdfd
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((77 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt22 : (((77 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt23 : (-835990241747524297281 : Int) * (62263373522331666784623638637330655796292243335 : Int) * (((77 * 2 ^ 228 : Nat) : Int) : Int) = (-52051572682950453535834611732508200784262278299819542419306930872135 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((77 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G002082E2AtanDown ^ 2)) * q11EdgeS002G002082E2AtanH3) = N3.frac (-52051572682950453535834611732508200784262278299819542419306930872135) (((77 * 2 ^ 228 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((77 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt27 : (((385 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((77 * 2 ^ 228 : Nat) : Int) + (-52051572682950453535834611732508200784262278299819542419306930872135 : Int) * 5) * (((385 * 2 ^ 228 : Nat) : Int) : Int) = (32954396430514835959350589528545643985999650537070887584623113172673437 : Int) * 5 * ((77 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS002G002082E2AtanDown ^ 2)) * q11EdgeS002G002082E2AtanH3)) = N3.frac (32954396430514835959350589528545643985999650537070887584623113172673437) (((385 * 2 ^ 228 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (32954396430514835959350589528545643985999650537070887584623113172673437 : Int) * ((385 * 2 ^ 228 : Nat) : Int) = (32954396430514835959350589528545643985999650537070887584623113172673437 : Int) * ((385 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS002G002082E2AtanDown ^ 2)) * q11EdgeS002G002082E2AtanH3)) = q11EdgeS002G002082E2AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G002082E2AtanDown ^ 2) 2 3 q11EdgeS002G002082E2AtanH3 q11EdgeS002G002082E2AtanH2 q11EdgeS002G002082E2AtanH3_exact hBridge33
private theorem root158SharedFracBridge_a2acd3cf6fa5cf4a : q11EdgeS002G002082E2AtanH1 = N3.frac (12465492952704664742908306251484711007435659680715258313970659746751473162619469422873167761769) (((1155 * 2 ^ 304 : Nat) : Int)) := by simp only [q11EdgeS002G002082E2AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G002082E2AtanH1_exact : hsum (-q11EdgeS002G002082E2AtanDown ^ 2) 1 5 = q11EdgeS002G002082E2AtanH1 := by
  have hBridge1 : q11EdgeS002G002082E2AtanDown = N3.frac (28913495841) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (28913495841 : Int) * (28913495841 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (835990241747524297281 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS002G002082E2AtanDown * q11EdgeS002G002082E2AtanDown) = N3.frac (835990241747524297281) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G002082E2AtanDown ^ 2) = (q11EdgeS002G002082E2AtanDown * q11EdgeS002G002082E2AtanDown) := pow_two q11EdgeS002G002082E2AtanDown
  have hBridge8 : (q11EdgeS002G002082E2AtanDown ^ 2) = N3.frac (835990241747524297281) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G002082E2AtanDown ^ 2)) = N3.frac (-835990241747524297281) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (835990241747524297281) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G002082E2AtanH1 = N3.frac (12465492952704664742908306251484711007435659680715258313970659746751473162619469422873167761769) (((1155 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_a2acd3cf6fa5cf4a
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G002082E2AtanH2 = N3.frac (32954396430514835959350589528545643985999650537070887584623113172673437) (((385 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_d16f28d17bada712
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((385 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt22 : (((385 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt23 : (-835990241747524297281 : Int) * (32954396430514835959350589528545643985999650537070887584623113172673437 : Int) * (((385 * 2 ^ 304 : Nat) : Int) : Int) = (-27549553838589849501773063039019488213795208088969663315988473757171881307561562405520024797 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((385 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G002082E2AtanDown ^ 2)) * q11EdgeS002G002082E2AtanH2) = N3.frac (-27549553838589849501773063039019488213795208088969663315988473757171881307561562405520024797) (((385 * 2 ^ 304 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((385 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt27 : (((1155 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt28 : ((1 : Int) * ((385 * 2 ^ 304 : Nat) : Int) + (-27549553838589849501773063039019488213795208088969663315988473757171881307561562405520024797 : Int) * 3) * (((1155 * 2 ^ 304 : Nat) : Int) : Int) = (12465492952704664742908306251484711007435659680715258313970659746751473162619469422873167761769 : Int) * 3 * ((385 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS002G002082E2AtanDown ^ 2)) * q11EdgeS002G002082E2AtanH2)) = N3.frac (12465492952704664742908306251484711007435659680715258313970659746751473162619469422873167761769) (((1155 * 2 ^ 304 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((1155 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt31 : (((1155 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt32 : (12465492952704664742908306251484711007435659680715258313970659746751473162619469422873167761769 : Int) * ((1155 * 2 ^ 304 : Nat) : Int) = (12465492952704664742908306251484711007435659680715258313970659746751473162619469422873167761769 : Int) * ((1155 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS002G002082E2AtanDown ^ 2)) * q11EdgeS002G002082E2AtanH2)) = q11EdgeS002G002082E2AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G002082E2AtanDown ^ 2) 1 4 q11EdgeS002G002082E2AtanH2 q11EdgeS002G002082E2AtanH1 q11EdgeS002G002082E2AtanH2_exact hBridge33
private theorem root158SharedFracBridge_0c9ba7b3716d0487 : q11EdgeS002G002082E2AtanH0 = N3.frac (944637097278397611665471092321587794410804380266500197474532168770588989023863086726302941775789273188430887569274397) (((385 * 2 ^ 380 : Nat) : Int)) := by simp only [q11EdgeS002G002082E2AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G002082E2AtanH0_exact : hsum (-q11EdgeS002G002082E2AtanDown ^ 2) 0 6 = q11EdgeS002G002082E2AtanH0 := by
  have hBridge1 : q11EdgeS002G002082E2AtanDown = N3.frac (28913495841) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (28913495841 : Int) * (28913495841 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (835990241747524297281 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS002G002082E2AtanDown * q11EdgeS002G002082E2AtanDown) = N3.frac (835990241747524297281) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G002082E2AtanDown ^ 2) = (q11EdgeS002G002082E2AtanDown * q11EdgeS002G002082E2AtanDown) := pow_two q11EdgeS002G002082E2AtanDown
  have hBridge8 : (q11EdgeS002G002082E2AtanDown ^ 2) = N3.frac (835990241747524297281) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G002082E2AtanDown ^ 2)) = N3.frac (-835990241747524297281) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (835990241747524297281) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G002082E2AtanH0 = N3.frac (944637097278397611665471092321587794410804380266500197474532168770588989023863086726302941775789273188430887569274397) (((385 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_0c9ba7b3716d0487
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G002082E2AtanH1 = N3.frac (12465492952704664742908306251484711007435659680715258313970659746751473162619469422873167761769) (((1155 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_a2acd3cf6fa5cf4a
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((1155 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt22 : (((385 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt23 : (-835990241747524297281 : Int) * (12465492952704664742908306251484711007435659680715258313970659746751473162619469422873167761769 : Int) * (((385 * 2 ^ 380 : Nat) : Int) : Int) = (-3473676822344544379993310088117912773926845929074612972973641269073691102788543610852839982379009418478598447483363 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((1155 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G002082E2AtanDown ^ 2)) * q11EdgeS002G002082E2AtanH1) = N3.frac (-3473676822344544379993310088117912773926845929074612972973641269073691102788543610852839982379009418478598447483363) (((385 * 2 ^ 380 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((385 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt27 : (((385 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((385 * 2 ^ 380 : Nat) : Int) + (-3473676822344544379993310088117912773926845929074612972973641269073691102788543610852839982379009418478598447483363 : Int) * 1) * (((385 * 2 ^ 380 : Nat) : Int) : Int) = (944637097278397611665471092321587794410804380266500197474532168770588989023863086726302941775789273188430887569274397 : Int) * 1 * ((385 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS002G002082E2AtanDown ^ 2)) * q11EdgeS002G002082E2AtanH1)) = N3.frac (944637097278397611665471092321587794410804380266500197474532168770588989023863086726302941775789273188430887569274397) (((385 * 2 ^ 380 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (944637097278397611665471092321587794410804380266500197474532168770588989023863086726302941775789273188430887569274397 : Int) * ((385 * 2 ^ 380 : Nat) : Int) = (944637097278397611665471092321587794410804380266500197474532168770588989023863086726302941775789273188430887569274397 : Int) * ((385 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS002G002082E2AtanDown ^ 2)) * q11EdgeS002G002082E2AtanH1)) = q11EdgeS002G002082E2AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G002082E2AtanDown ^ 2) 0 5 q11EdgeS002G002082E2AtanH1 q11EdgeS002G002082E2AtanH0 q11EdgeS002G002082E2AtanH1_exact hBridge33
theorem q11EdgeS002G002082E2AtanP0_exact : (q11EdgeS002G002082E2AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS002G002082E2AtanP0 := by
  have hBridge1 : q11EdgeS002G002082E2AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS002G002082E2AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_259d9fe48df3ffa7 : q11EdgeS002G002082E2AtanP1 = N3.frac (835990241747524297281) (((1 * 2 ^ 76 : Nat) : Int)) := by simp only [q11EdgeS002G002082E2AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G002082E2AtanP1_exact : (q11EdgeS002G002082E2AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS002G002082E2AtanP1 := by
  have hBridge1 : q11EdgeS002G002082E2AtanP1 = N3.frac (835990241747524297281) (((1 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_259d9fe48df3ffa7
  have hBridge2 : q11EdgeS002G002082E2AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS002G002082E2AtanDown = N3.frac (28913495841) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (28913495841 : Int) * (28913495841 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (835990241747524297281 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS002G002082E2AtanDown * q11EdgeS002G002082E2AtanDown) = N3.frac (835990241747524297281) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G002082E2AtanDown ^ 2) = (q11EdgeS002G002082E2AtanDown * q11EdgeS002G002082E2AtanDown) := pow_two q11EdgeS002G002082E2AtanDown
  have hBridge10 : (q11EdgeS002G002082E2AtanDown ^ 2) = N3.frac (835990241747524297281) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (835990241747524297281 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (835990241747524297281 : Int) * 1 * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G002082E2AtanP0 * (q11EdgeS002G002082E2AtanDown ^ 2)) = N3.frac (835990241747524297281) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (835990241747524297281 : Int) * ((1 * 2 ^ 76 : Nat) : Int) = (835990241747524297281 : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G002082E2AtanP0 * (q11EdgeS002G002082E2AtanDown ^ 2)) = q11EdgeS002G002082E2AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G002082E2AtanDown ^ 2) 0 q11EdgeS002G002082E2AtanP0 q11EdgeS002G002082E2AtanP1 q11EdgeS002G002082E2AtanP0_exact hBridge19
private theorem root158SharedFracBridge_9063e2ac286ecbec : q11EdgeS002G002082E2AtanP2 = N3.frac (698879684297084116433390244467452863992961) (((1 * 2 ^ 152 : Nat) : Int)) := by simp only [q11EdgeS002G002082E2AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G002082E2AtanP2_exact : (q11EdgeS002G002082E2AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS002G002082E2AtanP2 := by
  have hBridge1 : q11EdgeS002G002082E2AtanP2 = N3.frac (698879684297084116433390244467452863992961) (((1 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_9063e2ac286ecbec
  have hBridge2 : q11EdgeS002G002082E2AtanP1 = N3.frac (835990241747524297281) (((1 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_259d9fe48df3ffa7
  have hBridge3 : q11EdgeS002G002082E2AtanDown = N3.frac (28913495841) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (28913495841 : Int) * (28913495841 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (835990241747524297281 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS002G002082E2AtanDown * q11EdgeS002G002082E2AtanDown) = N3.frac (835990241747524297281) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G002082E2AtanDown ^ 2) = (q11EdgeS002G002082E2AtanDown * q11EdgeS002G002082E2AtanDown) := pow_two q11EdgeS002G002082E2AtanDown
  have hBridge10 : (q11EdgeS002G002082E2AtanDown ^ 2) = N3.frac (835990241747524297281) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (835990241747524297281 : Int) * (835990241747524297281 : Int) * (((1 * 2 ^ 152 : Nat) : Int) : Int) = (698879684297084116433390244467452863992961 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G002082E2AtanP1 * (q11EdgeS002G002082E2AtanDown ^ 2)) = N3.frac (698879684297084116433390244467452863992961) (((1 * 2 ^ 152 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (698879684297084116433390244467452863992961 : Int) * ((1 * 2 ^ 152 : Nat) : Int) = (698879684297084116433390244467452863992961 : Int) * ((1 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G002082E2AtanP1 * (q11EdgeS002G002082E2AtanDown ^ 2)) = q11EdgeS002G002082E2AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G002082E2AtanDown ^ 2) 1 q11EdgeS002G002082E2AtanP1 q11EdgeS002G002082E2AtanP2 q11EdgeS002G002082E2AtanP1_exact hBridge19
private theorem root158SharedFracBridge_20dfe7e38d00bc80 : q11EdgeS002G002082E2AtanP3 = N3.frac (584256596227952810982566905493611662965589188925930039255439041) (((1 * 2 ^ 228 : Nat) : Int)) := by simp only [q11EdgeS002G002082E2AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G002082E2AtanP3_exact : (q11EdgeS002G002082E2AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS002G002082E2AtanP3 := by
  have hBridge1 : q11EdgeS002G002082E2AtanP3 = N3.frac (584256596227952810982566905493611662965589188925930039255439041) (((1 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_20dfe7e38d00bc80
  have hBridge2 : q11EdgeS002G002082E2AtanP2 = N3.frac (698879684297084116433390244467452863992961) (((1 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_9063e2ac286ecbec
  have hBridge3 : q11EdgeS002G002082E2AtanDown = N3.frac (28913495841) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (28913495841 : Int) * (28913495841 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (835990241747524297281 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS002G002082E2AtanDown * q11EdgeS002G002082E2AtanDown) = N3.frac (835990241747524297281) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G002082E2AtanDown ^ 2) = (q11EdgeS002G002082E2AtanDown * q11EdgeS002G002082E2AtanDown) := pow_two q11EdgeS002G002082E2AtanDown
  have hBridge10 : (q11EdgeS002G002082E2AtanDown ^ 2) = N3.frac (835990241747524297281) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (698879684297084116433390244467452863992961 : Int) * (835990241747524297281 : Int) * (((1 * 2 ^ 228 : Nat) : Int) : Int) = (584256596227952810982566905493611662965589188925930039255439041 : Int) * ((1 * 2 ^ 152 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G002082E2AtanP2 * (q11EdgeS002G002082E2AtanDown ^ 2)) = N3.frac (584256596227952810982566905493611662965589188925930039255439041) (((1 * 2 ^ 228 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (584256596227952810982566905493611662965589188925930039255439041 : Int) * ((1 * 2 ^ 228 : Nat) : Int) = (584256596227952810982566905493611662965589188925930039255439041 : Int) * ((1 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G002082E2AtanP2 * (q11EdgeS002G002082E2AtanDown ^ 2)) = q11EdgeS002G002082E2AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G002082E2AtanDown ^ 2) 2 q11EdgeS002G002082E2AtanP2 q11EdgeS002G002082E2AtanP3 q11EdgeS002G002082E2AtanP2_exact hBridge19
private theorem root158SharedFracBridge_f03c8abb05b40d27 : q11EdgeS002G002082E2AtanP4 = N3.frac (488432813123191962917032934441200583253692477550240655602280544200189694580657547521) (((1 * 2 ^ 304 : Nat) : Int)) := by simp only [q11EdgeS002G002082E2AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G002082E2AtanP4_exact : (q11EdgeS002G002082E2AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS002G002082E2AtanP4 := by
  have hBridge1 : q11EdgeS002G002082E2AtanP4 = N3.frac (488432813123191962917032934441200583253692477550240655602280544200189694580657547521) (((1 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_f03c8abb05b40d27
  have hBridge2 : q11EdgeS002G002082E2AtanP3 = N3.frac (584256596227952810982566905493611662965589188925930039255439041) (((1 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_20dfe7e38d00bc80
  have hBridge3 : q11EdgeS002G002082E2AtanDown = N3.frac (28913495841) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (28913495841 : Int) * (28913495841 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (835990241747524297281 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS002G002082E2AtanDown * q11EdgeS002G002082E2AtanDown) = N3.frac (835990241747524297281) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G002082E2AtanDown ^ 2) = (q11EdgeS002G002082E2AtanDown * q11EdgeS002G002082E2AtanDown) := pow_two q11EdgeS002G002082E2AtanDown
  have hBridge10 : (q11EdgeS002G002082E2AtanDown ^ 2) = N3.frac (835990241747524297281) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (584256596227952810982566905493611662965589188925930039255439041 : Int) * (835990241747524297281 : Int) * (((1 * 2 ^ 304 : Nat) : Int) : Int) = (488432813123191962917032934441200583253692477550240655602280544200189694580657547521 : Int) * ((1 * 2 ^ 228 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G002082E2AtanP3 * (q11EdgeS002G002082E2AtanDown ^ 2)) = N3.frac (488432813123191962917032934441200583253692477550240655602280544200189694580657547521) (((1 * 2 ^ 304 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (488432813123191962917032934441200583253692477550240655602280544200189694580657547521 : Int) * ((1 * 2 ^ 304 : Nat) : Int) = (488432813123191962917032934441200583253692477550240655602280544200189694580657547521 : Int) * ((1 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G002082E2AtanP3 * (q11EdgeS002G002082E2AtanDown ^ 2)) = q11EdgeS002G002082E2AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G002082E2AtanDown ^ 2) 3 q11EdgeS002G002082E2AtanP3 q11EdgeS002G002082E2AtanP4 q11EdgeS002G002082E2AtanP3_exact hBridge19
private theorem root158SharedFracBridge_c90b0581bc9b445e : q11EdgeS002G002082E2AtanP5 = N3.frac (408325065520280607167169492831658531147286746857796581114168026747059234642465358718853789746544388590401) (((1 * 2 ^ 380 : Nat) : Int)) := by simp only [q11EdgeS002G002082E2AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G002082E2AtanP5_exact : (q11EdgeS002G002082E2AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS002G002082E2AtanP5 := by
  have hBridge1 : q11EdgeS002G002082E2AtanP5 = N3.frac (408325065520280607167169492831658531147286746857796581114168026747059234642465358718853789746544388590401) (((1 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_c90b0581bc9b445e
  have hBridge2 : q11EdgeS002G002082E2AtanP4 = N3.frac (488432813123191962917032934441200583253692477550240655602280544200189694580657547521) (((1 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_f03c8abb05b40d27
  have hBridge3 : q11EdgeS002G002082E2AtanDown = N3.frac (28913495841) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (28913495841 : Int) * (28913495841 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (835990241747524297281 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS002G002082E2AtanDown * q11EdgeS002G002082E2AtanDown) = N3.frac (835990241747524297281) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G002082E2AtanDown ^ 2) = (q11EdgeS002G002082E2AtanDown * q11EdgeS002G002082E2AtanDown) := pow_two q11EdgeS002G002082E2AtanDown
  have hBridge10 : (q11EdgeS002G002082E2AtanDown ^ 2) = N3.frac (835990241747524297281) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (488432813123191962917032934441200583253692477550240655602280544200189694580657547521 : Int) * (835990241747524297281 : Int) * (((1 * 2 ^ 380 : Nat) : Int) : Int) = (408325065520280607167169492831658531147286746857796581114168026747059234642465358718853789746544388590401 : Int) * ((1 * 2 ^ 304 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G002082E2AtanP4 * (q11EdgeS002G002082E2AtanDown ^ 2)) = N3.frac (408325065520280607167169492831658531147286746857796581114168026747059234642465358718853789746544388590401) (((1 * 2 ^ 380 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (408325065520280607167169492831658531147286746857796581114168026747059234642465358718853789746544388590401 : Int) * ((1 * 2 ^ 380 : Nat) : Int) = (408325065520280607167169492831658531147286746857796581114168026747059234642465358718853789746544388590401 : Int) * ((1 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G002082E2AtanP4 * (q11EdgeS002G002082E2AtanDown ^ 2)) = q11EdgeS002G002082E2AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G002082E2AtanDown ^ 2) 4 q11EdgeS002G002082E2AtanP4 q11EdgeS002G002082E2AtanP5 q11EdgeS002G002082E2AtanP4_exact hBridge19
private theorem root158SharedFracBridge_d56d899cb7333e21 : q11EdgeS002G002082E2AtanP6 = N3.frac (341355770235873082838574395126756375106332964327379532729288301328181265837084030778916639491673737960956299455754301666999681) (((1 * 2 ^ 456 : Nat) : Int)) := by simp only [q11EdgeS002G002082E2AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G002082E2AtanP6_exact : (q11EdgeS002G002082E2AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS002G002082E2AtanP6 := by
  have hBridge1 : q11EdgeS002G002082E2AtanP6 = N3.frac (341355770235873082838574395126756375106332964327379532729288301328181265837084030778916639491673737960956299455754301666999681) (((1 * 2 ^ 456 : Nat) : Int)) := root158SharedFracBridge_d56d899cb7333e21
  have hBridge2 : q11EdgeS002G002082E2AtanP5 = N3.frac (408325065520280607167169492831658531147286746857796581114168026747059234642465358718853789746544388590401) (((1 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_c90b0581bc9b445e
  have hBridge3 : q11EdgeS002G002082E2AtanDown = N3.frac (28913495841) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (28913495841 : Int) * (28913495841 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (835990241747524297281 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS002G002082E2AtanDown * q11EdgeS002G002082E2AtanDown) = N3.frac (835990241747524297281) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G002082E2AtanDown ^ 2) = (q11EdgeS002G002082E2AtanDown * q11EdgeS002G002082E2AtanDown) := pow_two q11EdgeS002G002082E2AtanDown
  have hBridge10 : (q11EdgeS002G002082E2AtanDown ^ 2) = N3.frac (835990241747524297281) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (408325065520280607167169492831658531147286746857796581114168026747059234642465358718853789746544388590401 : Int) * (835990241747524297281 : Int) * (((1 * 2 ^ 456 : Nat) : Int) : Int) = (341355770235873082838574395126756375106332964327379532729288301328181265837084030778916639491673737960956299455754301666999681 : Int) * ((1 * 2 ^ 380 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G002082E2AtanP5 * (q11EdgeS002G002082E2AtanDown ^ 2)) = N3.frac (341355770235873082838574395126756375106332964327379532729288301328181265837084030778916639491673737960956299455754301666999681) (((1 * 2 ^ 456 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (341355770235873082838574395126756375106332964327379532729288301328181265837084030778916639491673737960956299455754301666999681 : Int) * ((1 * 2 ^ 456 : Nat) : Int) = (341355770235873082838574395126756375106332964327379532729288301328181265837084030778916639491673737960956299455754301666999681 : Int) * ((1 * 2 ^ 456 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G002082E2AtanP5 * (q11EdgeS002G002082E2AtanDown ^ 2)) = q11EdgeS002G002082E2AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G002082E2AtanDown ^ 2) 5 q11EdgeS002G002082E2AtanP5 q11EdgeS002G002082E2AtanP6 q11EdgeS002G002082E2AtanP5_exact hBridge19
def q11EdgeS002G002082E2AtanSeries : QI := ⟨((26828020144267470335524557357852134634488825481600710041282909700442396494600077584494102783296342994365176424392434835665252889794378393703720346857951 : Rat) / (5005 * 2 ^ 494)), ((26828020144507891052946048683369529902952368346106850481392838906412900971724713550593109882366958677859558887544888822600388532884918521372925400043041 : Rat) / (5005 * 2 ^ 494))⟩
def q11EdgeS002G002082E2AtanShifted : QI := ⟨((8539195535451680863075686582797029053914723426387256057384480956493969359223615889628530158583778788762777020965413130062883131858404684481997233003610153941649978799 : Rat) / (477313995361328125 * 2 ^ 494)), ((8539195535474609169458196775218336732883180964565278644208069649729788944962251621005206052907560213580252714289531022711057085251374418676322722020783910279506954833 : Rat) / (477313995361328125 * 2 ^ 494))⟩
def q11EdgeS002G002082E2AtanPositive : QI := ⟨((29808732489288420197228691475598522500710482962903588389326149758756857392985166096187705299971724525064169753918830136736489078048855182731893588815781160640160593327 : Rat) / (477313995361328125 * 2 ^ 494)), ((29808732489311348503733266914069295344663822486512195330526861371555475264739818082118482643926700691512130853851016602163217201678251793079279367819477087821439306321 : Rat) / (477313995361328125 * 2 ^ 494))⟩
def q11EdgeS002G002082E2AtanValue : QI := ⟨((671260842909 : Rat) / 549755813888), ((335630421455 : Rat) / 274877906944)⟩
private theorem root158SharedFracBridge_be6130a30205eb8c : q11EdgeS002G002082E2AtanSeries.lo = N3.frac (26828020144267470335524557357852134634488825481600710041282909700442396494600077584494102783296342994365176424392434835665252889794378393703720346857951) (((5005 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS002G002082E2AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_85afefc2c11c244d : q11EdgeS002G002082E2AtanSeries.hi = N3.frac (26828020144507891052946048683369529902952368346106850481392838906412900971724713550593109882366958677859558887544888822600388532884918521372925400043041) (((5005 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS002G002082E2AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G002082E2AtanSeries_exact : atser q11EdgeS002G002082E2AtanRatio = q11EdgeS002G002082E2AtanSeries := by
  refine q11Atser082_exact q11EdgeS002G002082E2AtanRatio q11EdgeS002G002082E2AtanDown q11EdgeS002G002082E2AtanUp q11EdgeS002G002082E2AtanH0 q11EdgeS002G002082E2AtanP6 q11EdgeS002G002082E2AtanSeries
    q11EdgeS002G002082E2AtanDown_exact q11EdgeS002G002082E2AtanUp_exact q11EdgeS002G002082E2AtanH0_exact q11EdgeS002G002082E2AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G002082E2AtanDown = N3.frac (28913495841) (274877906944) := rfl
  have hBridge5 : q11EdgeS002G002082E2AtanUp = N3.frac (115653983365) (1099511627776) := rfl
  have hBridge6 : q11EdgeS002G002082E2AtanH0 = N3.frac (944637097278397611665471092321587794410804380266500197474532168770588989023863086726302941775789273188430887569274397) (((385 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_0c9ba7b3716d0487
  have hBridge7 : q11EdgeS002G002082E2AtanP6 = N3.frac (341355770235873082838574395126756375106332964327379532729288301328181265837084030778916639491673737960956299455754301666999681) (((1 * 2 ^ 456 : Nat) : Int)) := root158SharedFracBridge_d56d899cb7333e21
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (274877906944 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 274877906943 rfl
  have hInt10 : (0 : Int) * 274877906944 ≤ (28913495841 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 28913495841 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS002G002082E2AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((385 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt14 : (((385 * 2 ^ 418 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 418 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt15 : (28913495841 : Int) * (944637097278397611665471092321587794410804380266500197474532168770588989023863086726302941775789273188430887569274397 : Int) * (((385 * 2 ^ 418 : Nat) : Int) : Int) = (27312760783413261764033931511145955728213155494300035931305564565169134817261860007814382412340348304826109277050153877047282877 : Int) * 274877906944 * ((385 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS002G002082E2AtanDown * q11EdgeS002G002082E2AtanH0) = N3.frac (27312760783413261764033931511145955728213155494300035931305564565169134817261860007814382412340348304826109277050153877047282877) (((385 * 2 ^ 418 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (28913495841 : Int) * (341355770235873082838574395126756375106332964327379532729288301328181265837084030778916639491673737960956299455754301666999681 : Int) * (((1 * 2 ^ 494 : Nat) : Int) : Int) = (9869788643016267969656969247866561119457194096840889481996800679342323805874644507493722246428204976663033784696702564766654643541826721 : Int) * 274877906944 * ((1 * 2 ^ 456 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS002G002082E2AtanDown * q11EdgeS002G002082E2AtanP6) = N3.frac (9869788643016267969656969247866561119457194096840889481996800679342323805874644507493722246428204976663033784696702564766654643541826721) (((1 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (9869788643016267969656969247866561119457194096840889481996800679342323805874644507493722246428204976663033784696702564766654643541826721 : Int) * 1 * (((13 * 2 ^ 494 : Nat) : Int) : Int) = (9869788643016267969656969247866561119457194096840889481996800679342323805874644507493722246428204976663033784696702564766654643541826721 : Int) * ((1 * 2 ^ 494 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS002G002082E2AtanDown * q11EdgeS002G002082E2AtanP6) / (13 : Rat)) = N3.frac (9869788643016267969656969247866561119457194096840889481996800679342323805874644507493722246428204976663033784696702564766654643541826721) (((13 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((385 * 2 ^ 418 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 418 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt30 : (((13 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((5005 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt32 : ((27312760783413261764033931511145955728213155494300035931305564565169134817261860007814382412340348304826109277050153877047282877 : Int) * ((13 * 2 ^ 494 : Nat) : Int) - (9869788643016267969656969247866561119457194096840889481996800679342323805874644507493722246428204976663033784696702564766654643541826721 : Int) * ((385 * 2 ^ 418 : Nat) : Int)) * (((5005 * 2 ^ 494 : Nat) : Int) : Int) = (26828020144267470335524557357852134634488825481600710041282909700442396494600077584494102783296342994365176424392434835665252889794378393703720346857951 : Int) * ((385 * 2 ^ 418 : Nat) : Int) * ((13 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS002G002082E2AtanDown * q11EdgeS002G002082E2AtanH0) - ((q11EdgeS002G002082E2AtanDown * q11EdgeS002G002082E2AtanP6) / (13 : Rat))) = N3.frac (26828020144267470335524557357852134634488825481600710041282909700442396494600077584494102783296342994365176424392434835665252889794378393703720346857951) (((5005 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((385 * 2 ^ 418 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 418 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt35 : (((13 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((5005 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt37 : ((27312760783413261764033931511145955728213155494300035931305564565169134817261860007814382412340348304826109277050153877047282877 : Int) * ((13 * 2 ^ 494 : Nat) : Int) + (9869788643016267969656969247866561119457194096840889481996800679342323805874644507493722246428204976663033784696702564766654643541826721 : Int) * ((385 * 2 ^ 418 : Nat) : Int)) * (((5005 * 2 ^ 494 : Nat) : Int) : Int) = (26828020144275070072779679884188770500809682733662692080737477185343534031123171173824626259567113160494926142224465371679469350769248717779247553433121 : Int) * ((385 * 2 ^ 418 : Nat) : Int) * ((13 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS002G002082E2AtanDown * q11EdgeS002G002082E2AtanH0) + ((q11EdgeS002G002082E2AtanDown * q11EdgeS002G002082E2AtanP6) / (13 : Rat))) = N3.frac (26828020144275070072779679884188770500809682733662692080737477185343534031123171173824626259567113160494926142224465371679469350769248717779247553433121) (((5005 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((115653983365 : Int) * 274877906944 - (28913495841 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 274877906944 := rfl
  have hBridge43 : (q11EdgeS002G002082E2AtanUp - q11EdgeS002G002082E2AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((5005 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((5005 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt47 : ((26828020144275070072779679884188770500809682733662692080737477185343534031123171173824626259567113160494926142224465371679469350769248717779247553433121 : Int) * 1099511627776 + (1 : Int) * ((5005 * 2 ^ 494 : Nat) : Int)) * (((5005 * 2 ^ 494 : Nat) : Int) : Int) = (26828020144507891052946048683369529902952368346106850481392838906412900971724713550593109882366958677859558887544888822600388532884918521372925400043041 : Int) * ((5005 * 2 ^ 494 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS002G002082E2AtanDown * q11EdgeS002G002082E2AtanH0) + ((q11EdgeS002G002082E2AtanDown * q11EdgeS002G002082E2AtanP6) / (13 : Rat))) + (q11EdgeS002G002082E2AtanUp - q11EdgeS002G002082E2AtanDown)) = N3.frac (26828020144507891052946048683369529902952368346106850481392838906412900971724713550593109882366958677859558887544888822600388532884918521372925400043041) (((5005 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS002G002082E2AtanSeries.lo = N3.frac (26828020144267470335524557357852134634488825481600710041282909700442396494600077584494102783296342994365176424392434835665252889794378393703720346857951) (((5005 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_be6130a30205eb8c
  have hBridge52 : q11EdgeS002G002082E2AtanSeries.hi = N3.frac (26828020144507891052946048683369529902952368346106850481392838906412900971724713550593109882366958677859558887544888822600388532884918521372925400043041) (((5005 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_85afefc2c11c244d
  have hInt53 : (((5005 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt54 : (((5005 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt55 : (26828020144267470335524557357852134634488825481600710041282909700442396494600077584494102783296342994365176424392434835665252889794378393703720346857951 : Int) * ((5005 * 2 ^ 494 : Nat) : Int) = (26828020144267470335524557357852134634488825481600710041282909700442396494600077584494102783296342994365176424392434835665252889794378393703720346857951 : Int) * ((5005 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS002G002082E2AtanDown * q11EdgeS002G002082E2AtanH0) - ((q11EdgeS002G002082E2AtanDown * q11EdgeS002G002082E2AtanP6) / (13 : Rat))) = q11EdgeS002G002082E2AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((5005 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt58 : (((5005 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt59 : (26828020144507891052946048683369529902952368346106850481392838906412900971724713550593109882366958677859558887544888822600388532884918521372925400043041 : Int) * ((5005 * 2 ^ 494 : Nat) : Int) = (26828020144507891052946048683369529902952368346106850481392838906412900971724713550593109882366958677859558887544888822600388532884918521372925400043041 : Int) * ((5005 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS002G002082E2AtanDown * q11EdgeS002G002082E2AtanH0) + ((q11EdgeS002G002082E2AtanDown * q11EdgeS002G002082E2AtanP6) / (13 : Rat))) + (q11EdgeS002G002082E2AtanUp - q11EdgeS002G002082E2AtanDown)) = q11EdgeS002G002082E2AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_b61bdbb3083f1fcc : q11EdgeS002G002082E2AtanShifted.lo = N3.frac (8539195535451680863075686582797029053914723426387256057384480956493969359223615889628530158583778788762777020965413130062883131858404684481997233003610153941649978799) (((477313995361328125 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS002G002082E2AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_db7ee59100723094 : q11EdgeS002G002082E2AtanShifted.hi = N3.frac (8539195535474609169458196775218336732883180964565278644208069649729788944962251621005206052907560213580252714289531022711057085251374418676322722020783910279506954833) (((477313995361328125 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS002G002082E2AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G002082E2AtanShifted_exact : atanS q11EdgeS002G002082E2AtanReduced = q11EdgeS002G002082E2AtanShifted := by
  refine q11AtanS082_exact q11EdgeS002G002082E2AtanReduced q11EdgeS002G002082E2AtanRatio q11EdgeS002G002082E2AtanIndex q11EdgeS002G002082E2AtanSeries q11EdgeS002G002082E2AtanShifted
    q11EdgeS002G002082E2AtanIndex_exact q11EdgeS002G002082E2AtanRatio_exact q11EdgeS002G002082E2AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt4 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge5 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt4
  have hBridge6 : (atTab 1).lo = N3.frac (244978663126864154172) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : (atTab 1).hi = N3.frac (244978663126864154174) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS002G002082E2AtanSeries.lo = N3.frac (26828020144267470335524557357852134634488825481600710041282909700442396494600077584494102783296342994365176424392434835665252889794378393703720346857951) (((5005 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_be6130a30205eb8c
  have hBridge9 : q11EdgeS002G002082E2AtanSeries.hi = N3.frac (26828020144507891052946048683369529902952368346106850481392838906412900971724713550593109882366958677859558887544888822600388532884918521372925400043041) (((5005 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_85afefc2c11c244d
  have hInt10 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (((5005 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt12 : (((477313995361328125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt13 : ((244978663126864154172 : Int) * ((5005 * 2 ^ 494 : Nat) : Int) + (26828020144267470335524557357852134634488825481600710041282909700442396494600077584494102783296342994365176424392434835665252889794378393703720346857951 : Int) * 1000000000000000000000) * (((477313995361328125 * 2 ^ 494 : Nat) : Int) : Int) = (8539195535451680863075686582797029053914723426387256057384480956493969359223615889628530158583778788762777020965413130062883131858404684481997233003610153941649978799 : Int) * 1000000000000000000000 * ((5005 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge14 : ((atTab 1).lo + q11EdgeS002G002082E2AtanSeries.lo) = N3.frac (8539195535451680863075686582797029053914723426387256057384480956493969359223615889628530158583778788762777020965413130062883131858404684481997233003610153941649978799) (((477313995361328125 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge6 hBridge8).trans (N3.add hInt10 hInt11 hInt12 hInt13)
  have hInt15 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (((5005 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt17 : (((477313995361328125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt18 : ((244978663126864154174 : Int) * ((5005 * 2 ^ 494 : Nat) : Int) + (26828020144507891052946048683369529902952368346106850481392838906412900971724713550593109882366958677859558887544888822600388532884918521372925400043041 : Int) * 1000000000000000000000) * (((477313995361328125 * 2 ^ 494 : Nat) : Int) : Int) = (8539195535474609169458196775218336732883180964565278644208069649729788944962251621005206052907560213580252714289531022711057085251374418676322722020783910279506954833 : Int) * 1000000000000000000000 * ((5005 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge19 : ((atTab 1).hi + q11EdgeS002G002082E2AtanSeries.hi) = N3.frac (8539195535474609169458196775218336732883180964565278644208069649729788944962251621005206052907560213580252714289531022711057085251374418676322722020783910279506954833) (((477313995361328125 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge7 hBridge9).trans (N3.add hInt15 hInt16 hInt17 hInt18)
  have hBridge20 : q11EdgeS002G002082E2AtanShifted.lo = N3.frac (8539195535451680863075686582797029053914723426387256057384480956493969359223615889628530158583778788762777020965413130062883131858404684481997233003610153941649978799) (((477313995361328125 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_b61bdbb3083f1fcc
  have hBridge21 : q11EdgeS002G002082E2AtanShifted.hi = N3.frac (8539195535474609169458196775218336732883180964565278644208069649729788944962251621005206052907560213580252714289531022711057085251374418676322722020783910279506954833) (((477313995361328125 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_db7ee59100723094
  have hInt22 : (((477313995361328125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt23 : (((477313995361328125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt24 : (8539195535451680863075686582797029053914723426387256057384480956493969359223615889628530158583778788762777020965413130062883131858404684481997233003610153941649978799 : Int) * ((477313995361328125 * 2 ^ 494 : Nat) : Int) = (8539195535451680863075686582797029053914723426387256057384480956493969359223615889628530158583778788762777020965413130062883131858404684481997233003610153941649978799 : Int) * ((477313995361328125 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge25 : ((atTab 1).lo + q11EdgeS002G002082E2AtanSeries.lo) = q11EdgeS002G002082E2AtanShifted.lo := by simpa only [hBridge14, hBridge20] using N3.eq hInt22 hInt23 hInt24
  have hInt26 : (((477313995361328125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt27 : (((477313995361328125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt28 : (8539195535474609169458196775218336732883180964565278644208069649729788944962251621005206052907560213580252714289531022711057085251374418676322722020783910279506954833 : Int) * ((477313995361328125 * 2 ^ 494 : Nat) : Int) = (8539195535474609169458196775218336732883180964565278644208069649729788944962251621005206052907560213580252714289531022711057085251374418676322722020783910279506954833 : Int) * ((477313995361328125 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge29 : ((atTab 1).hi + q11EdgeS002G002082E2AtanSeries.hi) = q11EdgeS002G002082E2AtanShifted.hi := by simpa only [hBridge19, hBridge21] using N3.eq hInt26 hInt27 hInt28
  simp only [q11QIFields082, q11EdgeS002G002082E2AtanIndex, add]
  exact ⟨hBridge25, hBridge29⟩
private theorem root158SharedFracBridge_4834b9c402810f1d : q11EdgeS002G002082E2AtanPositive.lo = N3.frac (29808732489288420197228691475598522500710482962903588389326149758756857392985166096187705299971724525064169753918830136736489078048855182731893588815781160640160593327) (((477313995361328125 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS002G002082E2AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_26f5b9ff9498497a : q11EdgeS002G002082E2AtanPositive.hi = N3.frac (29808732489311348503733266914069295344663822486512195330526861371555475264739818082118482643926700691512130853851016602163217201678251793079279367819477087821439306321) (((477313995361328125 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS002G002082E2AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G002082E2AtanPositive_exact : atanP q11EdgeS002G002082E2AtanMagnitude = q11EdgeS002G002082E2AtanPositive := by
  refine q11AtanP082_exact q11EdgeS002G002082E2AtanMagnitude q11EdgeS002G002082E2AtanReduced q11EdgeS002G002082E2AtanShifted q11EdgeS002G002082E2AtanPositive
    q11EdgeS002G002082E2AtanReduced_exact q11EdgeS002G002082E2AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G002082E2AtanMagnitude = N3.frac (79553538321098716169) (29019473110000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (29019473110000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 29019473109999999999 rfl
  have hInt7 : (1 : Int) * 29019473110000000000 < (79553538321098716169 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 50534065211098716168 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS002G002082E2AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS002G002082E2AtanShifted.lo = N3.frac (8539195535451680863075686582797029053914723426387256057384480956493969359223615889628530158583778788762777020965413130062883131858404684481997233003610153941649978799) (((477313995361328125 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_b61bdbb3083f1fcc
  have hBridge24 : q11EdgeS002G002082E2AtanShifted.hi = N3.frac (8539195535474609169458196775218336732883180964565278644208069649729788944962251621005206052907560213580252714289531022711057085251374418676322722020783910279506954833) (((477313995361328125 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_db7ee59100723094
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((477313995361328125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt32 : (((477313995361328125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt33 : ((157079632679489661923 : Int) * ((477313995361328125 * 2 ^ 494 : Nat) : Int) - (8539195535474609169458196775218336732883180964565278644208069649729788944962251621005206052907560213580252714289531022711057085251374418676322722020783910279506954833 : Int) * 100000000000000000000) * (((477313995361328125 * 2 ^ 494 : Nat) : Int) : Int) = (29808732489288420197228691475598522500710482962903588389326149758756857392985166096187705299971724525064169753918830136736489078048855182731893588815781160640160593327 : Int) * 100000000000000000000 * ((477313995361328125 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS002G002082E2AtanShifted.hi) = N3.frac (29808732489288420197228691475598522500710482962903588389326149758756857392985166096187705299971724525064169753918830136736489078048855182731893588815781160640160593327) (((477313995361328125 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((477313995361328125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt42 : (((477313995361328125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt43 : ((314159265358979323847 : Int) * ((477313995361328125 * 2 ^ 494 : Nat) : Int) - (8539195535451680863075686582797029053914723426387256057384480956493969359223615889628530158583778788762777020965413130062883131858404684481997233003610153941649978799 : Int) * 200000000000000000000) * (((477313995361328125 * 2 ^ 494 : Nat) : Int) : Int) = (29808732489311348503733266914069295344663822486512195330526861371555475264739818082118482643926700691512130853851016602163217201678251793079279367819477087821439306321 : Int) * 200000000000000000000 * ((477313995361328125 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS002G002082E2AtanShifted.lo) = N3.frac (29808732489311348503733266914069295344663822486512195330526861371555475264739818082118482643926700691512130853851016602163217201678251793079279367819477087821439306321) (((477313995361328125 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS002G002082E2AtanPositive.lo = N3.frac (29808732489288420197228691475598522500710482962903588389326149758756857392985166096187705299971724525064169753918830136736489078048855182731893588815781160640160593327) (((477313995361328125 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_4834b9c402810f1d
  have hBridge46 : q11EdgeS002G002082E2AtanPositive.hi = N3.frac (29808732489311348503733266914069295344663822486512195330526861371555475264739818082118482643926700691512130853851016602163217201678251793079279367819477087821439306321) (((477313995361328125 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_26f5b9ff9498497a
  have hInt47 : (((477313995361328125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt48 : (((477313995361328125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt49 : (29808732489288420197228691475598522500710482962903588389326149758756857392985166096187705299971724525064169753918830136736489078048855182731893588815781160640160593327 : Int) * ((477313995361328125 * 2 ^ 494 : Nat) : Int) = (29808732489288420197228691475598522500710482962903588389326149758756857392985166096187705299971724525064169753918830136736489078048855182731893588815781160640160593327 : Int) * ((477313995361328125 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS002G002082E2AtanShifted.hi) = q11EdgeS002G002082E2AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((477313995361328125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt52 : (((477313995361328125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt53 : (29808732489311348503733266914069295344663822486512195330526861371555475264739818082118482643926700691512130853851016602163217201678251793079279367819477087821439306321 : Int) * ((477313995361328125 * 2 ^ 494 : Nat) : Int) = (29808732489311348503733266914069295344663822486512195330526861371555475264739818082118482643926700691512130853851016602163217201678251793079279367819477087821439306321 : Int) * ((477313995361328125 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS002G002082E2AtanShifted.lo) = q11EdgeS002G002082E2AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS002G002082E2AtanValue_exact : atanI q11EdgeS002G002082E2AtanArgument = q11EdgeS002G002082E2AtanValue := by
  refine q11AtanI082_exact q11EdgeS002G002082E2AtanArgument q11EdgeS002G002082E2AtanMagnitude q11EdgeS002G002082E2AtanPositive q11EdgeS002G002082E2AtanValue
    q11EdgeS002G002082E2AtanMagnitude_exact q11EdgeS002G002082E2AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G002082E2AtanArgument = N3.frac (79553538321098716169) (29019473110000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (29019473110000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 29019473109999999999 rfl
  have hInt7 : (0 : Int) * 29019473110000000000 ≤ (79553538321098716169 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 79553538321098716169 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS002G002082E2AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS002G002082E2AtanPositive.lo = N3.frac (29808732489288420197228691475598522500710482962903588389326149758756857392985166096187705299971724525064169753918830136736489078048855182731893588815781160640160593327) (((477313995361328125 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_4834b9c402810f1d
  have hBridge10 : q11EdgeS002G002082E2AtanPositive.hi = N3.frac (29808732489311348503733266914069295344663822486512195330526861371555475264739818082118482643926700691512130853851016602163217201678251793079279367819477087821439306321) (((477313995361328125 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_26f5b9ff9498497a
  have hInt11 : 0 < ((477313995361328125 * 2 ^ 494) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 477313995361328125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt12 : (1342521685818 : Int) * ((477313995361328125 * 2 ^ 494 : Nat) : Int) ≤ (29808732489288420197228691475598522500710482962903588389326149758756857392985166096187705299971724525064169753918830136736489078048855182731893588815781160640160593327 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 13459792448540015656422447570707378238446601358873542521002373349583919197828422187809693805211992496884397482781140081204412110126802612666285476457516167019733450752 rfl
  have hInt13 : (29808732489288420197228691475598522500710482962903588389326149758756857392985166096187705299971724525064169753918830136736489078048855182731893588815781160640160593327 : Int) * 1099511627776 < ((1342521685818 : Int)+1) * ((477313995361328125 * 2 ^ 494 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 10953256761353017340553949515409492636977982553686114682200877561236370728410526138287387516401722058826436564504235149407645887177631556018061915542483832980266549247 rfl
  have hBridge14 : (rdn q11EdgeS002G002082E2AtanPositive.lo) = N3.frac (1342521685818) 1099511627776 := root129_rdn_cert (1342521685818 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((477313995361328125 * 2 ^ 494) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 477313995361328125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt16 : ((1342521685820 : Int)-1) * ((477313995361328125 * 2 ^ 494 : Nat) : Int) < (29808732489311348503733266914069295344663822486512195330526861371555475264739818082118482643926700691512130853851016602163217201678251793079279367819477087821439306321 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 14256682845639771804234432340463685957117816889680630635553693494725847622729521770670290910080302923939307251593550520148390120573311142569450499686837324190995972095 rfl
  have hInt17 : (29808732489311348503733266914069295344663822486512195330526861371555475264739818082118482643926700691512130853851016602163217201678251793079279367819477087821439306321 : Int) * 1099511627776 ≤ (1342521685820 : Int) * ((477313995361328125 * 2 ^ 494 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 10156366364253261192741964745653184918306767022879026567649557416094442303509426555426790411533411631771526795691824710463667876731123026114896892313162675809004027904 rfl
  have hBridge18 : (rup q11EdgeS002G002082E2AtanPositive.hi) = N3.frac (1342521685820) 1099511627776 := root129_rup_cert (1342521685820 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS002G002082E2AtanValue.lo = N3.frac (671260842909) (549755813888) := rfl
  have hBridge20 : q11EdgeS002G002082E2AtanValue.hi = N3.frac (335630421455) (274877906944) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1342521685818 : Int) * 549755813888 = (671260842909 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS002G002082E2AtanPositive.lo) = q11EdgeS002G002082E2AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1342521685820 : Int) * 274877906944 = (335630421455 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS002G002082E2AtanPositive.hi) = q11EdgeS002G002082E2AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS002G002082E2 : EV := ⟨⟨((-4825748191 : Rat) / 8589934592), ((-308847884183 : Rat) / 549755813888)⟩, ⟨((-474676260483 : Rat) / 549755813888), ((-949352520763 : Rat) / 1099511627776)⟩, ⟨((671260842909 : Rat) / 549755813888), ((335630421455 : Rat) / 274877906944)⟩⟩
theorem q11EdgeS002G002082E2AtU_exact : edge q11EdgeS002G002082E2U q11EdgeS002G002082Y = q11EdgeS002G002082E2 := by
  refine q11Edge082_exact q11EdgeS002G002082E2U q11EdgeS002G002082Y q11EdgeS002G002082E2LogArgument q11EdgeS002G002082E2AtanArgument q11EdgeS002G002082E2LogValue q11EdgeS002G002082E2AtanValue q11EdgeS002G002082E2
    q11EdgeS002G002082E2LogArgument_exact q11EdgeS002G002082E2AtanArgument_exact q11EdgeS002G002082E2LogValue_exact q11EdgeS002G002082E2AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G002082E2U = N3.frac (79553538321098716169) (200802930740815405000) := rfl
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
  have hInt18 : (0 : Int) * 200802930740815405000 ≤ (79553538321098716169 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 79553538321098716169 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS002G002082E2U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (40160586148163081 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 40160586148163080 rfl
  have hInt22 : (0 : Int) * 40160586148163081 ≤ (5803894622000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5803894622000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS002G002082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS002G002082E2LogValue.lo = N3.frac (-474676260483) (274877906944) := rfl
  have hBridge25 : q11EdgeS002G002082E2LogValue.hi = N3.frac (-949352520763) (549755813888) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (-474676260483 : Int) * (549755813888 : Int) = (-474676260483 : Int) * 2 * 274877906944 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G002082E2LogValue.lo) = N3.frac (-474676260483) (549755813888) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (-949352520763 : Int) * (1099511627776 : Int) = (-949352520763 : Int) * 2 * 549755813888 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G002082E2LogValue.hi) = N3.frac (-949352520763) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS002G002082E2AtanValue.lo = N3.frac (671260842909) (549755813888) := rfl
  have hBridge37 : q11EdgeS002G002082E2AtanValue.hi = N3.frac (335630421455) (274877906944) := rfl
  have hInt38 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((-474676260483 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (-1024432074371 : Int) * 549755813888 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G002082E2LogValue.lo) - (1 : Rat)) = N3.frac (-1024432074371) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (200802930740815405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (110392578620512667756543344640000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (79553538321098716169 : Int) * (-1024432074371 : Int) * (110392578620512667756543344640000 : Int) = (-81497196285835998480873628204699 : Int) * 200802930740815405000 * 549755813888 := rfl
  have hBridge47 : (q11EdgeS002G002082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G002082E2LogValue.lo) - (1 : Rat))) = N3.frac (-81497196285835998480873628204699) (110392578620512667756543344640000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (40160586148163081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (172488404094551043369598976 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (5803894622000000 : Int) * (671260842909 : Int) * (172488404094551043369598976 : Int) = (30436931219677593245296875 : Int) * 40160586148163081 * 549755813888 := rfl
  have hBridge52 : (q11EdgeS002G002082Y * q11EdgeS002G002082E2AtanValue.lo) = N3.frac (30436931219677593245296875) (172488404094551043369598976) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (110392578620512667756543344640000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (172488404094551043369598976 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (110392578620512667756543344640000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-81497196285835998480873628204699 : Int) * 172488404094551043369598976 + (30436931219677593245296875 : Int) * 110392578620512667756543344640000) * (110392578620512667756543344640000 : Int) = (-62017560305242338803883628204699 : Int) * 110392578620512667756543344640000 * 172488404094551043369598976 := rfl
  have hBridge57 : ((q11EdgeS002G002082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G002082E2LogValue.lo) - (1 : Rat))) + (q11EdgeS002G002082Y * q11EdgeS002G002082E2AtanValue.lo)) = N3.frac (-62017560305242338803883628204699) (110392578620512667756543344640000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((-949352520763 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-2048864148539 : Int) * 1099511627776 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G002082E2LogValue.hi) - (1 : Rat)) = N3.frac (-2048864148539) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (200802930740815405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (220785157241025335513086689280000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (79553538321098716169 : Int) * (-2048864148539 : Int) * (220785157241025335513086689280000 : Int) = (-162994392555522628682564217027091 : Int) * 200802930740815405000 * 1099511627776 := rfl
  have hBridge67 : (q11EdgeS002G002082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G002082E2LogValue.hi) - (1 : Rat))) = N3.frac (-162994392555522628682564217027091) (220785157241025335513086689280000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (40160586148163081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (86244202047275521684799488 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (5803894622000000 : Int) * (335630421455 : Int) * (86244202047275521684799488 : Int) = (15218465609861468086015625 : Int) * 40160586148163081 * 274877906944 := rfl
  have hBridge72 : (q11EdgeS002G002082Y * q11EdgeS002G002082E2AtanValue.hi) = N3.frac (15218465609861468086015625) (86244202047275521684799488) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (220785157241025335513086689280000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (86244202047275521684799488 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (220785157241025335513086689280000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-162994392555522628682564217027091 : Int) * 86244202047275521684799488 + (15218465609861468086015625 : Int) * 220785157241025335513086689280000) * (220785157241025335513086689280000 : Int) = (-124035120594277270382364217027091 : Int) * 220785157241025335513086689280000 * 86244202047275521684799488 := rfl
  have hBridge77 : ((q11EdgeS002G002082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G002082E2LogValue.hi) - (1 : Rat))) + (q11EdgeS002G002082Y * q11EdgeS002G002082E2AtanValue.hi)) = N3.frac (-124035120594277270382364217027091) (220785157241025335513086689280000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (110392578620512667756543344640000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-617695768448 : Int) * 110392578620512667756543344640000 ≤ (-62017560305242338803883628204699 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 40580721185176569799519896600576 rfl
  have hInt80 : (-62017560305242338803883628204699 : Int) * 1099511627776 < ((-617695768448 : Int)+1) * 110392578620512667756543344640000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 69811857435336097957023448039423 rfl
  have hBridge81 : (rdn ((q11EdgeS002G002082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G002082E2LogValue.lo) - (1 : Rat))) + (q11EdgeS002G002082Y * q11EdgeS002G002082E2AtanValue.lo))) = N3.frac (-617695768448) 1099511627776 := root129_rdn_cert (-617695768448 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (220785157241025335513086689280000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-617695768366 : Int)-1) * 220785157241025335513086689280000 < (-124035120594277270382364217027091 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 17796406278700531937221105680383 rfl
  have hInt84 : (-124035120594277270382364217027091 : Int) * 1099511627776 ≤ (-617695768366 : Int) * 220785157241025335513086689280000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 202988750962324803575865583599616 rfl
  have hBridge85 : (rup ((q11EdgeS002G002082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G002082E2LogValue.hi) - (1 : Rat))) + (q11EdgeS002G002082Y * q11EdgeS002G002082E2AtanValue.hi))) = N3.frac (-617695768366) 1099511627776 := root129_rup_cert (-617695768366 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS002G002082E2.g.lo = N3.frac (-4825748191) (8589934592) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (8589934592 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-617695768448 : Int) * 8589934592 = (-4825748191 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS002G002082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G002082E2LogValue.lo) - (1 : Rat))) + (q11EdgeS002G002082Y * q11EdgeS002G002082E2AtanValue.lo))) = q11EdgeS002G002082E2.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS002G002082E2.g.hi = N3.frac (-308847884183) (549755813888) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-617695768366 : Int) * 549755813888 = (-308847884183 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS002G002082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G002082E2LogValue.hi) - (1 : Rat))) + (q11EdgeS002G002082Y * q11EdgeS002G002082E2AtanValue.hi))) = q11EdgeS002G002082E2.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS002G002082E2.l.lo = N3.frac (-474676260483) (549755813888) := rfl
  have hInt97 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (-474676260483 : Int) * 549755813888 = (-474676260483 : Int) * 549755813888 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G002082E2LogValue.lo) = q11EdgeS002G002082E2.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS002G002082E2.l.hi = N3.frac (-949352520763) (1099511627776) := rfl
  have hInt102 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (-949352520763 : Int) * 1099511627776 = (-949352520763 : Int) * 1099511627776 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G002082E2LogValue.hi) = q11EdgeS002G002082E2.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS002G002082E2.a.lo = N3.frac (671260842909) (549755813888) := rfl
  have hInt107 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (671260842909 : Int) * 549755813888 = (671260842909 : Int) * 549755813888 := rfl
  have hBridge110 : q11EdgeS002G002082E2AtanValue.lo = q11EdgeS002G002082E2.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS002G002082E2.a.hi = N3.frac (335630421455) (274877906944) := rfl
  have hInt112 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (335630421455 : Int) * 274877906944 = (335630421455 : Int) * 274877906944 := rfl
  have hBridge115 : q11EdgeS002G002082E2AtanValue.hi = q11EdgeS002G002082E2.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS002G002082E2_exact : edge (q11EdgeS002G002082X - 2) q11EdgeS002G002082Y = q11EdgeS002G002082E2 := by
  rw [q11EdgeS002G002082E2U_exact]
  exact q11EdgeS002G002082E2AtU_exact

end Li2Lean.P0.Q11Data
end
