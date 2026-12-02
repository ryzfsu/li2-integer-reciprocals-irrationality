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
def q11EdgeS002G002082F04U : Rat := ((1384772588136398848669 : Rat) / 200802930740815405000)
def q11EdgeS002G002082F04LogArgument : Rat := ((1918437250673562530433887616662228763071561 : Rat) / 40321816994100708375080764285314025000000)
def q11EdgeS002G002082F04AtanArgument : Rat := ((1384772588136398848669 : Rat) / 29019473110000000000)
theorem q11EdgeS002G002082F04U_exact : q11EdgeS002G002082X + frequencyEdge 4 = q11EdgeS002G002082F04U := by
  have hBridge1 : q11EdgeS002G002082X = N3.frac (481159399802729526169) (200802930740815405000) := rfl
  have hBridge2 : frequencyEdge 4 = N3.frac (9) (2) := by simp only [frequencyEdge, frequencyEdge2Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (200802930740815405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (200802930740815405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((481159399802729526169 : Int) * 2 + (9 : Int) * 200802930740815405000) * (200802930740815405000 : Int) = (1384772588136398848669 : Int) * 200802930740815405000 * 2 := rfl
  have hBridge7 : (q11EdgeS002G002082X + frequencyEdge 4) = N3.frac (1384772588136398848669) (200802930740815405000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge2).trans (N3.add hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS002G002082F04U = N3.frac (1384772588136398848669) (200802930740815405000) := rfl
  have hInt9 : (200802930740815405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (200802930740815405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1384772588136398848669 : Int) * 200802930740815405000 = (1384772588136398848669 : Int) * 200802930740815405000 := rfl
  have hBridge12 : (q11EdgeS002G002082X + frequencyEdge 4) = q11EdgeS002G002082F04U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS002G002082F04LogArgument_exact : q11EdgeS002G002082F04U ^ 2 + q11EdgeS002G002082Y ^ 2 = q11EdgeS002G002082F04LogArgument := by
  have hBridge1 : q11EdgeS002G002082F04U = N3.frac (1384772588136398848669) (200802930740815405000) := rfl
  have hInt2 : (200802930740815405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (200802930740815405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (40321816994100708375080764285314025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1384772588136398848669 : Int) * (1384772588136398848669 : Int) * (40321816994100708375080764285314025000000 : Int) = (1917595120853980517361787616662228763071561 : Int) * 200802930740815405000 * 200802930740815405000 := rfl
  have hBridge6 : (q11EdgeS002G002082F04U * q11EdgeS002G002082F04U) = N3.frac (1917595120853980517361787616662228763071561) (40321816994100708375080764285314025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G002082F04U ^ 2) = (q11EdgeS002G002082F04U * q11EdgeS002G002082F04U) := pow_two q11EdgeS002G002082F04U
  have hBridge8 : (q11EdgeS002G002082F04U ^ 2) = N3.frac (1917595120853980517361787616662228763071561) (40321816994100708375080764285314025000000) := hBridge7.trans hBridge6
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
  have hInt20 : ((1917595120853980517361787616662228763071561 : Int) * 1612872679764028335003230571412561 + (33685192783280522884000000000000 : Int) * 40321816994100708375080764285314025000000) * (40321816994100708375080764285314025000000 : Int) = (1918437250673562530433887616662228763071561 : Int) * 40321816994100708375080764285314025000000 * 1612872679764028335003230571412561 := rfl
  have hBridge21 : ((q11EdgeS002G002082F04U ^ 2) + (q11EdgeS002G002082Y ^ 2)) = N3.frac (1918437250673562530433887616662228763071561) (40321816994100708375080764285314025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS002G002082F04LogArgument = N3.frac (1918437250673562530433887616662228763071561) (40321816994100708375080764285314025000000) := rfl
  have hInt23 : (40321816994100708375080764285314025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (40321816994100708375080764285314025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1918437250673562530433887616662228763071561 : Int) * 40321816994100708375080764285314025000000 = (1918437250673562530433887616662228763071561 : Int) * 40321816994100708375080764285314025000000 := rfl
  have hBridge26 : ((q11EdgeS002G002082F04U ^ 2) + (q11EdgeS002G002082Y ^ 2)) = q11EdgeS002G002082F04LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS002G002082F04AtanArgument_exact : q11EdgeS002G002082F04U / q11EdgeS002G002082Y = q11EdgeS002G002082F04AtanArgument := by
  have hBridge1 : q11EdgeS002G002082F04U = N3.frac (1384772588136398848669) (200802930740815405000) := rfl
  have hBridge2 : q11EdgeS002G002082Y = N3.frac (5803894622000000) (40160586148163081) := rfl
  have hInt3 : (200802930740815405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (40160586148163081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (29019473110000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5803894622000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1384772588136398848669 : Int) * 40160586148163081 * (29019473110000000000 : Int) = (1384772588136398848669 : Int) * 200802930740815405000 * (5803894622000000 : Int) := rfl
  have hBridge8 : (q11EdgeS002G002082F04U / q11EdgeS002G002082Y) = N3.frac (1384772588136398848669) (29019473110000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS002G002082F04AtanArgument = N3.frac (1384772588136398848669) (29019473110000000000) := rfl
  have hInt10 : (29019473110000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (29019473110000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1384772588136398848669 : Int) * 29019473110000000000 = (1384772588136398848669 : Int) * 29019473110000000000 := rfl
  have hBridge13 : (q11EdgeS002G002082F04U / q11EdgeS002G002082Y) = q11EdgeS002G002082F04AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS002G002082F04LogK : Int := 6
def q11EdgeS002G002082F04LogDown : Rat := ((408693152507 : Rat) / 549755813888)
def q11EdgeS002G002082F04LogUp : Rat := ((817386305015 : Rat) / 1099511627776)
def q11EdgeS002G002082F04LogY : Rat := ((-141062661381 : Rat) / 958448966395)
theorem q11EdgeS002G002082F04LogK_exact : logRed q11EdgeS002G002082F04LogArgument = q11EdgeS002G002082F04LogK := by
  have hBridge1 : q11EdgeS002G002082F04LogArgument = N3.frac (1918437250673562530433887616662228763071561) (40321816994100708375080764285314025000000) := rfl
  have hInt2 : (40321816994100708375080764285314025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (10617364490591032138221635498674997706041 : Int) * 1918437250673562530433887616662228763071561 + (-505154505951669370678008667206948744556725 : Int) * 40321816994100708375080764285314025000000 = 1 := rfl
  have hBridge4 : q11EdgeS002G002082F04LogArgument.num = (1918437250673562530433887616662228763071561 : Int) ∧ q11EdgeS002G002082F04LogArgument.den = (40321816994100708375080764285314025000000 : Nat) := N3.canonical hInt2 (10617364490591032138221635498674997706041) (-505154505951669370678008667206948744556725) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 140 ≤ 1918437250673562530433887616662228763071561 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (1918437250673562530433887616662228763071561 : Nat) < 2 ^ (140 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 1918437250673562530433887616662228763071561 = 140 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 134 ≤ 40321816994100708375080764285314025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (40321816994100708375080764285314025000000 : Nat) < 2 ^ (134 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 40321816994100708375080764285314025000000 = 134 := N3.log2 hInt8 hInt9
  have hBridge11 : (64 : Rat) = N3.frac (64) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (64 : Int)
  have hInt12 : 0 ≤ (6 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6 rfl
  have hInt13 : ((2 : Int) ^ 6) = 64 := rfl
  have hBridge14 : pow2z (6 : Int) = (64 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (6 : Int) = (64 : Rat) := hBridge14
  have hBridge16 : pow2z (6 : Int) = N3.frac (64) (1) := hBridge15.trans hBridge11
  have hInt17 : (40321816994100708375080764285314025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (2580596287622445336005168914260097600000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (64 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1918437250673562530433887616662228763071561 : Int) * 1 * (2580596287622445336005168914260097600000000 : Int) = (1918437250673562530433887616662228763071561 : Int) * 40321816994100708375080764285314025000000 * (64 : Int) := rfl
  have hBridge22 : (q11EdgeS002G002082F04LogArgument / pow2z (6 : Int)) = N3.frac (1918437250673562530433887616662228763071561) (2580596287622445336005168914260097600000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (2580596287622445336005168914260097600000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2580596287622445336005168914260097599999999 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (1918437250673562530433887616662228763071561 : Int) * 3 ≤ (4 : Int) * 2580596287622445336005168914260097600000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4567073398469093752719012807053704110785317 rfl
  have hBridge42 : (q11EdgeS002G002082F04LogArgument / pow2z (6 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (2580596287622445336005168914260097600000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2580596287622445336005168914260097599999999 rfl
  have hInt45 : (2 : Int) * 2580596287622445336005168914260097600000000 ≤ (1918437250673562530433887616662228763071561 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 594119176775796919291325021466491089214683 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS002G002082F04LogArgument / pow2z (6 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (140 : Int) - 134 = 6 := rfl
  have he : (Nat.log2 q11EdgeS002G002082F04LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS002G002082F04LogArgument.den : Int) = 6 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 1918437250673562530433887616662228763071561 : Int) - (Nat.log2 40321816994100708375080764285314025000000 : Int)) = 6
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS002G002082F04LogArgument (6) he hBridge42 hBridge46
theorem q11EdgeS002G002082F04LogDown_exact : rdn (q11EdgeS002G002082F04LogArgument / pow2z q11EdgeS002G002082F04LogK) = q11EdgeS002G002082F04LogDown := by
  have hBridge1 : (64 : Rat) = N3.frac (64) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (64 : Int)
  have hInt2 : 0 ≤ (6 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6 rfl
  have hInt3 : ((2 : Int) ^ 6) = 64 := rfl
  have hBridge4 : pow2z (6 : Int) = (64 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (6 : Int) = (64 : Rat) := hBridge4
  have hBridge6 : pow2z (6 : Int) = N3.frac (64) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS002G002082F04LogK = pow2z (6 : Int) := by simp only [q11EdgeS002G002082F04LogK]
  have hBridge8 : pow2z q11EdgeS002G002082F04LogK = N3.frac (64) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G002082F04LogArgument = N3.frac (1918437250673562530433887616662228763071561) (40321816994100708375080764285314025000000) := rfl
  have hInt10 : (40321816994100708375080764285314025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (2580596287622445336005168914260097600000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (64 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1918437250673562530433887616662228763071561 : Int) * 1 * (2580596287622445336005168914260097600000000 : Int) = (1918437250673562530433887616662228763071561 : Int) * 40321816994100708375080764285314025000000 * (64 : Int) := rfl
  have hBridge15 : (q11EdgeS002G002082F04LogArgument / pow2z q11EdgeS002G002082F04LogK) = N3.frac (1918437250673562530433887616662228763071561) (2580596287622445336005168914260097600000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (2580596287622445336005168914260097600000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (817386305014 : Int) * 2580596287622445336005168914260097600000000 ≤ (1918437250673562530433887616662228763071561 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1646713957822598516140896257889706283278336 rfl
  have hInt18 : (1918437250673562530433887616662228763071561 : Int) * 1099511627776 < ((817386305014 : Int)+1) * 2580596287622445336005168914260097600000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 933882329799846819864272656370391316721663 rfl
  have hBridge19 : (rdn (q11EdgeS002G002082F04LogArgument / pow2z q11EdgeS002G002082F04LogK)) = N3.frac (817386305014) 1099511627776 := root129_rdn_cert (817386305014 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS002G002082F04LogDown = N3.frac (408693152507) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (817386305014 : Int) * 549755813888 = (408693152507 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS002G002082F04LogArgument / pow2z q11EdgeS002G002082F04LogK)) = q11EdgeS002G002082F04LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS002G002082F04LogUp_exact : rup (q11EdgeS002G002082F04LogArgument / pow2z q11EdgeS002G002082F04LogK) = q11EdgeS002G002082F04LogUp := by
  have hBridge1 : (64 : Rat) = N3.frac (64) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (64 : Int)
  have hInt2 : 0 ≤ (6 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6 rfl
  have hInt3 : ((2 : Int) ^ 6) = 64 := rfl
  have hBridge4 : pow2z (6 : Int) = (64 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (6 : Int) = (64 : Rat) := hBridge4
  have hBridge6 : pow2z (6 : Int) = N3.frac (64) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS002G002082F04LogK = pow2z (6 : Int) := by simp only [q11EdgeS002G002082F04LogK]
  have hBridge8 : pow2z q11EdgeS002G002082F04LogK = N3.frac (64) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G002082F04LogArgument = N3.frac (1918437250673562530433887616662228763071561) (40321816994100708375080764285314025000000) := rfl
  have hInt10 : (40321816994100708375080764285314025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (2580596287622445336005168914260097600000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (64 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1918437250673562530433887616662228763071561 : Int) * 1 * (2580596287622445336005168914260097600000000 : Int) = (1918437250673562530433887616662228763071561 : Int) * 40321816994100708375080764285314025000000 * (64 : Int) := rfl
  have hBridge15 : (q11EdgeS002G002082F04LogArgument / pow2z q11EdgeS002G002082F04LogK) = N3.frac (1918437250673562530433887616662228763071561) (2580596287622445336005168914260097600000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (2580596287622445336005168914260097600000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((817386305015 : Int)-1) * 2580596287622445336005168914260097600000000 < (1918437250673562530433887616662228763071561 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1646713957822598516140896257889706283278335 rfl
  have hInt18 : (1918437250673562530433887616662228763071561 : Int) * 1099511627776 ≤ (817386305015 : Int) * 2580596287622445336005168914260097600000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 933882329799846819864272656370391316721664 rfl
  have hBridge19 : (rup (q11EdgeS002G002082F04LogArgument / pow2z q11EdgeS002G002082F04LogK)) = N3.frac (817386305015) 1099511627776 := root129_rup_cert (817386305015 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS002G002082F04LogUp = N3.frac (817386305015) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (817386305015 : Int) * 1099511627776 = (817386305015 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS002G002082F04LogArgument / pow2z q11EdgeS002G002082F04LogK)) = q11EdgeS002G002082F04LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS002G002082F04LogY_exact : logCoordinate q11EdgeS002G002082F04LogDown = q11EdgeS002G002082F04LogY := by
  have hBridge1 : q11EdgeS002G002082F04LogDown = N3.frac (408693152507) (549755813888) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((408693152507 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (-141062661381 : Int) * 549755813888 * 1 := rfl
  have hBridge7 : (q11EdgeS002G002082F04LogDown - (1 : Rat)) = N3.frac (-141062661381) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((408693152507 : Int) * 1 + (1 : Int) * 549755813888) * (549755813888 : Int) = (958448966395 : Int) * 549755813888 * 1 := rfl
  have hBridge13 : (q11EdgeS002G002082F04LogDown + (1 : Rat)) = N3.frac (958448966395) (549755813888) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (958448966395 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (958448966395 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-141062661381 : Int) * 549755813888 * (958448966395 : Int) = (-141062661381 : Int) * 549755813888 * (958448966395 : Int) := rfl
  have hBridge19 : ((q11EdgeS002G002082F04LogDown - (1 : Rat)) / (q11EdgeS002G002082F04LogDown + (1 : Rat))) = N3.frac (-141062661381) (958448966395) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS002G002082F04LogDown = ((q11EdgeS002G002082F04LogDown - (1 : Rat)) / (q11EdgeS002G002082F04LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS002G002082F04LogDown = N3.frac (-141062661381) (958448966395) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS002G002082F04LogY = N3.frac (-141062661381) (958448966395) := rfl
  have hInt23 : (958448966395 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (958448966395 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-141062661381 : Int) * 958448966395 = (-141062661381 : Int) * 958448966395 := rfl
  have hBridge26 : logCoordinate q11EdgeS002G002082F04LogDown = q11EdgeS002G002082F04LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS002G002082F04LogH0 : Rat := ((50739513236173705694844238371491004210784732646897846960078458532568298774283074481291756053433694137199615894483232959932 : Rat) / 50371009977988338591902417400736021800023619181691587609077982104237562996232488993118191340401116761973514849125751953125)
def q11EdgeS002G002082F04LogH1 : Rat := ((55556955721740188380148497585610213011344677895146451585886247142063720183126599443560386419747661 : Rat) / 164499251760862714557660363294836404473881282006741340849780909637939828957385951056754796090234375)
def q11EdgeS002G002082F04LogH2 : Rat := ((12125963528957319844452510757578311923119067038382637489923593444071245792 : Rat) / 59690426964303175587225664808928211035711737402037276186829921352761203125)
def q11EdgeS002G002082F04LogH3 : Rat := ((9441741292968456085181032678929429003857897912647 : Rat) / 64978053694013819753300143634661437709503721648125)
def q11EdgeS002G002082F04LogH4 : Rat := ((10283956702943098251700724 : Rat) / 90943817697180740090306475)
def q11EdgeS002G002082F04LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS002G002082F04LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS002G002082F04LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS002G002082F04LogP1 : Rat := ((19898674435890668827161 : Rat) / 918624421183643839296025)
def q11EdgeS002G002082F04LogP2 : Rat := ((395957244305568827267953339617746351291319921 : Rat) / 843870827194984672120781086164434255967580800625)
def q11EdgeS002G002082F04LogP3 : Rat := ((7879024294968938525681296547108232189633328208175546646876705174281 : Rat) / 775200350185755527106826815700366377087165420805678911517271705880015625)
def q11EdgeS002G002082F04LogP4 : Rat := ((156782139318059917488034015949190021923987508190455891432168157632071275427583838371446241 : Rat) / 712117972990747682067793780497127292094724164531347795886497444320085839642363424488116000390625)
def q11EdgeS002G002082F04LogP5 : Rat := ((3119756747652528178063560822633521438453077587483739588448828285130138785994193312265312845873843446742832151801 : Rat) / 654168960753095306388343083126441841558748301060929709208804962392695623327694662248288199225988529376279413625009765625)
def q11EdgeS002G002082F04LogP6 : Rat := ((62079023840710778803409798658717598307377067820044517187839198415426046020846134129996357194258599857391081459416361985663078583866961 : Rat) / 600935582928117999289798385691354093200124058923413468032622197209737104673219341191317829945771189427233043755991588529990141315208750244140625)
theorem q11EdgeS002G002082F04LogH6_exact : hsum (q11EdgeS002G002082F04LogY ^ 2) 6 0 = q11EdgeS002G002082F04LogH6 := by
  have hBridge1 : q11EdgeS002G002082F04LogY = N3.frac (-141062661381) (958448966395) := rfl
  have hInt2 : (958448966395 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (958448966395 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (918624421183643839296025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-141062661381 : Int) * (-141062661381 : Int) * (918624421183643839296025 : Int) = (19898674435890668827161 : Int) * 958448966395 * 958448966395 := rfl
  have hBridge6 : (q11EdgeS002G002082F04LogY * q11EdgeS002G002082F04LogY) = N3.frac (19898674435890668827161) (918624421183643839296025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G002082F04LogY ^ 2) = (q11EdgeS002G002082F04LogY * q11EdgeS002G002082F04LogY) := pow_two q11EdgeS002G002082F04LogY
  have hBridge8 : (q11EdgeS002G002082F04LogY ^ 2) = N3.frac (19898674435890668827161) (918624421183643839296025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G002082F04LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS002G002082F04LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS002G002082F04LogH5_exact : hsum (q11EdgeS002G002082F04LogY ^ 2) 5 1 = q11EdgeS002G002082F04LogH5 := by
  have hBridge1 : q11EdgeS002G002082F04LogY = N3.frac (-141062661381) (958448966395) := rfl
  have hInt2 : (958448966395 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (958448966395 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (918624421183643839296025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-141062661381 : Int) * (-141062661381 : Int) * (918624421183643839296025 : Int) = (19898674435890668827161 : Int) * 958448966395 * 958448966395 := rfl
  have hBridge6 : (q11EdgeS002G002082F04LogY * q11EdgeS002G002082F04LogY) = N3.frac (19898674435890668827161) (918624421183643839296025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G002082F04LogY ^ 2) = (q11EdgeS002G002082F04LogY * q11EdgeS002G002082F04LogY) := pow_two q11EdgeS002G002082F04LogY
  have hBridge8 : (q11EdgeS002G002082F04LogY ^ 2) = N3.frac (19898674435890668827161) (918624421183643839296025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G002082F04LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G002082F04LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (918624421183643839296025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (19898674435890668827161 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 918624421183643839296025 * 1 := rfl
  have hBridge23 : ((q11EdgeS002G002082F04LogY ^ 2) * q11EdgeS002G002082F04LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS002G002082F04LogY ^ 2) * q11EdgeS002G002082F04LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS002G002082F04LogY ^ 2) * q11EdgeS002G002082F04LogH6)) = q11EdgeS002G002082F04LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G002082F04LogY ^ 2) 5 0 q11EdgeS002G002082F04LogH6 q11EdgeS002G002082F04LogH5 q11EdgeS002G002082F04LogH6_exact hBridge32
theorem q11EdgeS002G002082F04LogH4_exact : hsum (q11EdgeS002G002082F04LogY ^ 2) 4 2 = q11EdgeS002G002082F04LogH4 := by
  have hBridge1 : q11EdgeS002G002082F04LogY = N3.frac (-141062661381) (958448966395) := rfl
  have hInt2 : (958448966395 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (958448966395 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (918624421183643839296025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-141062661381 : Int) * (-141062661381 : Int) * (918624421183643839296025 : Int) = (19898674435890668827161 : Int) * 958448966395 * 958448966395 := rfl
  have hBridge6 : (q11EdgeS002G002082F04LogY * q11EdgeS002G002082F04LogY) = N3.frac (19898674435890668827161) (918624421183643839296025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G002082F04LogY ^ 2) = (q11EdgeS002G002082F04LogY * q11EdgeS002G002082F04LogY) := pow_two q11EdgeS002G002082F04LogY
  have hBridge8 : (q11EdgeS002G002082F04LogY ^ 2) = N3.frac (19898674435890668827161) (918624421183643839296025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G002082F04LogH4 = N3.frac (10283956702943098251700724) (90943817697180740090306475) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G002082F04LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (918624421183643839296025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (10104868633020082232256275 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (19898674435890668827161 : Int) * (1 : Int) * (10104868633020082232256275 : Int) = (19898674435890668827161 : Int) * 918624421183643839296025 * 11 := rfl
  have hBridge23 : ((q11EdgeS002G002082F04LogY ^ 2) * q11EdgeS002G002082F04LogH5) = N3.frac (19898674435890668827161) (10104868633020082232256275) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (10104868633020082232256275 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (90943817697180740090306475 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 10104868633020082232256275 + (19898674435890668827161 : Int) * 9) * (90943817697180740090306475 : Int) = (10283956702943098251700724 : Int) * 9 * 10104868633020082232256275 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS002G002082F04LogY ^ 2) * q11EdgeS002G002082F04LogH5)) = N3.frac (10283956702943098251700724) (90943817697180740090306475) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (90943817697180740090306475 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (90943817697180740090306475 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (10283956702943098251700724 : Int) * 90943817697180740090306475 = (10283956702943098251700724 : Int) * 90943817697180740090306475 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS002G002082F04LogY ^ 2) * q11EdgeS002G002082F04LogH5)) = q11EdgeS002G002082F04LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G002082F04LogY ^ 2) 4 1 q11EdgeS002G002082F04LogH5 q11EdgeS002G002082F04LogH4 q11EdgeS002G002082F04LogH5_exact hBridge32
theorem q11EdgeS002G002082F04LogH3_exact : hsum (q11EdgeS002G002082F04LogY ^ 2) 3 3 = q11EdgeS002G002082F04LogH3 := by
  have hBridge1 : q11EdgeS002G002082F04LogY = N3.frac (-141062661381) (958448966395) := rfl
  have hInt2 : (958448966395 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (958448966395 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (918624421183643839296025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-141062661381 : Int) * (-141062661381 : Int) * (918624421183643839296025 : Int) = (19898674435890668827161 : Int) * 958448966395 * 958448966395 := rfl
  have hBridge6 : (q11EdgeS002G002082F04LogY * q11EdgeS002G002082F04LogY) = N3.frac (19898674435890668827161) (918624421183643839296025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G002082F04LogY ^ 2) = (q11EdgeS002G002082F04LogY * q11EdgeS002G002082F04LogY) := pow_two q11EdgeS002G002082F04LogY
  have hBridge8 : (q11EdgeS002G002082F04LogY ^ 2) = N3.frac (19898674435890668827161) (918624421183643839296025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G002082F04LogH3 = N3.frac (9441741292968456085181032678929429003857897912647) (64978053694013819753300143634661437709503721648125) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G002082F04LogH4 = N3.frac (10283956702943098251700724) (90943817697180740090306475) := rfl
  have hInt19 : (918624421183643839296025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (90943817697180740090306475 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (9282579099144831393328591947808776815643388806875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (19898674435890668827161 : Int) * (10283956702943098251700724 : Int) * (9282579099144831393328591947808776815643388806875 : Int) = (22737456260517813121777247302950312602072729396 : Int) * 918624421183643839296025 * 90943817697180740090306475 := rfl
  have hBridge23 : ((q11EdgeS002G002082F04LogY ^ 2) * q11EdgeS002G002082F04LogH4) = N3.frac (22737456260517813121777247302950312602072729396) (9282579099144831393328591947808776815643388806875) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (9282579099144831393328591947808776815643388806875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (64978053694013819753300143634661437709503721648125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 9282579099144831393328591947808776815643388806875 + (22737456260517813121777247302950312602072729396 : Int) * 7) * (64978053694013819753300143634661437709503721648125 : Int) = (9441741292968456085181032678929429003857897912647 : Int) * 7 * 9282579099144831393328591947808776815643388806875 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS002G002082F04LogY ^ 2) * q11EdgeS002G002082F04LogH4)) = N3.frac (9441741292968456085181032678929429003857897912647) (64978053694013819753300143634661437709503721648125) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (64978053694013819753300143634661437709503721648125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (64978053694013819753300143634661437709503721648125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (9441741292968456085181032678929429003857897912647 : Int) * 64978053694013819753300143634661437709503721648125 = (9441741292968456085181032678929429003857897912647 : Int) * 64978053694013819753300143634661437709503721648125 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS002G002082F04LogY ^ 2) * q11EdgeS002G002082F04LogH4)) = q11EdgeS002G002082F04LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G002082F04LogY ^ 2) 3 2 q11EdgeS002G002082F04LogH4 q11EdgeS002G002082F04LogH3 q11EdgeS002G002082F04LogH4_exact hBridge32
theorem q11EdgeS002G002082F04LogH2_exact : hsum (q11EdgeS002G002082F04LogY ^ 2) 2 4 = q11EdgeS002G002082F04LogH2 := by
  have hBridge1 : q11EdgeS002G002082F04LogY = N3.frac (-141062661381) (958448966395) := rfl
  have hInt2 : (958448966395 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (958448966395 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (918624421183643839296025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-141062661381 : Int) * (-141062661381 : Int) * (918624421183643839296025 : Int) = (19898674435890668827161 : Int) * 958448966395 * 958448966395 := rfl
  have hBridge6 : (q11EdgeS002G002082F04LogY * q11EdgeS002G002082F04LogY) = N3.frac (19898674435890668827161) (918624421183643839296025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G002082F04LogY ^ 2) = (q11EdgeS002G002082F04LogY * q11EdgeS002G002082F04LogY) := pow_two q11EdgeS002G002082F04LogY
  have hBridge8 : (q11EdgeS002G002082F04LogY ^ 2) = N3.frac (19898674435890668827161) (918624421183643839296025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G002082F04LogH2 = N3.frac (12125963528957319844452510757578311923119067038382637489923593444071245792) (59690426964303175587225664808928211035711737402037276186829921352761203125) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G002082F04LogH3 = N3.frac (9441741292968456085181032678929429003857897912647) (64978053694013819753300143634661437709503721648125) := rfl
  have hInt19 : (918624421183643839296025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (64978053694013819753300143634661437709503721648125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (59690426964303175587225664808928211035711737402037276186829921352761203125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (19898674435890668827161 : Int) * (9441741292968456085181032678929429003857897912647 : Int) * (59690426964303175587225664808928211035711737402037276186829921352761203125 : Int) = (187878136096684727007377795792669715976719557975182252557609173519005167 : Int) * 918624421183643839296025 * 64978053694013819753300143634661437709503721648125 := rfl
  have hBridge23 : ((q11EdgeS002G002082F04LogY ^ 2) * q11EdgeS002G002082F04LogH3) = N3.frac (187878136096684727007377795792669715976719557975182252557609173519005167) (59690426964303175587225664808928211035711737402037276186829921352761203125) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (59690426964303175587225664808928211035711737402037276186829921352761203125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (59690426964303175587225664808928211035711737402037276186829921352761203125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 59690426964303175587225664808928211035711737402037276186829921352761203125 + (187878136096684727007377795792669715976719557975182252557609173519005167 : Int) * 5) * (59690426964303175587225664808928211035711737402037276186829921352761203125 : Int) = (12125963528957319844452510757578311923119067038382637489923593444071245792 : Int) * 5 * 59690426964303175587225664808928211035711737402037276186829921352761203125 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS002G002082F04LogY ^ 2) * q11EdgeS002G002082F04LogH3)) = N3.frac (12125963528957319844452510757578311923119067038382637489923593444071245792) (59690426964303175587225664808928211035711737402037276186829921352761203125) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (59690426964303175587225664808928211035711737402037276186829921352761203125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (59690426964303175587225664808928211035711737402037276186829921352761203125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (12125963528957319844452510757578311923119067038382637489923593444071245792 : Int) * 59690426964303175587225664808928211035711737402037276186829921352761203125 = (12125963528957319844452510757578311923119067038382637489923593444071245792 : Int) * 59690426964303175587225664808928211035711737402037276186829921352761203125 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS002G002082F04LogY ^ 2) * q11EdgeS002G002082F04LogH3)) = q11EdgeS002G002082F04LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G002082F04LogY ^ 2) 2 3 q11EdgeS002G002082F04LogH3 q11EdgeS002G002082F04LogH2 q11EdgeS002G002082F04LogH3_exact hBridge32
theorem q11EdgeS002G002082F04LogH1_exact : hsum (q11EdgeS002G002082F04LogY ^ 2) 1 5 = q11EdgeS002G002082F04LogH1 := by
  have hBridge1 : q11EdgeS002G002082F04LogY = N3.frac (-141062661381) (958448966395) := rfl
  have hInt2 : (958448966395 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (958448966395 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (918624421183643839296025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-141062661381 : Int) * (-141062661381 : Int) * (918624421183643839296025 : Int) = (19898674435890668827161 : Int) * 958448966395 * 958448966395 := rfl
  have hBridge6 : (q11EdgeS002G002082F04LogY * q11EdgeS002G002082F04LogY) = N3.frac (19898674435890668827161) (918624421183643839296025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G002082F04LogY ^ 2) = (q11EdgeS002G002082F04LogY * q11EdgeS002G002082F04LogY) := pow_two q11EdgeS002G002082F04LogY
  have hBridge8 : (q11EdgeS002G002082F04LogY ^ 2) = N3.frac (19898674435890668827161) (918624421183643839296025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G002082F04LogH1 = N3.frac (55556955721740188380148497585610213011344677895146451585886247142063720183126599443560386419747661) (164499251760862714557660363294836404473881282006741340849780909637939828957385951056754796090234375) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G002082F04LogH2 = N3.frac (12125963528957319844452510757578311923119067038382637489923593444071245792) (59690426964303175587225664808928211035711737402037276186829921352761203125) := rfl
  have hInt19 : (918624421183643839296025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (59690426964303175587225664808928211035711737402037276186829921352761203125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (54833083920287571519220121098278801491293760668913780283260303212646609652461983685584932030078125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (19898674435890668827161 : Int) * (12125963528957319844452510757578311923119067038382637489923593444071245792 : Int) * (54833083920287571519220121098278801491293760668913780283260303212646609652461983685584932030078125 : Int) = (241290600484205620309458829110470506683639075410890434208647976472370176888205252658484796556512 : Int) * 918624421183643839296025 * 59690426964303175587225664808928211035711737402037276186829921352761203125 := rfl
  have hBridge23 : ((q11EdgeS002G002082F04LogY ^ 2) * q11EdgeS002G002082F04LogH2) = N3.frac (241290600484205620309458829110470506683639075410890434208647976472370176888205252658484796556512) (54833083920287571519220121098278801491293760668913780283260303212646609652461983685584932030078125) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (54833083920287571519220121098278801491293760668913780283260303212646609652461983685584932030078125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (164499251760862714557660363294836404473881282006741340849780909637939828957385951056754796090234375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 54833083920287571519220121098278801491293760668913780283260303212646609652461983685584932030078125 + (241290600484205620309458829110470506683639075410890434208647976472370176888205252658484796556512 : Int) * 3) * (164499251760862714557660363294836404473881282006741340849780909637939828957385951056754796090234375 : Int) = (55556955721740188380148497585610213011344677895146451585886247142063720183126599443560386419747661 : Int) * 3 * 54833083920287571519220121098278801491293760668913780283260303212646609652461983685584932030078125 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS002G002082F04LogY ^ 2) * q11EdgeS002G002082F04LogH2)) = N3.frac (55556955721740188380148497585610213011344677895146451585886247142063720183126599443560386419747661) (164499251760862714557660363294836404473881282006741340849780909637939828957385951056754796090234375) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (164499251760862714557660363294836404473881282006741340849780909637939828957385951056754796090234375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (164499251760862714557660363294836404473881282006741340849780909637939828957385951056754796090234375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (55556955721740188380148497585610213011344677895146451585886247142063720183126599443560386419747661 : Int) * 164499251760862714557660363294836404473881282006741340849780909637939828957385951056754796090234375 = (55556955721740188380148497585610213011344677895146451585886247142063720183126599443560386419747661 : Int) * 164499251760862714557660363294836404473881282006741340849780909637939828957385951056754796090234375 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS002G002082F04LogY ^ 2) * q11EdgeS002G002082F04LogH2)) = q11EdgeS002G002082F04LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G002082F04LogY ^ 2) 1 4 q11EdgeS002G002082F04LogH2 q11EdgeS002G002082F04LogH1 q11EdgeS002G002082F04LogH2_exact hBridge32
theorem q11EdgeS002G002082F04LogH0_exact : hsum (q11EdgeS002G002082F04LogY ^ 2) 0 6 = q11EdgeS002G002082F04LogH0 := by
  have hBridge1 : q11EdgeS002G002082F04LogY = N3.frac (-141062661381) (958448966395) := rfl
  have hInt2 : (958448966395 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (958448966395 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (918624421183643839296025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-141062661381 : Int) * (-141062661381 : Int) * (918624421183643839296025 : Int) = (19898674435890668827161 : Int) * 958448966395 * 958448966395 := rfl
  have hBridge6 : (q11EdgeS002G002082F04LogY * q11EdgeS002G002082F04LogY) = N3.frac (19898674435890668827161) (918624421183643839296025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G002082F04LogY ^ 2) = (q11EdgeS002G002082F04LogY * q11EdgeS002G002082F04LogY) := pow_two q11EdgeS002G002082F04LogY
  have hBridge8 : (q11EdgeS002G002082F04LogY ^ 2) = N3.frac (19898674435890668827161) (918624421183643839296025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G002082F04LogH0 = N3.frac (50739513236173705694844238371491004210784732646897846960078458532568298774283074481291756053433694137199615894483232959932) (50371009977988338591902417400736021800023619181691587609077982104237562996232488993118191340401116761973514849125751953125) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G002082F04LogH1 = N3.frac (55556955721740188380148497585610213011344677895146451585886247142063720183126599443560386419747661) (164499251760862714557660363294836404473881282006741340849780909637939828957385951056754796090234375) := rfl
  have hInt19 : (918624421183643839296025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (164499251760862714557660363294836404473881282006741340849780909637939828957385951056754796090234375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (50371009977988338591902417400736021800023619181691587609077982104237562996232488993118191340401116761973514849125751953125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (19898674435890668827161 : Int) * (55556955721740188380148497585610213011344677895146451585886247142063720183126599443560386419747661 : Int) * (50371009977988338591902417400736021800023619181691587609077982104237562996232488993118191340401116761973514849125751953125 : Int) = (368503258185367102941820970754982410761113465206259351000476428330735778050585488173564713032577375226101045357481006807 : Int) * 918624421183643839296025 * 164499251760862714557660363294836404473881282006741340849780909637939828957385951056754796090234375 := rfl
  have hBridge23 : ((q11EdgeS002G002082F04LogY ^ 2) * q11EdgeS002G002082F04LogH1) = N3.frac (368503258185367102941820970754982410761113465206259351000476428330735778050585488173564713032577375226101045357481006807) (50371009977988338591902417400736021800023619181691587609077982104237562996232488993118191340401116761973514849125751953125) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (50371009977988338591902417400736021800023619181691587609077982104237562996232488993118191340401116761973514849125751953125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (50371009977988338591902417400736021800023619181691587609077982104237562996232488993118191340401116761973514849125751953125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 50371009977988338591902417400736021800023619181691587609077982104237562996232488993118191340401116761973514849125751953125 + (368503258185367102941820970754982410761113465206259351000476428330735778050585488173564713032577375226101045357481006807 : Int) * 1) * (50371009977988338591902417400736021800023619181691587609077982104237562996232488993118191340401116761973514849125751953125 : Int) = (50739513236173705694844238371491004210784732646897846960078458532568298774283074481291756053433694137199615894483232959932 : Int) * 1 * 50371009977988338591902417400736021800023619181691587609077982104237562996232488993118191340401116761973514849125751953125 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS002G002082F04LogY ^ 2) * q11EdgeS002G002082F04LogH1)) = N3.frac (50739513236173705694844238371491004210784732646897846960078458532568298774283074481291756053433694137199615894483232959932) (50371009977988338591902417400736021800023619181691587609077982104237562996232488993118191340401116761973514849125751953125) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (50371009977988338591902417400736021800023619181691587609077982104237562996232488993118191340401116761973514849125751953125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (50371009977988338591902417400736021800023619181691587609077982104237562996232488993118191340401116761973514849125751953125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (50739513236173705694844238371491004210784732646897846960078458532568298774283074481291756053433694137199615894483232959932 : Int) * 50371009977988338591902417400736021800023619181691587609077982104237562996232488993118191340401116761973514849125751953125 = (50739513236173705694844238371491004210784732646897846960078458532568298774283074481291756053433694137199615894483232959932 : Int) * 50371009977988338591902417400736021800023619181691587609077982104237562996232488993118191340401116761973514849125751953125 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS002G002082F04LogY ^ 2) * q11EdgeS002G002082F04LogH1)) = q11EdgeS002G002082F04LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G002082F04LogY ^ 2) 0 5 q11EdgeS002G002082F04LogH1 q11EdgeS002G002082F04LogH0 q11EdgeS002G002082F04LogH1_exact hBridge32
theorem q11EdgeS002G002082F04LogP0_exact : (q11EdgeS002G002082F04LogY ^ 2) ^ (0 : Nat) = q11EdgeS002G002082F04LogP0 := by
  have hBridge1 : q11EdgeS002G002082F04LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS002G002082F04LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS002G002082F04LogP1_exact : (q11EdgeS002G002082F04LogY ^ 2) ^ (1 : Nat) = q11EdgeS002G002082F04LogP1 := by
  have hBridge1 : q11EdgeS002G002082F04LogP1 = N3.frac (19898674435890668827161) (918624421183643839296025) := rfl
  have hBridge2 : q11EdgeS002G002082F04LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS002G002082F04LogY = N3.frac (-141062661381) (958448966395) := rfl
  have hInt4 : (958448966395 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (958448966395 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (918624421183643839296025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-141062661381 : Int) * (-141062661381 : Int) * (918624421183643839296025 : Int) = (19898674435890668827161 : Int) * 958448966395 * 958448966395 := rfl
  have hBridge8 : (q11EdgeS002G002082F04LogY * q11EdgeS002G002082F04LogY) = N3.frac (19898674435890668827161) (918624421183643839296025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G002082F04LogY ^ 2) = (q11EdgeS002G002082F04LogY * q11EdgeS002G002082F04LogY) := pow_two q11EdgeS002G002082F04LogY
  have hBridge10 : (q11EdgeS002G002082F04LogY ^ 2) = N3.frac (19898674435890668827161) (918624421183643839296025) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (918624421183643839296025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (918624421183643839296025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (19898674435890668827161 : Int) * (918624421183643839296025 : Int) = (19898674435890668827161 : Int) * 1 * 918624421183643839296025 := rfl
  have hBridge15 : (q11EdgeS002G002082F04LogP0 * (q11EdgeS002G002082F04LogY ^ 2)) = N3.frac (19898674435890668827161) (918624421183643839296025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (918624421183643839296025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (918624421183643839296025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (19898674435890668827161 : Int) * 918624421183643839296025 = (19898674435890668827161 : Int) * 918624421183643839296025 := rfl
  have hBridge19 : (q11EdgeS002G002082F04LogP0 * (q11EdgeS002G002082F04LogY ^ 2)) = q11EdgeS002G002082F04LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G002082F04LogY ^ 2) 0 q11EdgeS002G002082F04LogP0 q11EdgeS002G002082F04LogP1 q11EdgeS002G002082F04LogP0_exact hBridge19
theorem q11EdgeS002G002082F04LogP2_exact : (q11EdgeS002G002082F04LogY ^ 2) ^ (2 : Nat) = q11EdgeS002G002082F04LogP2 := by
  have hBridge1 : q11EdgeS002G002082F04LogP2 = N3.frac (395957244305568827267953339617746351291319921) (843870827194984672120781086164434255967580800625) := rfl
  have hBridge2 : q11EdgeS002G002082F04LogP1 = N3.frac (19898674435890668827161) (918624421183643839296025) := rfl
  have hBridge3 : q11EdgeS002G002082F04LogY = N3.frac (-141062661381) (958448966395) := rfl
  have hInt4 : (958448966395 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (958448966395 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (918624421183643839296025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-141062661381 : Int) * (-141062661381 : Int) * (918624421183643839296025 : Int) = (19898674435890668827161 : Int) * 958448966395 * 958448966395 := rfl
  have hBridge8 : (q11EdgeS002G002082F04LogY * q11EdgeS002G002082F04LogY) = N3.frac (19898674435890668827161) (918624421183643839296025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G002082F04LogY ^ 2) = (q11EdgeS002G002082F04LogY * q11EdgeS002G002082F04LogY) := pow_two q11EdgeS002G002082F04LogY
  have hBridge10 : (q11EdgeS002G002082F04LogY ^ 2) = N3.frac (19898674435890668827161) (918624421183643839296025) := hBridge9.trans hBridge8
  have hInt11 : (918624421183643839296025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (918624421183643839296025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (843870827194984672120781086164434255967580800625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (19898674435890668827161 : Int) * (19898674435890668827161 : Int) * (843870827194984672120781086164434255967580800625 : Int) = (395957244305568827267953339617746351291319921 : Int) * 918624421183643839296025 * 918624421183643839296025 := rfl
  have hBridge15 : (q11EdgeS002G002082F04LogP1 * (q11EdgeS002G002082F04LogY ^ 2)) = N3.frac (395957244305568827267953339617746351291319921) (843870827194984672120781086164434255967580800625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (843870827194984672120781086164434255967580800625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (843870827194984672120781086164434255967580800625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (395957244305568827267953339617746351291319921 : Int) * 843870827194984672120781086164434255967580800625 = (395957244305568827267953339617746351291319921 : Int) * 843870827194984672120781086164434255967580800625 := rfl
  have hBridge19 : (q11EdgeS002G002082F04LogP1 * (q11EdgeS002G002082F04LogY ^ 2)) = q11EdgeS002G002082F04LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G002082F04LogY ^ 2) 1 q11EdgeS002G002082F04LogP1 q11EdgeS002G002082F04LogP2 q11EdgeS002G002082F04LogP1_exact hBridge19
theorem q11EdgeS002G002082F04LogP3_exact : (q11EdgeS002G002082F04LogY ^ 2) ^ (3 : Nat) = q11EdgeS002G002082F04LogP3 := by
  have hBridge1 : q11EdgeS002G002082F04LogP3 = N3.frac (7879024294968938525681296547108232189633328208175546646876705174281) (775200350185755527106826815700366377087165420805678911517271705880015625) := rfl
  have hBridge2 : q11EdgeS002G002082F04LogP2 = N3.frac (395957244305568827267953339617746351291319921) (843870827194984672120781086164434255967580800625) := rfl
  have hBridge3 : q11EdgeS002G002082F04LogY = N3.frac (-141062661381) (958448966395) := rfl
  have hInt4 : (958448966395 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (958448966395 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (918624421183643839296025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-141062661381 : Int) * (-141062661381 : Int) * (918624421183643839296025 : Int) = (19898674435890668827161 : Int) * 958448966395 * 958448966395 := rfl
  have hBridge8 : (q11EdgeS002G002082F04LogY * q11EdgeS002G002082F04LogY) = N3.frac (19898674435890668827161) (918624421183643839296025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G002082F04LogY ^ 2) = (q11EdgeS002G002082F04LogY * q11EdgeS002G002082F04LogY) := pow_two q11EdgeS002G002082F04LogY
  have hBridge10 : (q11EdgeS002G002082F04LogY ^ 2) = N3.frac (19898674435890668827161) (918624421183643839296025) := hBridge9.trans hBridge8
  have hInt11 : (843870827194984672120781086164434255967580800625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (918624421183643839296025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (775200350185755527106826815700366377087165420805678911517271705880015625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (395957244305568827267953339617746351291319921 : Int) * (19898674435890668827161 : Int) * (775200350185755527106826815700366377087165420805678911517271705880015625 : Int) = (7879024294968938525681296547108232189633328208175546646876705174281 : Int) * 843870827194984672120781086164434255967580800625 * 918624421183643839296025 := rfl
  have hBridge15 : (q11EdgeS002G002082F04LogP2 * (q11EdgeS002G002082F04LogY ^ 2)) = N3.frac (7879024294968938525681296547108232189633328208175546646876705174281) (775200350185755527106826815700366377087165420805678911517271705880015625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (775200350185755527106826815700366377087165420805678911517271705880015625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (775200350185755527106826815700366377087165420805678911517271705880015625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (7879024294968938525681296547108232189633328208175546646876705174281 : Int) * 775200350185755527106826815700366377087165420805678911517271705880015625 = (7879024294968938525681296547108232189633328208175546646876705174281 : Int) * 775200350185755527106826815700366377087165420805678911517271705880015625 := rfl
  have hBridge19 : (q11EdgeS002G002082F04LogP2 * (q11EdgeS002G002082F04LogY ^ 2)) = q11EdgeS002G002082F04LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G002082F04LogY ^ 2) 2 q11EdgeS002G002082F04LogP2 q11EdgeS002G002082F04LogP3 q11EdgeS002G002082F04LogP2_exact hBridge19
theorem q11EdgeS002G002082F04LogP4_exact : (q11EdgeS002G002082F04LogY ^ 2) ^ (4 : Nat) = q11EdgeS002G002082F04LogP4 := by
  have hBridge1 : q11EdgeS002G002082F04LogP4 = N3.frac (156782139318059917488034015949190021923987508190455891432168157632071275427583838371446241) (712117972990747682067793780497127292094724164531347795886497444320085839642363424488116000390625) := rfl
  have hBridge2 : q11EdgeS002G002082F04LogP3 = N3.frac (7879024294968938525681296547108232189633328208175546646876705174281) (775200350185755527106826815700366377087165420805678911517271705880015625) := rfl
  have hBridge3 : q11EdgeS002G002082F04LogY = N3.frac (-141062661381) (958448966395) := rfl
  have hInt4 : (958448966395 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (958448966395 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (918624421183643839296025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-141062661381 : Int) * (-141062661381 : Int) * (918624421183643839296025 : Int) = (19898674435890668827161 : Int) * 958448966395 * 958448966395 := rfl
  have hBridge8 : (q11EdgeS002G002082F04LogY * q11EdgeS002G002082F04LogY) = N3.frac (19898674435890668827161) (918624421183643839296025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G002082F04LogY ^ 2) = (q11EdgeS002G002082F04LogY * q11EdgeS002G002082F04LogY) := pow_two q11EdgeS002G002082F04LogY
  have hBridge10 : (q11EdgeS002G002082F04LogY ^ 2) = N3.frac (19898674435890668827161) (918624421183643839296025) := hBridge9.trans hBridge8
  have hInt11 : (775200350185755527106826815700366377087165420805678911517271705880015625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (918624421183643839296025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (712117972990747682067793780497127292094724164531347795886497444320085839642363424488116000390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7879024294968938525681296547108232189633328208175546646876705174281 : Int) * (19898674435890668827161 : Int) * (712117972990747682067793780497127292094724164531347795886497444320085839642363424488116000390625 : Int) = (156782139318059917488034015949190021923987508190455891432168157632071275427583838371446241 : Int) * 775200350185755527106826815700366377087165420805678911517271705880015625 * 918624421183643839296025 := rfl
  have hBridge15 : (q11EdgeS002G002082F04LogP3 * (q11EdgeS002G002082F04LogY ^ 2)) = N3.frac (156782139318059917488034015949190021923987508190455891432168157632071275427583838371446241) (712117972990747682067793780497127292094724164531347795886497444320085839642363424488116000390625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (712117972990747682067793780497127292094724164531347795886497444320085839642363424488116000390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (712117972990747682067793780497127292094724164531347795886497444320085839642363424488116000390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (156782139318059917488034015949190021923987508190455891432168157632071275427583838371446241 : Int) * 712117972990747682067793780497127292094724164531347795886497444320085839642363424488116000390625 = (156782139318059917488034015949190021923987508190455891432168157632071275427583838371446241 : Int) * 712117972990747682067793780497127292094724164531347795886497444320085839642363424488116000390625 := rfl
  have hBridge19 : (q11EdgeS002G002082F04LogP3 * (q11EdgeS002G002082F04LogY ^ 2)) = q11EdgeS002G002082F04LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G002082F04LogY ^ 2) 3 q11EdgeS002G002082F04LogP3 q11EdgeS002G002082F04LogP4 q11EdgeS002G002082F04LogP3_exact hBridge19
theorem q11EdgeS002G002082F04LogP5_exact : (q11EdgeS002G002082F04LogY ^ 2) ^ (5 : Nat) = q11EdgeS002G002082F04LogP5 := by
  have hBridge1 : q11EdgeS002G002082F04LogP5 = N3.frac (3119756747652528178063560822633521438453077587483739588448828285130138785994193312265312845873843446742832151801) (654168960753095306388343083126441841558748301060929709208804962392695623327694662248288199225988529376279413625009765625) := rfl
  have hBridge2 : q11EdgeS002G002082F04LogP4 = N3.frac (156782139318059917488034015949190021923987508190455891432168157632071275427583838371446241) (712117972990747682067793780497127292094724164531347795886497444320085839642363424488116000390625) := rfl
  have hBridge3 : q11EdgeS002G002082F04LogY = N3.frac (-141062661381) (958448966395) := rfl
  have hInt4 : (958448966395 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (958448966395 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (918624421183643839296025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-141062661381 : Int) * (-141062661381 : Int) * (918624421183643839296025 : Int) = (19898674435890668827161 : Int) * 958448966395 * 958448966395 := rfl
  have hBridge8 : (q11EdgeS002G002082F04LogY * q11EdgeS002G002082F04LogY) = N3.frac (19898674435890668827161) (918624421183643839296025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G002082F04LogY ^ 2) = (q11EdgeS002G002082F04LogY * q11EdgeS002G002082F04LogY) := pow_two q11EdgeS002G002082F04LogY
  have hBridge10 : (q11EdgeS002G002082F04LogY ^ 2) = N3.frac (19898674435890668827161) (918624421183643839296025) := hBridge9.trans hBridge8
  have hInt11 : (712117972990747682067793780497127292094724164531347795886497444320085839642363424488116000390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (918624421183643839296025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (654168960753095306388343083126441841558748301060929709208804962392695623327694662248288199225988529376279413625009765625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (156782139318059917488034015949190021923987508190455891432168157632071275427583838371446241 : Int) * (19898674435890668827161 : Int) * (654168960753095306388343083126441841558748301060929709208804962392695623327694662248288199225988529376279413625009765625 : Int) = (3119756747652528178063560822633521438453077587483739588448828285130138785994193312265312845873843446742832151801 : Int) * 712117972990747682067793780497127292094724164531347795886497444320085839642363424488116000390625 * 918624421183643839296025 := rfl
  have hBridge15 : (q11EdgeS002G002082F04LogP4 * (q11EdgeS002G002082F04LogY ^ 2)) = N3.frac (3119756747652528178063560822633521438453077587483739588448828285130138785994193312265312845873843446742832151801) (654168960753095306388343083126441841558748301060929709208804962392695623327694662248288199225988529376279413625009765625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (654168960753095306388343083126441841558748301060929709208804962392695623327694662248288199225988529376279413625009765625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (654168960753095306388343083126441841558748301060929709208804962392695623327694662248288199225988529376279413625009765625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (3119756747652528178063560822633521438453077587483739588448828285130138785994193312265312845873843446742832151801 : Int) * 654168960753095306388343083126441841558748301060929709208804962392695623327694662248288199225988529376279413625009765625 = (3119756747652528178063560822633521438453077587483739588448828285130138785994193312265312845873843446742832151801 : Int) * 654168960753095306388343083126441841558748301060929709208804962392695623327694662248288199225988529376279413625009765625 := rfl
  have hBridge19 : (q11EdgeS002G002082F04LogP4 * (q11EdgeS002G002082F04LogY ^ 2)) = q11EdgeS002G002082F04LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G002082F04LogY ^ 2) 4 q11EdgeS002G002082F04LogP4 q11EdgeS002G002082F04LogP5 q11EdgeS002G002082F04LogP4_exact hBridge19
theorem q11EdgeS002G002082F04LogP6_exact : (q11EdgeS002G002082F04LogY ^ 2) ^ (6 : Nat) = q11EdgeS002G002082F04LogP6 := by
  have hBridge1 : q11EdgeS002G002082F04LogP6 = N3.frac (62079023840710778803409798658717598307377067820044517187839198415426046020846134129996357194258599857391081459416361985663078583866961) (600935582928117999289798385691354093200124058923413468032622197209737104673219341191317829945771189427233043755991588529990141315208750244140625) := rfl
  have hBridge2 : q11EdgeS002G002082F04LogP5 = N3.frac (3119756747652528178063560822633521438453077587483739588448828285130138785994193312265312845873843446742832151801) (654168960753095306388343083126441841558748301060929709208804962392695623327694662248288199225988529376279413625009765625) := rfl
  have hBridge3 : q11EdgeS002G002082F04LogY = N3.frac (-141062661381) (958448966395) := rfl
  have hInt4 : (958448966395 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (958448966395 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (918624421183643839296025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-141062661381 : Int) * (-141062661381 : Int) * (918624421183643839296025 : Int) = (19898674435890668827161 : Int) * 958448966395 * 958448966395 := rfl
  have hBridge8 : (q11EdgeS002G002082F04LogY * q11EdgeS002G002082F04LogY) = N3.frac (19898674435890668827161) (918624421183643839296025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G002082F04LogY ^ 2) = (q11EdgeS002G002082F04LogY * q11EdgeS002G002082F04LogY) := pow_two q11EdgeS002G002082F04LogY
  have hBridge10 : (q11EdgeS002G002082F04LogY ^ 2) = N3.frac (19898674435890668827161) (918624421183643839296025) := hBridge9.trans hBridge8
  have hInt11 : (654168960753095306388343083126441841558748301060929709208804962392695623327694662248288199225988529376279413625009765625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (918624421183643839296025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (600935582928117999289798385691354093200124058923413468032622197209737104673219341191317829945771189427233043755991588529990141315208750244140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3119756747652528178063560822633521438453077587483739588448828285130138785994193312265312845873843446742832151801 : Int) * (19898674435890668827161 : Int) * (600935582928117999289798385691354093200124058923413468032622197209737104673219341191317829945771189427233043755991588529990141315208750244140625 : Int) = (62079023840710778803409798658717598307377067820044517187839198415426046020846134129996357194258599857391081459416361985663078583866961 : Int) * 654168960753095306388343083126441841558748301060929709208804962392695623327694662248288199225988529376279413625009765625 * 918624421183643839296025 := rfl
  have hBridge15 : (q11EdgeS002G002082F04LogP5 * (q11EdgeS002G002082F04LogY ^ 2)) = N3.frac (62079023840710778803409798658717598307377067820044517187839198415426046020846134129996357194258599857391081459416361985663078583866961) (600935582928117999289798385691354093200124058923413468032622197209737104673219341191317829945771189427233043755991588529990141315208750244140625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (600935582928117999289798385691354093200124058923413468032622197209737104673219341191317829945771189427233043755991588529990141315208750244140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (600935582928117999289798385691354093200124058923413468032622197209737104673219341191317829945771189427233043755991588529990141315208750244140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (62079023840710778803409798658717598307377067820044517187839198415426046020846134129996357194258599857391081459416361985663078583866961 : Int) * 600935582928117999289798385691354093200124058923413468032622197209737104673219341191317829945771189427233043755991588529990141315208750244140625 = (62079023840710778803409798658717598307377067820044517187839198415426046020846134129996357194258599857391081459416361985663078583866961 : Int) * 600935582928117999289798385691354093200124058923413468032622197209737104673219341191317829945771189427233043755991588529990141315208750244140625 := rfl
  have hBridge19 : (q11EdgeS002G002082F04LogP5 * (q11EdgeS002G002082F04LogY ^ 2)) = q11EdgeS002G002082F04LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G002082F04LogY ^ 2) 5 q11EdgeS002G002082F04LogP5 q11EdgeS002G002082F04LogP6 q11EdgeS002G002082F04LogP5_exact hBridge19
def q11EdgeS002G002082F04LogPositive : QI := ⟨((2123362295027 : Rat) / 549755813888), ((4246724590125 : Rat) / 1099511627776)⟩
theorem q11EdgeS002G002082F04LogPositive_exact : logPos q11EdgeS002G002082F04LogArgument q11EdgeS002G002082F04LogK = q11EdgeS002G002082F04LogPositive := by
  refine q11LogPos082_exact q11EdgeS002G002082F04LogArgument q11EdgeS002G002082F04LogK q11EdgeS002G002082F04LogDown q11EdgeS002G002082F04LogUp q11EdgeS002G002082F04LogY q11EdgeS002G002082F04LogH0 q11EdgeS002G002082F04LogP6 q11EdgeS002G002082F04LogPositive
    q11EdgeS002G002082F04LogDown_exact q11EdgeS002G002082F04LogUp_exact q11EdgeS002G002082F04LogY_exact q11EdgeS002G002082F04LogH0_exact q11EdgeS002G002082F04LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G002082F04LogDown = N3.frac (408693152507) (549755813888) := rfl
  have hBridge5 : q11EdgeS002G002082F04LogUp = N3.frac (817386305015) (1099511627776) := rfl
  have hBridge6 : q11EdgeS002G002082F04LogY = N3.frac (-141062661381) (958448966395) := rfl
  have hBridge7 : q11EdgeS002G002082F04LogH0 = N3.frac (50739513236173705694844238371491004210784732646897846960078458532568298774283074481291756053433694137199615894483232959932) (50371009977988338591902417400736021800023619181691587609077982104237562996232488993118191340401116761973514849125751953125) := rfl
  have hBridge8 : q11EdgeS002G002082F04LogP6 = N3.frac (62079023840710778803409798658717598307377067820044517187839198415426046020846134129996357194258599857391081459416361985663078583866961) (600935582928117999289798385691354093200124058923413468032622197209737104673219341191317829945771189427233043755991588529990141315208750244140625) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (549755813888 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 549755813887 rfl
  have hInt11 : (0 : Int) * 549755813888 < (408693152507 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 408693152506 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS002G002082F04LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (958448966395 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 958448966394 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-141062661381 : Int) * 1 < (0 : Int) * 958448966395 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 141062661380 rfl
  have hBridge16 : q11EdgeS002G002082F04LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS002G002082F04LogY) = N3.frac (141062661381) (958448966395) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-141062661381) (958448966395))
  have hInt18 : (958448966395 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (50371009977988338591902417400736021800023619181691587609077982104237562996232488993118191340401116761973514849125751953125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (48278042449675154824772161674437302606476825191279397851587381266758799403272728354572344758279289965217224547509761328849808740234375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-141062661381 : Int) * (50739513236173705694844238371491004210784732646897846960078458532568298774283074481291756053433694137199615894483232959932 : Int) * (48278042449675154824772161674437302606476825191279397851587381266758799403272728354572344758279289965217224547509761328849808740234375 : Int) = (-7157450774271138926527764114936482411073571889653966825827507821172132090251930686594061203632374138411714372526753717009026056786092 : Int) * 958448966395 * 50371009977988338591902417400736021800023619181691587609077982104237562996232488993118191340401116761973514849125751953125 := rfl
  have hBridge22 : (q11EdgeS002G002082F04LogY * q11EdgeS002G002082F04LogH0) = N3.frac (-7157450774271138926527764114936482411073571889653966825827507821172132090251930686594061203632374138411714372526753717009026056786092) (48278042449675154824772161674437302606476825191279397851587381266758799403272728354572344758279289965217224547509761328849808740234375) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (48278042449675154824772161674437302606476825191279397851587381266758799403272728354572344758279289965217224547509761328849808740234375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (48278042449675154824772161674437302606476825191279397851587381266758799403272728354572344758279289965217224547509761328849808740234375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-7157450774271138926527764114936482411073571889653966825827507821172132090251930686594061203632374138411714372526753717009026056786092 : Int) * (48278042449675154824772161674437302606476825191279397851587381266758799403272728354572344758279289965217224547509761328849808740234375 : Int) = (-14314901548542277853055528229872964822147143779307933651655015642344264180503861373188122407264748276823428745053507434018052113572184 : Int) * 1 * 48278042449675154824772161674437302606476825191279397851587381266758799403272728354572344758279289965217224547509761328849808740234375 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS002G002082F04LogY * q11EdgeS002G002082F04LogH0)) = N3.frac (-14314901548542277853055528229872964822147143779307933651655015642344264180503861373188122407264748276823428745053507434018052113572184) (48278042449675154824772161674437302606476825191279397851587381266758799403272728354572344758279289965217224547509761328849808740234375) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (958448966395 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (600935582928117999289798385691354093200124058923413468032622197209737104673219341191317829945771189427233043755991588529990141315208750244140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (575966088327431504001902606833817888115611402160917714901089119057206381003727001801941422059458775407701262852719946614883188403101812565156285936279296875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (141062661381 : Int) * (62079023840710778803409798658717598307377067820044517187839198415426046020846134129996357194258599857391081459416361985663078583866961 : Int) * (575966088327431504001902606833817888115611402160917714901089119057206381003727001801941422059458775407701262852719946614883188403101812565156285936279296875 : Int) = (8757032318905210672702188796372068553739110072183611572413795217153716096686340685882583169657224109030333013999037564674511631030018129096533141 : Int) * 958448966395 * 600935582928117999289798385691354093200124058923413468032622197209737104673219341191317829945771189427233043755991588529990141315208750244140625 := rfl
  have hBridge32 : ((-q11EdgeS002G002082F04LogY) * q11EdgeS002G002082F04LogP6) = N3.frac (8757032318905210672702188796372068553739110072183611572413795217153716096686340685882583169657224109030333013999037564674511631030018129096533141) (575966088327431504001902606833817888115611402160917714901089119057206381003727001801941422059458775407701262852719946614883188403101812565156285936279296875) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (958448966395 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (958448966395 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (918624421183643839296025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-141062661381 : Int) * (-141062661381 : Int) * (918624421183643839296025 : Int) = (19898674435890668827161 : Int) * 958448966395 * 958448966395 := rfl
  have hBridge37 : (q11EdgeS002G002082F04LogY * q11EdgeS002G002082F04LogY) = N3.frac (19898674435890668827161) (918624421183643839296025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS002G002082F04LogY ^ 2) = (q11EdgeS002G002082F04LogY * q11EdgeS002G002082F04LogY) := pow_two q11EdgeS002G002082F04LogY
  have hBridge39 : (q11EdgeS002G002082F04LogY ^ 2) = N3.frac (19898674435890668827161) (918624421183643839296025) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (918624421183643839296025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (918624421183643839296025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 918624421183643839296025 - (19898674435890668827161 : Int) * 1) * (918624421183643839296025 : Int) = (898725746747753170468864 : Int) * 1 * 918624421183643839296025 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS002G002082F04LogY ^ 2)) = N3.frac (898725746747753170468864) (918624421183643839296025) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (575966088327431504001902606833817888115611402160917714901089119057206381003727001801941422059458775407701262852719946614883188403101812565156285936279296875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (918624421183643839296025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (563489866910441951731608556707531741906605259133894149950608347777323434600971577160613919207144984998890842248005884374108364829336786517046067200000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (898725746747753170468864 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (8757032318905210672702188796372068553739110072183611572413795217153716096686340685882583169657224109030333013999037564674511631030018129096533141 : Int) * 918624421183643839296025 * (563489866910441951731608556707531741906605259133894149950608347777323434600971577160613919207144984998890842248005884374108364829336786517046067200000000000 : Int) = (8757032318905210672702188796372068553739110072183611572413795217153716096686340685882583169657224109030333013999037564674511631030018129096533141 : Int) * 575966088327431504001902606833817888115611402160917714901089119057206381003727001801941422059458775407701262852719946614883188403101812565156285936279296875 * (898725746747753170468864 : Int) := rfl
  have hBridge50 : (((-q11EdgeS002G002082F04LogY) * q11EdgeS002G002082F04LogP6) / ((1 : Rat) - (q11EdgeS002G002082F04LogY ^ 2))) = N3.frac (8757032318905210672702188796372068553739110072183611572413795217153716096686340685882583169657224109030333013999037564674511631030018129096533141) (563489866910441951731608556707531741906605259133894149950608347777323434600971577160613919207144984998890842248005884374108364829336786517046067200000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (563489866910441951731608556707531741906605259133894149950608347777323434600971577160613919207144984998890842248005884374108364829336786517046067200000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (281744933455220975865804278353765870953302629566947074975304173888661717300485788580306959603572492499445421124002942187054182414668393258523033600000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (8757032318905210672702188796372068553739110072183611572413795217153716096686340685882583169657224109030333013999037564674511631030018129096533141 : Int) * (281744933455220975865804278353765870953302629566947074975304173888661717300485788580306959603572492499445421124002942187054182414668393258523033600000000000 : Int) = (8757032318905210672702188796372068553739110072183611572413795217153716096686340685882583169657224109030333013999037564674511631030018129096533141 : Int) * 1 * 563489866910441951731608556707531741906605259133894149950608347777323434600971577160613919207144984998890842248005884374108364829336786517046067200000000000 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS002G002082F04LogY) * q11EdgeS002G002082F04LogP6) / ((1 : Rat) - (q11EdgeS002G002082F04LogY ^ 2)))) = N3.frac (8757032318905210672702188796372068553739110072183611572413795217153716096686340685882583169657224109030333013999037564674511631030018129096533141) (281744933455220975865804278353765870953302629566947074975304173888661717300485788580306959603572492499445421124002942187054182414668393258523033600000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (6 : Rat) = N3.frac (6) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (6 : Int)
  have hBridge61 : (q11EdgeS002G002082F04LogK : Rat) = (6 : Rat) := by simp only [q11EdgeS002G002082F04LogK, Int.cast_ofNat]
  have hBridge62 : (q11EdgeS002G002082F04LogK : Rat) = N3.frac (6) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (6 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS002G002082F04LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((817386305015 : Int) * 549755813888 - (408693152507 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := rfl
  have hBridge71 : (q11EdgeS002G002082F04LogUp - q11EdgeS002G002082F04LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (817386305014 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (408693152507 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 549755813888 * (817386305014 : Int) = (1 : Int) * 1099511627776 * (408693152507 : Int) := rfl
  have hBridge77 : ((q11EdgeS002G002082F04LogUp - q11EdgeS002G002082F04LogDown) / q11EdgeS002G002082F04LogDown) = N3.frac (1) (817386305014) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (48278042449675154824772161674437302606476825191279397851587381266758799403272728354572344758279289965217224547509761328849808740234375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (281744933455220975865804278353765870953302629566947074975304173888661717300485788580306959603572492499445421124002942187054182414668393258523033600000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (4338871975210403028333385886647994412680860495330984954619684277885390446427481144136727177895016384491459485309645309680634409185893256181254717440000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-14314901548542277853055528229872964822147143779307933651655015642344264180503861373188122407264748276823428745053507434018052113572184 : Int) * 281744933455220975865804278353765870953302629566947074975304173888661717300485788580306959603572492499445421124002942187054182414668393258523033600000000000 - (8757032318905210672702188796372068553739110072183611572413795217153716096686340685882583169657224109030333013999037564674511631030018129096533141 : Int) * 48278042449675154824772161674437302606476825191279397851587381266758799403272728354572344758279289965217224547509761328849808740234375) * (4338871975210403028333385886647994412680860495330984954619684277885390446427481144136727177895016384491459485309645309680634409185893256181254717440000000000 : Int) = (-1286517058518280987101014957471156885286427300313377573171292046507539117449817077381009179420397851797628539957326387315769354672324459612012738788205458269 : Int) * 48278042449675154824772161674437302606476825191279397851587381266758799403272728354572344758279289965217224547509761328849808740234375 * 281744933455220975865804278353765870953302629566947074975304173888661717300485788580306959603572492499445421124002942187054182414668393258523033600000000000 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS002G002082F04LogY * q11EdgeS002G002082F04LogH0)) - ((2 : Rat) * (((-q11EdgeS002G002082F04LogY) * q11EdgeS002G002082F04LogP6) / ((1 : Rat) - (q11EdgeS002G002082F04LogY ^ 2))))) = N3.frac (-1286517058518280987101014957471156885286427300313377573171292046507539117449817077381009179420397851797628539957326387315769354672324459612012738788205458269) (4338871975210403028333385886647994412680860495330984954619684277885390446427481144136727177895016384491459485309645309680634409185893256181254717440000000000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (6 : Int) * (693147180559945309417 : Int) * (500000000000000000000 : Int) = (2079441541679835928251 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS002G002082F04LogK : Rat) * L2.lo) = N3.frac (2079441541679835928251) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (4338871975210403028333385886647994412680860495330984954619684277885390446427481144136727177895016384491459485309645309680634409185893256181254717440000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (211858983164570460367841107746484102181682641373583249737289271381122580391966852741051131733155096898997045181135024886749727011029944149475328000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-1286517058518280987101014957471156885286427300313377573171292046507539117449817077381009179420397851797628539957326387315769354672324459612012738788205458269 : Int) * 500000000000000000000 + (2079441541679835928251 : Int) * 4338871975210403028333385886647994412680860495330984954619684277885390446427481144136727177895016384491459485309645309680634409185893256181254717440000000000) * (211858983164570460367841107746484102181682641373583249737289271381122580391966852741051131733155096898997045181135024886749727011029944149475328000000000000000000000 : Int) = (818278525392950667553471614740451878043397147255151585230595813339031947686884359566426603336756496868530548385771268656745837268484242989893790877288543968964367031 : Int) * 4338871975210403028333385886647994412680860495330984954619684277885390446427481144136727177895016384491459485309645309680634409185893256181254717440000000000 * 500000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS002G002082F04LogY * q11EdgeS002G002082F04LogH0)) - ((2 : Rat) * (((-q11EdgeS002G002082F04LogY) * q11EdgeS002G002082F04LogP6) / ((1 : Rat) - (q11EdgeS002G002082F04LogY ^ 2))))) + ((q11EdgeS002G002082F04LogK : Rat) * L2.lo)) = N3.frac (818278525392950667553471614740451878043397147255151585230595813339031947686884359566426603336756496868530548385771268656745837268484242989893790877288543968964367031) (211858983164570460367841107746484102181682641373583249737289271381122580391966852741051131733155096898997045181135024886749727011029944149475328000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (48278042449675154824772161674437302606476825191279397851587381266758799403272728354572344758279289965217224547509761328849808740234375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (281744933455220975865804278353765870953302629566947074975304173888661717300485788580306959603572492499445421124002942187054182414668393258523033600000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (21694359876052015141666929433239972063404302476654924773098421389426952232137405720683635889475081922457297426548226548403172045929466280906273587200000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-14314901548542277853055528229872964822147143779307933651655015642344264180503861373188122407264748276823428745053507434018052113572184 : Int) * 281744933455220975865804278353765870953302629566947074975304173888661717300485788580306959603572492499445421124002942187054182414668393258523033600000000000 + (8757032318905210672702188796372068553739110072183611572413795217153716096686340685882583169657224109030333013999037564674511631030018129096533141 : Int) * 48278042449675154824772161674437302606476825191279397851587381266758799403272728354572344758279289965217224547509761328849808740234375) * (21694359876052015141666929433239972063404302476654924773098421389426952232137405720683635889475081922457297426548226548403172045929466280906273587200000000000 : Int) = (-6432585291242821958393672343759647351790837944291064914740184050385971123807413108015349431476071450860930186995960652422994988401747506881440902060161187631 : Int) * 48278042449675154824772161674437302606476825191279397851587381266758799403272728354572344758279289965217224547509761328849808740234375 * 281744933455220975865804278353765870953302629566947074975304173888661717300485788580306959603572492499445421124002942187054182414668393258523033600000000000 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS002G002082F04LogY * q11EdgeS002G002082F04LogH0)) + ((2 : Rat) * (((-q11EdgeS002G002082F04LogY) * q11EdgeS002G002082F04LogP6) / ((1 : Rat) - (q11EdgeS002G002082F04LogY ^ 2))))) = N3.frac (-6432585291242821958393672343759647351790837944291064914740184050385971123807413108015349431476071450860930186995960652422994988401747506881440902060161187631) (21694359876052015141666929433239972063404302476654924773098421389426952232137405720683635889475081922457297426548226548403172045929466280906273587200000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (21694359876052015141666929433239972063404302476654924773098421389426952232137405720683635889475081922457297426548226548403172045929466280906273587200000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (817386305014 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (21694359876052015141666929433239972063404302476654924773098421389426952232137405720683635889475081922457297426548226548403172045929466280906273587200000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-6432585291242821958393672343759647351790837944291064914740184050385971123807413108015349431476071450860930186995960652422994988401747506881440902060161187631 : Int) * 817386305014 + (1 : Int) * 21694359876052015141666929433239972063404302476654924773098421389426952232137405720683635889475081922457297426548226548403172045929466280906273587200000000000) * (21694359876052015141666929433239972063404302476654924773098421389426952232137405720683635889475081922457297426548226548403172045929466280906273587200000000000 : Int) = (-6432585291216280823873831765737742322025342544112213903926941943740065144386355559809617503968669196422165825314717905931162307038781051862540217260161187631 : Int) * 21694359876052015141666929433239972063404302476654924773098421389426952232137405720683635889475081922457297426548226548403172045929466280906273587200000000000 * 817386305014 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS002G002082F04LogY * q11EdgeS002G002082F04LogH0)) + ((2 : Rat) * (((-q11EdgeS002G002082F04LogY) * q11EdgeS002G002082F04LogP6) / ((1 : Rat) - (q11EdgeS002G002082F04LogY ^ 2))))) + ((q11EdgeS002G002082F04LogUp - q11EdgeS002G002082F04LogDown) / q11EdgeS002G002082F04LogDown)) = N3.frac (-6432585291216280823873831765737742322025342544112213903926941943740065144386355559809617503968669196422165825314717905931162307038781051862540217260161187631) (21694359876052015141666929433239972063404302476654924773098421389426952232137405720683635889475081922457297426548226548403172045929466280906273587200000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (6 : Int) * (693147180559945309418 : Int) * (250000000000000000000 : Int) = (1039720770839917964127 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS002G002082F04LogK : Rat) * L2.hi) = N3.frac (1039720770839917964127) (250000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (21694359876052015141666929433239972063404302476654924773098421389426952232137405720683635889475081922457297426548226548403172045929466280906273587200000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (211858983164570460367841107746484102181682641373583249737289271381122580391966852741051131733155096898997045181135024886749727011029944149475328000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-6432585291216280823873831765737742322025342544112213903926941943740065144386355559809617503968669196422165825314717905931162307038781051862540217260161187631 : Int) * 250000000000000000000 + (1039720770839917964127 : Int) * 21694359876052015141666929433239972063404302476654924773098421389426952232137405720683635889475081922457297426548226548403172045929466280906273587200000000000) * (211858983164570460367841107746484102181682641373583249737289271381122580391966852741051131733155096898997045181135024886749727011029944149475328000000000000000000000 : Int) = (818278525406379613957391626272427993231451791142398790253153861226312806978889441162442131720800876720972723090934984693683613156005049684111979441316306677943250249 : Int) * 21694359876052015141666929433239972063404302476654924773098421389426952232137405720683635889475081922457297426548226548403172045929466280906273587200000000000 * 250000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS002G002082F04LogY * q11EdgeS002G002082F04LogH0)) + ((2 : Rat) * (((-q11EdgeS002G002082F04LogY) * q11EdgeS002G002082F04LogP6) / ((1 : Rat) - (q11EdgeS002G002082F04LogY ^ 2))))) + ((q11EdgeS002G002082F04LogUp - q11EdgeS002G002082F04LogDown) / q11EdgeS002G002082F04LogDown)) + ((q11EdgeS002G002082F04LogK : Rat) * L2.hi)) = N3.frac (818278525406379613957391626272427993231451791142398790253153861226312806978889441162442131720800876720972723090934984693683613156005049684111979441316306677943250249) (211858983164570460367841107746484102181682641373583249737289271381122580391966852741051131733155096898997045181135024886749727011029944149475328000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (211858983164570460367841107746484102181682641373583249737289271381122580391966852741051131733155096898997045181135024886749727011029944149475328000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (4246724590054 : Int) * 211858983164570460367841107746484102181682641373583249737289271381122580391966852741051131733155096898997045181135024886749727011029944149475328000000000000000000000 ≤ (818278525392950667553471614740451878043397147255151585230595813339031947686884359566426603336756496868530548385771268656745837268484242989893790877288543968964367031 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 130362594765320303388457583957369132188264172888318839519525947875808811260038607891979565667596584208342061387902320770565249526111124855678336552958819196318253056 rfl
  have hInt115 : (818278525392950667553471614740451878043397147255151585230595813339031947686884359566426603336756496868530548385771268656745837268484242989893790877288543968964367031 : Int) * 1099511627776 < ((4246724590054 : Int)+1) * 211858983164570460367841107746484102181682641373583249737289271381122580391966852741051131733155096898997045181135024886749727011029944149475328000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 81496388399250156979383523789114969993418468485264410217763323505313769131928244849071566065558512690654983793232704116184477484918819293796991447041180803681746943 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS002G002082F04LogY * q11EdgeS002G002082F04LogH0)) - ((2 : Rat) * (((-q11EdgeS002G002082F04LogY) * q11EdgeS002G002082F04LogP6) / ((1 : Rat) - (q11EdgeS002G002082F04LogY ^ 2))))) + ((q11EdgeS002G002082F04LogK : Rat) * L2.lo))) = N3.frac (4246724590054) 1099511627776 := root129_rdn_cert (4246724590054 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (211858983164570460367841107746484102181682641373583249737289271381122580391966852741051131733155096898997045181135024886749727011029944149475328000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((4246724590125 : Int)-1) * 211858983164570460367841107746484102181682641373583249737289271381122580391966852741051131733155096898997045181135024886749727011029944149475328000000000000000000000 < (818278525406379613957391626272427993231451791142398790253153861226312806978889441162442131720800876720972723090934984693683613156005049684111979441316306677943250249 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 65516493136141544463329926074319830773661878796693389902412317837750352321092565331767302129894000266479191054940287211169612182493030132678751557802077030107316223 rfl
  have hInt119 : (818278525406379613957391626272427993231451791142398790253153861226312806978889441162442131720800876720972723090934984693683613156005049684111979441316306677943250249 : Int) * 1099511627776 ≤ (4246724590125 : Int) * 211858983164570460367841107746484102181682641373583249737289271381122580391966852741051131733155096898997045181135024886749727011029944149475328000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 146342490028428915904511181672164271408020762576889859834876953543372228070874287409283829603261096632517854126194737675580114828536914016796576442197922969892683776 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS002G002082F04LogY * q11EdgeS002G002082F04LogH0)) + ((2 : Rat) * (((-q11EdgeS002G002082F04LogY) * q11EdgeS002G002082F04LogP6) / ((1 : Rat) - (q11EdgeS002G002082F04LogY ^ 2))))) + ((q11EdgeS002G002082F04LogUp - q11EdgeS002G002082F04LogDown) / q11EdgeS002G002082F04LogDown)) + ((q11EdgeS002G002082F04LogK : Rat) * L2.hi))) = N3.frac (4246724590125) 1099511627776 := root129_rup_cert (4246724590125 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS002G002082F04LogPositive.lo = N3.frac (2123362295027) (549755813888) := rfl
  have hBridge122 : q11EdgeS002G002082F04LogPositive.hi = N3.frac (4246724590125) (1099511627776) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (4246724590054 : Int) * 549755813888 = (2123362295027 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS002G002082F04LogY * q11EdgeS002G002082F04LogH0)) - ((2 : Rat) * (((-q11EdgeS002G002082F04LogY) * q11EdgeS002G002082F04LogP6) / ((1 : Rat) - (q11EdgeS002G002082F04LogY ^ 2))))) + ((q11EdgeS002G002082F04LogK : Rat) * L2.lo))) = q11EdgeS002G002082F04LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (4246724590125 : Int) * 1099511627776 = (4246724590125 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS002G002082F04LogY * q11EdgeS002G002082F04LogH0)) + ((2 : Rat) * (((-q11EdgeS002G002082F04LogY) * q11EdgeS002G002082F04LogP6) / ((1 : Rat) - (q11EdgeS002G002082F04LogY ^ 2))))) + ((q11EdgeS002G002082F04LogUp - q11EdgeS002G002082F04LogDown) / q11EdgeS002G002082F04LogDown)) + ((q11EdgeS002G002082F04LogK : Rat) * L2.hi))) = q11EdgeS002G002082F04LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS002G002082F04LogValue : QI := ⟨((2123362295027 : Rat) / 549755813888), ((4246724590125 : Rat) / 1099511627776)⟩
theorem q11EdgeS002G002082F04LogValue_exact : logI q11EdgeS002G002082F04LogArgument = q11EdgeS002G002082F04LogValue := by
  refine q11LogI082_exact q11EdgeS002G002082F04LogArgument q11EdgeS002G002082F04LogK q11EdgeS002G002082F04LogPositive q11EdgeS002G002082F04LogValue q11EdgeS002G002082F04LogK_exact q11EdgeS002G002082F04LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G002082F04LogArgument = N3.frac (1918437250673562530433887616662228763071561) (40321816994100708375080764285314025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (40321816994100708375080764285314025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 40321816994100708375080764285314024999999 rfl
  have hInt7 : (0 : Int) * 40321816994100708375080764285314025000000 < (1918437250673562530433887616662228763071561 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1918437250673562530433887616662228763071560 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS002G002082F04LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS002G002082F04LogPositive.lo = N3.frac (2123362295027) (549755813888) := rfl
  have hBridge10 : q11EdgeS002G002082F04LogPositive.hi = N3.frac (4246724590125) (1099511627776) := rfl
  have hBridge11 : q11EdgeS002G002082F04LogValue.lo = N3.frac (2123362295027) (549755813888) := rfl
  have hBridge12 : q11EdgeS002G002082F04LogValue.hi = N3.frac (4246724590125) (1099511627776) := rfl
  have hInt13 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (2123362295027 : Int) * 549755813888 = (2123362295027 : Int) * 549755813888 := rfl
  have hBridge16 : q11EdgeS002G002082F04LogPositive.lo = q11EdgeS002G002082F04LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (4246724590125 : Int) * 1099511627776 = (4246724590125 : Int) * 1099511627776 := rfl
  have hBridge20 : q11EdgeS002G002082F04LogPositive.hi = q11EdgeS002G002082F04LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS002G002082F04AtanMagnitude : Rat := ((1384772588136398848669 : Rat) / 29019473110000000000)
def q11EdgeS002G002082F04AtanReduced : Rat := ((29019473110000000000 : Rat) / 1384772588136398848669)
def q11EdgeS002G002082F04AtanRatio : Rat := ((29019473110000000000 : Rat) / 1384772588136398848669)
def q11EdgeS002G002082F04AtanDown : Rat := ((23041507601 : Rat) / 1099511627776)
def q11EdgeS002G002082F04AtanUp : Rat := ((11520753801 : Rat) / 549755813888)
def q11EdgeS002G002082F04AtanIndex : Nat := 0
theorem q11EdgeS002G002082F04AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS002G002082F04AtanArgument = q11EdgeS002G002082F04AtanMagnitude := by
  have hBridge1 : q11EdgeS002G002082F04AtanArgument = N3.frac (1384772588136398848669) (29019473110000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (29019473110000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 29019473109999999999 rfl
  have hInt5 : (0 : Int) * 29019473110000000000 ≤ (1384772588136398848669 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1384772588136398848669 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS002G002082F04AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS002G002082F04AtanMagnitude = N3.frac (1384772588136398848669) (29019473110000000000) := rfl
  have hInt8 : (29019473110000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (29019473110000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1384772588136398848669 : Int) * 29019473110000000000 = (1384772588136398848669 : Int) * 29019473110000000000 := rfl
  have hBridge11 : q11EdgeS002G002082F04AtanArgument = q11EdgeS002G002082F04AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS002G002082F04AtanReduced_exact : q11AtanPArg082 q11EdgeS002G002082F04AtanMagnitude = q11EdgeS002G002082F04AtanReduced := by
  have hBridge1 : q11EdgeS002G002082F04AtanMagnitude = N3.frac (1384772588136398848669) (29019473110000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (29019473110000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 29019473109999999999 rfl
  have hInt5 : (1 : Int) * 29019473110000000000 < (1384772588136398848669 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1355753115026398848668 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS002G002082F04AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (29019473110000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (1384772588136398848669 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1384772588136398848669 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 29019473110000000000 * (1384772588136398848669 : Int) = (29019473110000000000 : Int) * 1 * (1384772588136398848669 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS002G002082F04AtanMagnitude) = N3.frac (29019473110000000000) (1384772588136398848669) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS002G002082F04AtanReduced = N3.frac (29019473110000000000) (1384772588136398848669) := rfl
  have hInt14 : (1384772588136398848669 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1384772588136398848669 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (29019473110000000000 : Int) * 1384772588136398848669 = (29019473110000000000 : Int) * 1384772588136398848669 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS002G002082F04AtanMagnitude) = q11EdgeS002G002082F04AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS002G002082F04AtanIndex_exact : atIdx q11EdgeS002G002082F04AtanReduced = q11EdgeS002G002082F04AtanIndex := by
  have hBridge1 : q11EdgeS002G002082F04AtanReduced = N3.frac (29019473110000000000) (1384772588136398848669) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (1384772588136398848669 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1384772588136398848668 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (29019473110000000000 : Int) * 8 < (1 : Int) * 1384772588136398848669 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1152616803256398848668 rfl
  have hBridge13 : q11EdgeS002G002082F04AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS002G002082F04AtanIndex]
theorem q11EdgeS002G002082F04AtanRatio_exact : (q11EdgeS002G002082F04AtanReduced - (q11EdgeS002G002082F04AtanIndex : Rat) / 4) / (1 + q11EdgeS002G002082F04AtanReduced * ((q11EdgeS002G002082F04AtanIndex : Rat) / 4)) = q11EdgeS002G002082F04AtanRatio := by
  have hBridge1 : q11EdgeS002G002082F04AtanReduced = N3.frac (29019473110000000000) (1384772588136398848669) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS002G002082F04AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS002G002082F04AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS002G002082F04AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS002G002082F04AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (1384772588136398848669 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1384772588136398848669 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((29019473110000000000 : Int) * 1 - (0 : Int) * 1384772588136398848669) * (1384772588136398848669 : Int) = (29019473110000000000 : Int) * 1384772588136398848669 * 1 := rfl
  have hBridge16 : (q11EdgeS002G002082F04AtanReduced - ((q11EdgeS002G002082F04AtanIndex : Rat) / (4 : Rat))) = N3.frac (29019473110000000000) (1384772588136398848669) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (1384772588136398848669 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (29019473110000000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 1384772588136398848669 * 1 := rfl
  have hBridge22 : (q11EdgeS002G002082F04AtanReduced * ((q11EdgeS002G002082F04AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS002G002082F04AtanReduced * ((q11EdgeS002G002082F04AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (1384772588136398848669 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1384772588136398848669 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (29019473110000000000 : Int) * 1 * (1384772588136398848669 : Int) = (29019473110000000000 : Int) * 1384772588136398848669 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS002G002082F04AtanReduced - ((q11EdgeS002G002082F04AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS002G002082F04AtanReduced * ((q11EdgeS002G002082F04AtanIndex : Rat) / (4 : Rat))))) = N3.frac (29019473110000000000) (1384772588136398848669) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS002G002082F04AtanRatio = N3.frac (29019473110000000000) (1384772588136398848669) := rfl
  have hInt35 : (1384772588136398848669 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (1384772588136398848669 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (29019473110000000000 : Int) * 1384772588136398848669 = (29019473110000000000 : Int) * 1384772588136398848669 := rfl
  have hBridge38 : ((q11EdgeS002G002082F04AtanReduced - ((q11EdgeS002G002082F04AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS002G002082F04AtanReduced * ((q11EdgeS002G002082F04AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS002G002082F04AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS002G002082F04AtanDown_exact : rdn q11EdgeS002G002082F04AtanRatio = q11EdgeS002G002082F04AtanDown := by
  have hBridge1 : q11EdgeS002G002082F04AtanRatio = N3.frac (29019473110000000000) (1384772588136398848669) := rfl
  have hInt2 : 0 < (1384772588136398848669 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (23041507601 : Int) * 1384772588136398848669 ≤ (29019473110000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1176684606985587766931 rfl
  have hInt4 : (29019473110000000000 : Int) * 1099511627776 < ((23041507601 : Int)+1) * 1384772588136398848669 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 208087981150811081737 rfl
  have hBridge5 : (rdn q11EdgeS002G002082F04AtanRatio) = N3.frac (23041507601) 1099511627776 := root129_rdn_cert (23041507601 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS002G002082F04AtanDown = N3.frac (23041507601) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (23041507601 : Int) * 1099511627776 = (23041507601 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS002G002082F04AtanRatio) = q11EdgeS002G002082F04AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS002G002082F04AtanUp_exact : rup q11EdgeS002G002082F04AtanRatio = q11EdgeS002G002082F04AtanUp := by
  have hBridge1 : q11EdgeS002G002082F04AtanRatio = N3.frac (29019473110000000000) (1384772588136398848669) := rfl
  have hInt2 : 0 < (1384772588136398848669 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((23041507602 : Int)-1) * 1384772588136398848669 < (29019473110000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1176684606985587766930 rfl
  have hInt4 : (29019473110000000000 : Int) * 1099511627776 ≤ (23041507602 : Int) * 1384772588136398848669 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 208087981150811081738 rfl
  have hBridge5 : (rup q11EdgeS002G002082F04AtanRatio) = N3.frac (23041507602) 1099511627776 := root129_rup_cert (23041507602 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS002G002082F04AtanUp = N3.frac (11520753801) (549755813888) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (23041507602 : Int) * 549755813888 = (11520753801 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS002G002082F04AtanRatio) = q11EdgeS002G002082F04AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS002G002082F04AtanH0 : Rat := ((1278026625778311953000451416237143261244468705677098957714184167353864465751583696877063874686288502802114977271975656396979 : Rat) / (495 * 2 ^ 400))
def q11EdgeS002G002082F04AtanH1 : Rat := ((352345024219298856566776300049787878158758711956362975918528140888089508847521707421816116811360941 : Rat) / (495 * 2 ^ 320))
def q11EdgeS002G002082F04AtanH2 : Rat := ((174863008995910672753867264701438557972098074697982913273976102546048589299 : Rat) / (495 * 2 ^ 240))
def q11EdgeS002G002082F04AtanH3 : Rat := ((144639258781383827843964384534255506158379906663935 : Rat) / (693 * 2 ^ 160))
def q11EdgeS002G002082F04AtanH4 : Rat := ((13293405816108178454791127 : Rat) / (99 * 2 ^ 80))
def q11EdgeS002G002082F04AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS002G002082F04AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS002G002082F04AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS002G002082F04AtanP1 : Rat := ((530911072526940775201 : Rat) / (1 * 2 ^ 80))
def q11EdgeS002G002082F04AtanP2 : Rat := ((281866566931706567962614431513430816590401 : Rat) / (1 * 2 ^ 160))
def q11EdgeS002G002082F04AtanP3 : Rat := ((149646081359199072068710494705549376962202337957100354635445601 : Rat) / (1 * 2 ^ 240))
def q11EdgeS002G002082F04AtanP4 : Rat := ((79448761553866218530612621170139718888521341658755909730413640778347990743005340801 : Rat) / (1 * 2 ^ 320))
def q11EdgeS002G002082F04AtanP5 : Rat := ((42180227207500291826627482033336258293711481179526016095606551311639788952542477244644254922162134276001 : Rat) / (1 * 2 ^ 400))
def q11EdgeS002G002082F04AtanP6 : Rat := ((22393949666164027996862149887536102303280161001319075093381089418251805909097737444618456398540121480434809733476619830251201 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS002G002082F04AtanH6_exact : hsum (-q11EdgeS002G002082F04AtanDown ^ 2) 6 0 = q11EdgeS002G002082F04AtanH6 := by
  have hBridge1 : q11EdgeS002G002082F04AtanDown = N3.frac (23041507601) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (23041507601 : Int) * (23041507601 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (530911072526940775201 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G002082F04AtanDown * q11EdgeS002G002082F04AtanDown) = N3.frac (530911072526940775201) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G002082F04AtanDown ^ 2) = (q11EdgeS002G002082F04AtanDown * q11EdgeS002G002082F04AtanDown) := pow_two q11EdgeS002G002082F04AtanDown
  have hBridge8 : (q11EdgeS002G002082F04AtanDown ^ 2) = N3.frac (530911072526940775201) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G002082F04AtanDown ^ 2)) = N3.frac (-530911072526940775201) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (530911072526940775201) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G002082F04AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS002G002082F04AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS002G002082F04AtanH5_exact : hsum (-q11EdgeS002G002082F04AtanDown ^ 2) 5 1 = q11EdgeS002G002082F04AtanH5 := by
  have hBridge1 : q11EdgeS002G002082F04AtanDown = N3.frac (23041507601) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (23041507601 : Int) * (23041507601 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (530911072526940775201 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G002082F04AtanDown * q11EdgeS002G002082F04AtanDown) = N3.frac (530911072526940775201) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G002082F04AtanDown ^ 2) = (q11EdgeS002G002082F04AtanDown * q11EdgeS002G002082F04AtanDown) := pow_two q11EdgeS002G002082F04AtanDown
  have hBridge8 : (q11EdgeS002G002082F04AtanDown ^ 2) = N3.frac (530911072526940775201) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G002082F04AtanDown ^ 2)) = N3.frac (-530911072526940775201) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (530911072526940775201) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G002082F04AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G002082F04AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-530911072526940775201 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS002G002082F04AtanDown ^ 2)) * q11EdgeS002G002082F04AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS002G002082F04AtanDown ^ 2)) * q11EdgeS002G002082F04AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS002G002082F04AtanDown ^ 2)) * q11EdgeS002G002082F04AtanH6)) = q11EdgeS002G002082F04AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G002082F04AtanDown ^ 2) 5 0 q11EdgeS002G002082F04AtanH6 q11EdgeS002G002082F04AtanH5 q11EdgeS002G002082F04AtanH6_exact hBridge33
private theorem root158SharedFracBridge_3b66c4cd56fb75da : q11EdgeS002G002082F04AtanH4 = N3.frac (13293405816108178454791127) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS002G002082F04AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G002082F04AtanH4_exact : hsum (-q11EdgeS002G002082F04AtanDown ^ 2) 4 2 = q11EdgeS002G002082F04AtanH4 := by
  have hBridge1 : q11EdgeS002G002082F04AtanDown = N3.frac (23041507601) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (23041507601 : Int) * (23041507601 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (530911072526940775201 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G002082F04AtanDown * q11EdgeS002G002082F04AtanDown) = N3.frac (530911072526940775201) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G002082F04AtanDown ^ 2) = (q11EdgeS002G002082F04AtanDown * q11EdgeS002G002082F04AtanDown) := pow_two q11EdgeS002G002082F04AtanDown
  have hBridge8 : (q11EdgeS002G002082F04AtanDown ^ 2) = N3.frac (530911072526940775201) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G002082F04AtanDown ^ 2)) = N3.frac (-530911072526940775201) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (530911072526940775201) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G002082F04AtanH4 = N3.frac (13293405816108178454791127) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_3b66c4cd56fb75da
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G002082F04AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-530911072526940775201 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-530911072526940775201 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS002G002082F04AtanDown ^ 2)) * q11EdgeS002G002082F04AtanH5) = N3.frac (-530911072526940775201) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-530911072526940775201 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13293405816108178454791127 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS002G002082F04AtanDown ^ 2)) * q11EdgeS002G002082F04AtanH5)) = N3.frac (13293405816108178454791127) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (13293405816108178454791127 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13293405816108178454791127 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS002G002082F04AtanDown ^ 2)) * q11EdgeS002G002082F04AtanH5)) = q11EdgeS002G002082F04AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G002082F04AtanDown ^ 2) 4 1 q11EdgeS002G002082F04AtanH5 q11EdgeS002G002082F04AtanH4 q11EdgeS002G002082F04AtanH5_exact hBridge33
private theorem root158SharedFracBridge_93e0f3d56184f102 : q11EdgeS002G002082F04AtanH3 = N3.frac (144639258781383827843964384534255506158379906663935) (((693 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS002G002082F04AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G002082F04AtanH3_exact : hsum (-q11EdgeS002G002082F04AtanDown ^ 2) 3 3 = q11EdgeS002G002082F04AtanH3 := by
  have hBridge1 : q11EdgeS002G002082F04AtanDown = N3.frac (23041507601) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (23041507601 : Int) * (23041507601 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (530911072526940775201 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G002082F04AtanDown * q11EdgeS002G002082F04AtanDown) = N3.frac (530911072526940775201) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G002082F04AtanDown ^ 2) = (q11EdgeS002G002082F04AtanDown * q11EdgeS002G002082F04AtanDown) := pow_two q11EdgeS002G002082F04AtanDown
  have hBridge8 : (q11EdgeS002G002082F04AtanDown ^ 2) = N3.frac (530911072526940775201) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G002082F04AtanDown ^ 2)) = N3.frac (-530911072526940775201) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (530911072526940775201) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G002082F04AtanH3 = N3.frac (144639258781383827843964384534255506158379906663935) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_93e0f3d56184f102
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G002082F04AtanH4 = N3.frac (13293405816108178454791127) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_3b66c4cd56fb75da
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-530911072526940775201 : Int) * (13293405816108178454791127 : Int) * (((99 * 2 ^ 160 : Nat) : Int) : Int) = (-7057616339365865457201986379501826793916441527 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G002082F04AtanDown ^ 2)) * q11EdgeS002G002082F04AtanH4) = N3.frac (-7057616339365865457201986379501826793916441527) (((99 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 160 : Nat) : Int) + (-7057616339365865457201986379501826793916441527 : Int) * 7) * (((693 * 2 ^ 160 : Nat) : Int) : Int) = (144639258781383827843964384534255506158379906663935 : Int) * 7 * ((99 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS002G002082F04AtanDown ^ 2)) * q11EdgeS002G002082F04AtanH4)) = N3.frac (144639258781383827843964384534255506158379906663935) (((693 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (144639258781383827843964384534255506158379906663935 : Int) * ((693 * 2 ^ 160 : Nat) : Int) = (144639258781383827843964384534255506158379906663935 : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS002G002082F04AtanDown ^ 2)) * q11EdgeS002G002082F04AtanH4)) = q11EdgeS002G002082F04AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G002082F04AtanDown ^ 2) 3 2 q11EdgeS002G002082F04AtanH4 q11EdgeS002G002082F04AtanH3 q11EdgeS002G002082F04AtanH4_exact hBridge33
private theorem root158SharedFracBridge_ca5c54028f6356dd : q11EdgeS002G002082F04AtanH2 = N3.frac (174863008995910672753867264701438557972098074697982913273976102546048589299) (((495 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS002G002082F04AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G002082F04AtanH2_exact : hsum (-q11EdgeS002G002082F04AtanDown ^ 2) 2 4 = q11EdgeS002G002082F04AtanH2 := by
  have hBridge1 : q11EdgeS002G002082F04AtanDown = N3.frac (23041507601) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (23041507601 : Int) * (23041507601 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (530911072526940775201 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G002082F04AtanDown * q11EdgeS002G002082F04AtanDown) = N3.frac (530911072526940775201) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G002082F04AtanDown ^ 2) = (q11EdgeS002G002082F04AtanDown * q11EdgeS002G002082F04AtanDown) := pow_two q11EdgeS002G002082F04AtanDown
  have hBridge8 : (q11EdgeS002G002082F04AtanDown ^ 2) = N3.frac (530911072526940775201) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G002082F04AtanDown ^ 2)) = N3.frac (-530911072526940775201) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (530911072526940775201) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G002082F04AtanH2 = N3.frac (174863008995910672753867264701438557972098074697982913273976102546048589299) (((495 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_ca5c54028f6356dd
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G002082F04AtanH3 = N3.frac (144639258781383827843964384534255506158379906663935) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_93e0f3d56184f102
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((99 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-530911072526940775201 : Int) * (144639258781383827843964384534255506158379906663935 : Int) * (((99 * 2 ^ 240 : Nat) : Int) : Int) = (-10970083429875174975837574422075018964566218540672716012582276384153705 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G002082F04AtanDown ^ 2)) * q11EdgeS002G002082F04AtanH3) = N3.frac (-10970083429875174975837574422075018964566218540672716012582276384153705) (((99 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((495 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 240 : Nat) : Int) + (-10970083429875174975837574422075018964566218540672716012582276384153705 : Int) * 5) * (((495 * 2 ^ 240 : Nat) : Int) : Int) = (174863008995910672753867264701438557972098074697982913273976102546048589299 : Int) * 5 * ((99 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS002G002082F04AtanDown ^ 2)) * q11EdgeS002G002082F04AtanH3)) = N3.frac (174863008995910672753867264701438557972098074697982913273976102546048589299) (((495 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((495 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt31 : (((495 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt32 : (174863008995910672753867264701438557972098074697982913273976102546048589299 : Int) * ((495 * 2 ^ 240 : Nat) : Int) = (174863008995910672753867264701438557972098074697982913273976102546048589299 : Int) * ((495 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS002G002082F04AtanDown ^ 2)) * q11EdgeS002G002082F04AtanH3)) = q11EdgeS002G002082F04AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G002082F04AtanDown ^ 2) 2 3 q11EdgeS002G002082F04AtanH3 q11EdgeS002G002082F04AtanH2 q11EdgeS002G002082F04AtanH3_exact hBridge33
private theorem root158SharedFracBridge_37bae694b0f284c0 : q11EdgeS002G002082F04AtanH1 = N3.frac (352345024219298856566776300049787878158758711956362975918528140888089508847521707421816116811360941) (((495 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS002G002082F04AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G002082F04AtanH1_exact : hsum (-q11EdgeS002G002082F04AtanDown ^ 2) 1 5 = q11EdgeS002G002082F04AtanH1 := by
  have hBridge1 : q11EdgeS002G002082F04AtanDown = N3.frac (23041507601) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (23041507601 : Int) * (23041507601 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (530911072526940775201 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G002082F04AtanDown * q11EdgeS002G002082F04AtanDown) = N3.frac (530911072526940775201) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G002082F04AtanDown ^ 2) = (q11EdgeS002G002082F04AtanDown * q11EdgeS002G002082F04AtanDown) := pow_two q11EdgeS002G002082F04AtanDown
  have hBridge8 : (q11EdgeS002G002082F04AtanDown ^ 2) = N3.frac (530911072526940775201) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G002082F04AtanDown ^ 2)) = N3.frac (-530911072526940775201) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (530911072526940775201) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G002082F04AtanH1 = N3.frac (352345024219298856566776300049787878158758711956362975918528140888089508847521707421816116811360941) (((495 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_37bae694b0f284c0
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G002082F04AtanH2 = N3.frac (174863008995910672753867264701438557972098074697982913273976102546048589299) (((495 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_ca5c54028f6356dd
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((495 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt22 : (((495 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt23 : (-530911072526940775201 : Int) * (174863008995910672753867264701438557972098074697982913273976102546048589299 : Int) * (((495 * 2 ^ 320 : Nat) : Int) : Int) = (-92836707651307028402281468188220750687534232484731122733724402576745906283983331972627533174099 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((495 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G002082F04AtanDown ^ 2)) * q11EdgeS002G002082F04AtanH2) = N3.frac (-92836707651307028402281468188220750687534232484731122733724402576745906283983331972627533174099) (((495 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((495 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt27 : (((495 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt28 : ((1 : Int) * ((495 * 2 ^ 320 : Nat) : Int) + (-92836707651307028402281468188220750687534232484731122733724402576745906283983331972627533174099 : Int) * 3) * (((495 * 2 ^ 320 : Nat) : Int) : Int) = (352345024219298856566776300049787878158758711956362975918528140888089508847521707421816116811360941 : Int) * 3 * ((495 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS002G002082F04AtanDown ^ 2)) * q11EdgeS002G002082F04AtanH2)) = N3.frac (352345024219298856566776300049787878158758711956362975918528140888089508847521707421816116811360941) (((495 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((495 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt31 : (((495 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt32 : (352345024219298856566776300049787878158758711956362975918528140888089508847521707421816116811360941 : Int) * ((495 * 2 ^ 320 : Nat) : Int) = (352345024219298856566776300049787878158758711956362975918528140888089508847521707421816116811360941 : Int) * ((495 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS002G002082F04AtanDown ^ 2)) * q11EdgeS002G002082F04AtanH2)) = q11EdgeS002G002082F04AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G002082F04AtanDown ^ 2) 1 4 q11EdgeS002G002082F04AtanH2 q11EdgeS002G002082F04AtanH1 q11EdgeS002G002082F04AtanH2_exact hBridge33
private theorem root158SharedFracBridge_10698a8f4febf3a9 : q11EdgeS002G002082F04AtanH0 = N3.frac (1278026625778311953000451416237143261244468705677098957714184167353864465751583696877063874686288502802114977271975656396979) (((495 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS002G002082F04AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G002082F04AtanH0_exact : hsum (-q11EdgeS002G002082F04AtanDown ^ 2) 0 6 = q11EdgeS002G002082F04AtanH0 := by
  have hBridge1 : q11EdgeS002G002082F04AtanDown = N3.frac (23041507601) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (23041507601 : Int) * (23041507601 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (530911072526940775201 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G002082F04AtanDown * q11EdgeS002G002082F04AtanDown) = N3.frac (530911072526940775201) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G002082F04AtanDown ^ 2) = (q11EdgeS002G002082F04AtanDown * q11EdgeS002G002082F04AtanDown) := pow_two q11EdgeS002G002082F04AtanDown
  have hBridge8 : (q11EdgeS002G002082F04AtanDown ^ 2) = N3.frac (530911072526940775201) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G002082F04AtanDown ^ 2)) = N3.frac (-530911072526940775201) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (530911072526940775201) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G002082F04AtanH0 = N3.frac (1278026625778311953000451416237143261244468705677098957714184167353864465751583696877063874686288502802114977271975656396979) (((495 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_10698a8f4febf3a9
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G002082F04AtanH1 = N3.frac (352345024219298856566776300049787878158758711956362975918528140888089508847521707421816116811360941) (((495 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_37bae694b0f284c0
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((495 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt22 : (((495 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt23 : (-530911072526940775201 : Int) * (352345024219298856566776300049787878158758711956362975918528140888089508847521707421816116811360941 : Int) * (((495 * 2 ^ 400 : Nat) : Int) : Int) = (-187063874707798879228573904347616548735661773366681136992214133756107146752694464610575187379723758657092854534352824141 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((495 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G002082F04AtanDown ^ 2)) * q11EdgeS002G002082F04AtanH1) = N3.frac (-187063874707798879228573904347616548735661773366681136992214133756107146752694464610575187379723758657092854534352824141) (((495 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((495 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt27 : (((495 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt28 : ((1 : Int) * ((495 * 2 ^ 400 : Nat) : Int) + (-187063874707798879228573904347616548735661773366681136992214133756107146752694464610575187379723758657092854534352824141 : Int) * 1) * (((495 * 2 ^ 400 : Nat) : Int) : Int) = (1278026625778311953000451416237143261244468705677098957714184167353864465751583696877063874686288502802114977271975656396979 : Int) * 1 * ((495 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS002G002082F04AtanDown ^ 2)) * q11EdgeS002G002082F04AtanH1)) = N3.frac (1278026625778311953000451416237143261244468705677098957714184167353864465751583696877063874686288502802114977271975656396979) (((495 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((495 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt31 : (((495 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt32 : (1278026625778311953000451416237143261244468705677098957714184167353864465751583696877063874686288502802114977271975656396979 : Int) * ((495 * 2 ^ 400 : Nat) : Int) = (1278026625778311953000451416237143261244468705677098957714184167353864465751583696877063874686288502802114977271975656396979 : Int) * ((495 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS002G002082F04AtanDown ^ 2)) * q11EdgeS002G002082F04AtanH1)) = q11EdgeS002G002082F04AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G002082F04AtanDown ^ 2) 0 5 q11EdgeS002G002082F04AtanH1 q11EdgeS002G002082F04AtanH0 q11EdgeS002G002082F04AtanH1_exact hBridge33
theorem q11EdgeS002G002082F04AtanP0_exact : (q11EdgeS002G002082F04AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS002G002082F04AtanP0 := by
  have hBridge1 : q11EdgeS002G002082F04AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS002G002082F04AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_35e5466d5978d15f : q11EdgeS002G002082F04AtanP1 = N3.frac (530911072526940775201) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS002G002082F04AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G002082F04AtanP1_exact : (q11EdgeS002G002082F04AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS002G002082F04AtanP1 := by
  have hBridge1 : q11EdgeS002G002082F04AtanP1 = N3.frac (530911072526940775201) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_35e5466d5978d15f
  have hBridge2 : q11EdgeS002G002082F04AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS002G002082F04AtanDown = N3.frac (23041507601) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (23041507601 : Int) * (23041507601 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (530911072526940775201 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G002082F04AtanDown * q11EdgeS002G002082F04AtanDown) = N3.frac (530911072526940775201) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G002082F04AtanDown ^ 2) = (q11EdgeS002G002082F04AtanDown * q11EdgeS002G002082F04AtanDown) := pow_two q11EdgeS002G002082F04AtanDown
  have hBridge10 : (q11EdgeS002G002082F04AtanDown ^ 2) = N3.frac (530911072526940775201) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (530911072526940775201 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (530911072526940775201 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G002082F04AtanP0 * (q11EdgeS002G002082F04AtanDown ^ 2)) = N3.frac (530911072526940775201) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (530911072526940775201 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (530911072526940775201 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G002082F04AtanP0 * (q11EdgeS002G002082F04AtanDown ^ 2)) = q11EdgeS002G002082F04AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G002082F04AtanDown ^ 2) 0 q11EdgeS002G002082F04AtanP0 q11EdgeS002G002082F04AtanP1 q11EdgeS002G002082F04AtanP0_exact hBridge19
private theorem root158SharedFracBridge_bcbb363368c14135 : q11EdgeS002G002082F04AtanP2 = N3.frac (281866566931706567962614431513430816590401) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS002G002082F04AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G002082F04AtanP2_exact : (q11EdgeS002G002082F04AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS002G002082F04AtanP2 := by
  have hBridge1 : q11EdgeS002G002082F04AtanP2 = N3.frac (281866566931706567962614431513430816590401) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_bcbb363368c14135
  have hBridge2 : q11EdgeS002G002082F04AtanP1 = N3.frac (530911072526940775201) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_35e5466d5978d15f
  have hBridge3 : q11EdgeS002G002082F04AtanDown = N3.frac (23041507601) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (23041507601 : Int) * (23041507601 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (530911072526940775201 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G002082F04AtanDown * q11EdgeS002G002082F04AtanDown) = N3.frac (530911072526940775201) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G002082F04AtanDown ^ 2) = (q11EdgeS002G002082F04AtanDown * q11EdgeS002G002082F04AtanDown) := pow_two q11EdgeS002G002082F04AtanDown
  have hBridge10 : (q11EdgeS002G002082F04AtanDown ^ 2) = N3.frac (530911072526940775201) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (530911072526940775201 : Int) * (530911072526940775201 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (281866566931706567962614431513430816590401 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G002082F04AtanP1 * (q11EdgeS002G002082F04AtanDown ^ 2)) = N3.frac (281866566931706567962614431513430816590401) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (281866566931706567962614431513430816590401 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (281866566931706567962614431513430816590401 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G002082F04AtanP1 * (q11EdgeS002G002082F04AtanDown ^ 2)) = q11EdgeS002G002082F04AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G002082F04AtanDown ^ 2) 1 q11EdgeS002G002082F04AtanP1 q11EdgeS002G002082F04AtanP2 q11EdgeS002G002082F04AtanP1_exact hBridge19
private theorem root158SharedFracBridge_8caa061020dd5fb1 : q11EdgeS002G002082F04AtanP3 = N3.frac (149646081359199072068710494705549376962202337957100354635445601) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS002G002082F04AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G002082F04AtanP3_exact : (q11EdgeS002G002082F04AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS002G002082F04AtanP3 := by
  have hBridge1 : q11EdgeS002G002082F04AtanP3 = N3.frac (149646081359199072068710494705549376962202337957100354635445601) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_8caa061020dd5fb1
  have hBridge2 : q11EdgeS002G002082F04AtanP2 = N3.frac (281866566931706567962614431513430816590401) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_bcbb363368c14135
  have hBridge3 : q11EdgeS002G002082F04AtanDown = N3.frac (23041507601) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (23041507601 : Int) * (23041507601 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (530911072526940775201 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G002082F04AtanDown * q11EdgeS002G002082F04AtanDown) = N3.frac (530911072526940775201) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G002082F04AtanDown ^ 2) = (q11EdgeS002G002082F04AtanDown * q11EdgeS002G002082F04AtanDown) := pow_two q11EdgeS002G002082F04AtanDown
  have hBridge10 : (q11EdgeS002G002082F04AtanDown ^ 2) = N3.frac (530911072526940775201) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (281866566931706567962614431513430816590401 : Int) * (530911072526940775201 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (149646081359199072068710494705549376962202337957100354635445601 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G002082F04AtanP2 * (q11EdgeS002G002082F04AtanDown ^ 2)) = N3.frac (149646081359199072068710494705549376962202337957100354635445601) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (149646081359199072068710494705549376962202337957100354635445601 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (149646081359199072068710494705549376962202337957100354635445601 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G002082F04AtanP2 * (q11EdgeS002G002082F04AtanDown ^ 2)) = q11EdgeS002G002082F04AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G002082F04AtanDown ^ 2) 2 q11EdgeS002G002082F04AtanP2 q11EdgeS002G002082F04AtanP3 q11EdgeS002G002082F04AtanP2_exact hBridge19
private theorem root158SharedFracBridge_be98e3ec3ffe63da : q11EdgeS002G002082F04AtanP4 = N3.frac (79448761553866218530612621170139718888521341658755909730413640778347990743005340801) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS002G002082F04AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G002082F04AtanP4_exact : (q11EdgeS002G002082F04AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS002G002082F04AtanP4 := by
  have hBridge1 : q11EdgeS002G002082F04AtanP4 = N3.frac (79448761553866218530612621170139718888521341658755909730413640778347990743005340801) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_be98e3ec3ffe63da
  have hBridge2 : q11EdgeS002G002082F04AtanP3 = N3.frac (149646081359199072068710494705549376962202337957100354635445601) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_8caa061020dd5fb1
  have hBridge3 : q11EdgeS002G002082F04AtanDown = N3.frac (23041507601) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (23041507601 : Int) * (23041507601 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (530911072526940775201 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G002082F04AtanDown * q11EdgeS002G002082F04AtanDown) = N3.frac (530911072526940775201) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G002082F04AtanDown ^ 2) = (q11EdgeS002G002082F04AtanDown * q11EdgeS002G002082F04AtanDown) := pow_two q11EdgeS002G002082F04AtanDown
  have hBridge10 : (q11EdgeS002G002082F04AtanDown ^ 2) = N3.frac (530911072526940775201) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (149646081359199072068710494705549376962202337957100354635445601 : Int) * (530911072526940775201 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (79448761553866218530612621170139718888521341658755909730413640778347990743005340801 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G002082F04AtanP3 * (q11EdgeS002G002082F04AtanDown ^ 2)) = N3.frac (79448761553866218530612621170139718888521341658755909730413640778347990743005340801) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (79448761553866218530612621170139718888521341658755909730413640778347990743005340801 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (79448761553866218530612621170139718888521341658755909730413640778347990743005340801 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G002082F04AtanP3 * (q11EdgeS002G002082F04AtanDown ^ 2)) = q11EdgeS002G002082F04AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G002082F04AtanDown ^ 2) 3 q11EdgeS002G002082F04AtanP3 q11EdgeS002G002082F04AtanP4 q11EdgeS002G002082F04AtanP3_exact hBridge19
private theorem root158SharedFracBridge_7d1a9017067460ae : q11EdgeS002G002082F04AtanP5 = N3.frac (42180227207500291826627482033336258293711481179526016095606551311639788952542477244644254922162134276001) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS002G002082F04AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G002082F04AtanP5_exact : (q11EdgeS002G002082F04AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS002G002082F04AtanP5 := by
  have hBridge1 : q11EdgeS002G002082F04AtanP5 = N3.frac (42180227207500291826627482033336258293711481179526016095606551311639788952542477244644254922162134276001) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_7d1a9017067460ae
  have hBridge2 : q11EdgeS002G002082F04AtanP4 = N3.frac (79448761553866218530612621170139718888521341658755909730413640778347990743005340801) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_be98e3ec3ffe63da
  have hBridge3 : q11EdgeS002G002082F04AtanDown = N3.frac (23041507601) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (23041507601 : Int) * (23041507601 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (530911072526940775201 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G002082F04AtanDown * q11EdgeS002G002082F04AtanDown) = N3.frac (530911072526940775201) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G002082F04AtanDown ^ 2) = (q11EdgeS002G002082F04AtanDown * q11EdgeS002G002082F04AtanDown) := pow_two q11EdgeS002G002082F04AtanDown
  have hBridge10 : (q11EdgeS002G002082F04AtanDown ^ 2) = N3.frac (530911072526940775201) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (79448761553866218530612621170139718888521341658755909730413640778347990743005340801 : Int) * (530911072526940775201 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (42180227207500291826627482033336258293711481179526016095606551311639788952542477244644254922162134276001 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G002082F04AtanP4 * (q11EdgeS002G002082F04AtanDown ^ 2)) = N3.frac (42180227207500291826627482033336258293711481179526016095606551311639788952542477244644254922162134276001) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (42180227207500291826627482033336258293711481179526016095606551311639788952542477244644254922162134276001 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (42180227207500291826627482033336258293711481179526016095606551311639788952542477244644254922162134276001 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G002082F04AtanP4 * (q11EdgeS002G002082F04AtanDown ^ 2)) = q11EdgeS002G002082F04AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G002082F04AtanDown ^ 2) 4 q11EdgeS002G002082F04AtanP4 q11EdgeS002G002082F04AtanP5 q11EdgeS002G002082F04AtanP4_exact hBridge19
private theorem root158SharedFracBridge_d6a865c251d9ecbb : q11EdgeS002G002082F04AtanP6 = N3.frac (22393949666164027996862149887536102303280161001319075093381089418251805909097737444618456398540121480434809733476619830251201) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS002G002082F04AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G002082F04AtanP6_exact : (q11EdgeS002G002082F04AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS002G002082F04AtanP6 := by
  have hBridge1 : q11EdgeS002G002082F04AtanP6 = N3.frac (22393949666164027996862149887536102303280161001319075093381089418251805909097737444618456398540121480434809733476619830251201) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_d6a865c251d9ecbb
  have hBridge2 : q11EdgeS002G002082F04AtanP5 = N3.frac (42180227207500291826627482033336258293711481179526016095606551311639788952542477244644254922162134276001) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_7d1a9017067460ae
  have hBridge3 : q11EdgeS002G002082F04AtanDown = N3.frac (23041507601) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (23041507601 : Int) * (23041507601 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (530911072526940775201 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G002082F04AtanDown * q11EdgeS002G002082F04AtanDown) = N3.frac (530911072526940775201) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G002082F04AtanDown ^ 2) = (q11EdgeS002G002082F04AtanDown * q11EdgeS002G002082F04AtanDown) := pow_two q11EdgeS002G002082F04AtanDown
  have hBridge10 : (q11EdgeS002G002082F04AtanDown ^ 2) = N3.frac (530911072526940775201) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (42180227207500291826627482033336258293711481179526016095606551311639788952542477244644254922162134276001 : Int) * (530911072526940775201 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (22393949666164027996862149887536102303280161001319075093381089418251805909097737444618456398540121480434809733476619830251201 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G002082F04AtanP5 * (q11EdgeS002G002082F04AtanDown ^ 2)) = N3.frac (22393949666164027996862149887536102303280161001319075093381089418251805909097737444618456398540121480434809733476619830251201) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (22393949666164027996862149887536102303280161001319075093381089418251805909097737444618456398540121480434809733476619830251201 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (22393949666164027996862149887536102303280161001319075093381089418251805909097737444618456398540121480434809733476619830251201 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G002082F04AtanP5 * (q11EdgeS002G002082F04AtanDown ^ 2)) = q11EdgeS002G002082F04AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G002082F04AtanDown ^ 2) 5 q11EdgeS002G002082F04AtanP5 q11EdgeS002G002082F04AtanP6 q11EdgeS002G002082F04AtanP5_exact hBridge19
def q11EdgeS002G002082F04AtanSeries : QI := ⟨((462800477850206399763912659896708682103012360237936251957829245022919605616315102835789574200744068466800592469562009612686206488928572364129785392616660178657 : Rat) / (6435 * 2 ^ 520)), ((462800477870294851685706900363484096841697836685903516758297448381273233918896895830148872523664825950072420998830826715903411128107081504400780682367707474207 : Rat) / (6435 * 2 ^ 520))⟩
def q11EdgeS002G002082F04AtanShifted : QI := ⟨((462800477850206399763912659896708682103012360237936251957829245022919605616315102835789574200744068466800592469562009612686206488928572364129785392616660178657 : Rat) / (6435 * 2 ^ 520)), ((462800477870294851685706900363484096841697836685903516758297448381273233918896895830148872523664825950072420998830826715903411128107081504400780682367707474207 : Rat) / (6435 * 2 ^ 520))⟩
def q11EdgeS002G002082F04AtanPositive : QI := ⟨((652926295082991126814252055622595356112454236074756931867134394703079630751559390831119465949161848376340673849878126624602402878903772752503495852023281327336282544627999901 : Rat) / (122737884521484375 * 2 ^ 520)), ((652926295083374283629442021306038932897130917699230297234705085692562683083030170705806789028954453761583012159135824059150102979777509276016206333127111451292672633284107107 : Rat) / (122737884521484375 * 2 ^ 520))⟩
def q11EdgeS002G002082F04AtanValue : QI := ⟨((426017672663 : Rat) / 274877906944), ((852035345327 : Rat) / 549755813888)⟩
private theorem root158SharedFracBridge_6ff709899017c415 : q11EdgeS002G002082F04AtanSeries.lo = N3.frac (462800477850206399763912659896708682103012360237936251957829245022919605616315102835789574200744068466800592469562009612686206488928572364129785392616660178657) (((6435 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G002082F04AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_bd692bdd8ef47343 : q11EdgeS002G002082F04AtanSeries.hi = N3.frac (462800477870294851685706900363484096841697836685903516758297448381273233918896895830148872523664825950072420998830826715903411128107081504400780682367707474207) (((6435 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G002082F04AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G002082F04AtanSeries_exact : atser q11EdgeS002G002082F04AtanRatio = q11EdgeS002G002082F04AtanSeries := by
  refine q11Atser082_exact q11EdgeS002G002082F04AtanRatio q11EdgeS002G002082F04AtanDown q11EdgeS002G002082F04AtanUp q11EdgeS002G002082F04AtanH0 q11EdgeS002G002082F04AtanP6 q11EdgeS002G002082F04AtanSeries
    q11EdgeS002G002082F04AtanDown_exact q11EdgeS002G002082F04AtanUp_exact q11EdgeS002G002082F04AtanH0_exact q11EdgeS002G002082F04AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G002082F04AtanDown = N3.frac (23041507601) (1099511627776) := rfl
  have hBridge5 : q11EdgeS002G002082F04AtanUp = N3.frac (11520753801) (549755813888) := rfl
  have hBridge6 : q11EdgeS002G002082F04AtanH0 = N3.frac (1278026625778311953000451416237143261244468705677098957714184167353864465751583696877063874686288502802114977271975656396979) (((495 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_10698a8f4febf3a9
  have hBridge7 : q11EdgeS002G002082F04AtanP6 = N3.frac (22393949666164027996862149887536102303280161001319075093381089418251805909097737444618456398540121480434809733476619830251201) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_d6a865c251d9ecbb
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt10 : (0 : Int) * 1099511627776 ≤ (23041507601 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 23041507601 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS002G002082F04AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((495 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt14 : (((495 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt15 : (23041507601 : Int) * (1278026625778311953000451416237143261244468705677098957714184167353864465751583696877063874686288502802114977271975656396979 : Int) * (((495 * 2 ^ 440 : Nat) : Int) : Int) = (29447660212151357406009056063659351272490354401065507485800552077597924144338919929380547231146628027793842047688169331157955901937379 : Int) * 1099511627776 * ((495 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS002G002082F04AtanDown * q11EdgeS002G002082F04AtanH0) = N3.frac (29447660212151357406009056063659351272490354401065507485800552077597924144338919929380547231146628027793842047688169331157955901937379) (((495 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (23041507601 : Int) * (22393949666164027996862149887536102303280161001319075093381089418251805909097737444618456398540121480434809733476619830251201 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (515990361449329863602476030782864396382943436944397239790430156620309653986452232382078479651849294394902041258890319974520377580878801 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS002G002082F04AtanDown * q11EdgeS002G002082F04AtanP6) = N3.frac (515990361449329863602476030782864396382943436944397239790430156620309653986452232382078479651849294394902041258890319974520377580878801) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (515990361449329863602476030782864396382943436944397239790430156620309653986452232382078479651849294394902041258890319974520377580878801 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (515990361449329863602476030782864396382943436944397239790430156620309653986452232382078479651849294394902041258890319974520377580878801 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS002G002082F04AtanDown * q11EdgeS002G002082F04AtanP6) / (13 : Rat)) = N3.frac (515990361449329863602476030782864396382943436944397239790430156620309653986452232382078479651849294394902041258890319974520377580878801) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((495 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt30 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt32 : ((29447660212151357406009056063659351272490354401065507485800552077597924144338919929380547231146628027793842047688169331157955901937379 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (515990361449329863602476030782864396382943436944397239790430156620309653986452232382078479651849294394902041258890319974520377580878801 : Int) * ((495 * 2 ^ 440 : Nat) : Int)) * (((6435 * 2 ^ 520 : Nat) : Int) : Int) = (462800477850206399763912659896708682103012360237936251957829245022919605616315102835789574200744068466800592469562009612686206488928572364129785392616660178657 : Int) * ((495 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS002G002082F04AtanDown * q11EdgeS002G002082F04AtanH0) - ((q11EdgeS002G002082F04AtanDown * q11EdgeS002G002082F04AtanP6) / (13 : Rat))) = N3.frac (462800477850206399763912659896708682103012360237936251957829245022919605616315102835789574200744068466800592469562009612686206488928572364129785392616660178657) (((6435 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((495 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt35 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt37 : ((29447660212151357406009056063659351272490354401065507485800552077597924144338919929380547231146628027793842047688169331157955901937379 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (515990361449329863602476030782864396382943436944397239790430156620309653986452232382078479651849294394902041258890319974520377580878801 : Int) * ((495 * 2 ^ 440 : Nat) : Int)) * (((6435 * 2 ^ 520 : Nat) : Int) : Int) = (462800477850206399764423490354543518667978811508411287710248359025494558883707628690843680758190656176858850164417340414137159509774873780904560566421730191647 : Int) * ((495 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS002G002082F04AtanDown * q11EdgeS002G002082F04AtanH0) + ((q11EdgeS002G002082F04AtanDown * q11EdgeS002G002082F04AtanP6) / (13 : Rat))) = N3.frac (462800477850206399764423490354543518667978811508411287710248359025494558883707628690843680758190656176858850164417340414137159509774873780904560566421730191647) (((6435 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((11520753801 : Int) * 1099511627776 - (23041507601 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := rfl
  have hBridge43 : (q11EdgeS002G002082F04AtanUp - q11EdgeS002G002082F04AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt47 : ((462800477850206399764423490354543518667978811508411287710248359025494558883707628690843680758190656176858850164417340414137159509774873780904560566421730191647 : Int) * 1099511627776 + (1 : Int) * ((6435 * 2 ^ 520 : Nat) : Int)) * (((6435 * 2 ^ 520 : Nat) : Int) : Int) = (462800477870294851685706900363484096841697836685903516758297448381273233918896895830148872523664825950072420998830826715903411128107081504400780682367707474207 : Int) * ((6435 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS002G002082F04AtanDown * q11EdgeS002G002082F04AtanH0) + ((q11EdgeS002G002082F04AtanDown * q11EdgeS002G002082F04AtanP6) / (13 : Rat))) + (q11EdgeS002G002082F04AtanUp - q11EdgeS002G002082F04AtanDown)) = N3.frac (462800477870294851685706900363484096841697836685903516758297448381273233918896895830148872523664825950072420998830826715903411128107081504400780682367707474207) (((6435 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS002G002082F04AtanSeries.lo = N3.frac (462800477850206399763912659896708682103012360237936251957829245022919605616315102835789574200744068466800592469562009612686206488928572364129785392616660178657) (((6435 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_6ff709899017c415
  have hBridge52 : q11EdgeS002G002082F04AtanSeries.hi = N3.frac (462800477870294851685706900363484096841697836685903516758297448381273233918896895830148872523664825950072420998830826715903411128107081504400780682367707474207) (((6435 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_bd692bdd8ef47343
  have hInt53 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt54 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt55 : (462800477850206399763912659896708682103012360237936251957829245022919605616315102835789574200744068466800592469562009612686206488928572364129785392616660178657 : Int) * ((6435 * 2 ^ 520 : Nat) : Int) = (462800477850206399763912659896708682103012360237936251957829245022919605616315102835789574200744068466800592469562009612686206488928572364129785392616660178657 : Int) * ((6435 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS002G002082F04AtanDown * q11EdgeS002G002082F04AtanH0) - ((q11EdgeS002G002082F04AtanDown * q11EdgeS002G002082F04AtanP6) / (13 : Rat))) = q11EdgeS002G002082F04AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt58 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt59 : (462800477870294851685706900363484096841697836685903516758297448381273233918896895830148872523664825950072420998830826715903411128107081504400780682367707474207 : Int) * ((6435 * 2 ^ 520 : Nat) : Int) = (462800477870294851685706900363484096841697836685903516758297448381273233918896895830148872523664825950072420998830826715903411128107081504400780682367707474207 : Int) * ((6435 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS002G002082F04AtanDown * q11EdgeS002G002082F04AtanH0) + ((q11EdgeS002G002082F04AtanDown * q11EdgeS002G002082F04AtanP6) / (13 : Rat))) + (q11EdgeS002G002082F04AtanUp - q11EdgeS002G002082F04AtanDown)) = q11EdgeS002G002082F04AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_507352cb12e93c1b : q11EdgeS002G002082F04AtanShifted.lo = N3.frac (462800477850206399763912659896708682103012360237936251957829245022919605616315102835789574200744068466800592469562009612686206488928572364129785392616660178657) (((6435 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G002082F04AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_bb559bbaae80de22 : q11EdgeS002G002082F04AtanShifted.hi = N3.frac (462800477870294851685706900363484096841697836685903516758297448381273233918896895830148872523664825950072420998830826715903411128107081504400780682367707474207) (((6435 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G002082F04AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G002082F04AtanShifted_exact : atanS q11EdgeS002G002082F04AtanReduced = q11EdgeS002G002082F04AtanShifted := by
  refine q11AtanS082_exact q11EdgeS002G002082F04AtanReduced q11EdgeS002G002082F04AtanRatio q11EdgeS002G002082F04AtanIndex q11EdgeS002G002082F04AtanSeries q11EdgeS002G002082F04AtanShifted
    q11EdgeS002G002082F04AtanIndex_exact q11EdgeS002G002082F04AtanRatio_exact q11EdgeS002G002082F04AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G002082F04AtanSeries.lo = N3.frac (462800477850206399763912659896708682103012360237936251957829245022919605616315102835789574200744068466800592469562009612686206488928572364129785392616660178657) (((6435 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_6ff709899017c415
  have hBridge5 : q11EdgeS002G002082F04AtanSeries.hi = N3.frac (462800477870294851685706900363484096841697836685903516758297448381273233918896895830148872523664825950072420998830826715903411128107081504400780682367707474207) (((6435 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_bd692bdd8ef47343
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt8 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt9 : ((0 : Int) * ((6435 * 2 ^ 520 : Nat) : Int) + (462800477850206399763912659896708682103012360237936251957829245022919605616315102835789574200744068466800592469562009612686206488928572364129785392616660178657 : Int) * 1) * (((6435 * 2 ^ 520 : Nat) : Int) : Int) = (462800477850206399763912659896708682103012360237936251957829245022919605616315102835789574200744068466800592469562009612686206488928572364129785392616660178657 : Int) * 1 * ((6435 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS002G002082F04AtanSeries.lo) = N3.frac (462800477850206399763912659896708682103012360237936251957829245022919605616315102835789574200744068466800592469562009612686206488928572364129785392616660178657) (((6435 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt13 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt14 : ((0 : Int) * ((6435 * 2 ^ 520 : Nat) : Int) + (462800477870294851685706900363484096841697836685903516758297448381273233918896895830148872523664825950072420998830826715903411128107081504400780682367707474207 : Int) * 1) * (((6435 * 2 ^ 520 : Nat) : Int) : Int) = (462800477870294851685706900363484096841697836685903516758297448381273233918896895830148872523664825950072420998830826715903411128107081504400780682367707474207 : Int) * 1 * ((6435 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS002G002082F04AtanSeries.hi) = N3.frac (462800477870294851685706900363484096841697836685903516758297448381273233918896895830148872523664825950072420998830826715903411128107081504400780682367707474207) (((6435 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS002G002082F04AtanShifted.lo = N3.frac (462800477850206399763912659896708682103012360237936251957829245022919605616315102835789574200744068466800592469562009612686206488928572364129785392616660178657) (((6435 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_507352cb12e93c1b
  have hBridge17 : q11EdgeS002G002082F04AtanShifted.hi = N3.frac (462800477870294851685706900363484096841697836685903516758297448381273233918896895830148872523664825950072420998830826715903411128107081504400780682367707474207) (((6435 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_bb559bbaae80de22
  have hInt18 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt19 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt20 : (462800477850206399763912659896708682103012360237936251957829245022919605616315102835789574200744068466800592469562009612686206488928572364129785392616660178657 : Int) * ((6435 * 2 ^ 520 : Nat) : Int) = (462800477850206399763912659896708682103012360237936251957829245022919605616315102835789574200744068466800592469562009612686206488928572364129785392616660178657 : Int) * ((6435 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS002G002082F04AtanSeries.lo) = q11EdgeS002G002082F04AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt23 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt24 : (462800477870294851685706900363484096841697836685903516758297448381273233918896895830148872523664825950072420998830826715903411128107081504400780682367707474207 : Int) * ((6435 * 2 ^ 520 : Nat) : Int) = (462800477870294851685706900363484096841697836685903516758297448381273233918896895830148872523664825950072420998830826715903411128107081504400780682367707474207 : Int) * ((6435 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS002G002082F04AtanSeries.hi) = q11EdgeS002G002082F04AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS002G002082F04AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_2e378c92b9d64216 : q11EdgeS002G002082F04AtanPositive.lo = N3.frac (652926295082991126814252055622595356112454236074756931867134394703079630751559390831119465949161848376340673849878126624602402878903772752503495852023281327336282544627999901) (((122737884521484375 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G002082F04AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_f8f232cce08de232 : q11EdgeS002G002082F04AtanPositive.hi = N3.frac (652926295083374283629442021306038932897130917699230297234705085692562683083030170705806789028954453761583012159135824059150102979777509276016206333127111451292672633284107107) (((122737884521484375 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G002082F04AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G002082F04AtanPositive_exact : atanP q11EdgeS002G002082F04AtanMagnitude = q11EdgeS002G002082F04AtanPositive := by
  refine q11AtanP082_exact q11EdgeS002G002082F04AtanMagnitude q11EdgeS002G002082F04AtanReduced q11EdgeS002G002082F04AtanShifted q11EdgeS002G002082F04AtanPositive
    q11EdgeS002G002082F04AtanReduced_exact q11EdgeS002G002082F04AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G002082F04AtanMagnitude = N3.frac (1384772588136398848669) (29019473110000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (29019473110000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 29019473109999999999 rfl
  have hInt7 : (1 : Int) * 29019473110000000000 < (1384772588136398848669 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1355753115026398848668 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS002G002082F04AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS002G002082F04AtanShifted.lo = N3.frac (462800477850206399763912659896708682103012360237936251957829245022919605616315102835789574200744068466800592469562009612686206488928572364129785392616660178657) (((6435 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_507352cb12e93c1b
  have hBridge24 : q11EdgeS002G002082F04AtanShifted.hi = N3.frac (462800477870294851685706900363484096841697836685903516758297448381273233918896895830148872523664825950072420998830826715903411128107081504400780682367707474207) (((6435 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_bb559bbaae80de22
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt32 : (((122737884521484375 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 122737884521484375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 122737884521484374)
  have hInt33 : ((157079632679489661923 : Int) * ((6435 * 2 ^ 520 : Nat) : Int) - (462800477870294851685706900363484096841697836685903516758297448381273233918896895830148872523664825950072420998830826715903411128107081504400780682367707474207 : Int) * 100000000000000000000) * (((122737884521484375 * 2 ^ 520 : Nat) : Int) : Int) = (652926295082991126814252055622595356112454236074756931867134394703079630751559390831119465949161848376340673849878126624602402878903772752503495852023281327336282544627999901 : Int) * 100000000000000000000 * ((6435 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS002G002082F04AtanShifted.hi) = N3.frac (652926295082991126814252055622595356112454236074756931867134394703079630751559390831119465949161848376340673849878126624602402878903772752503495852023281327336282544627999901) (((122737884521484375 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt42 : (((122737884521484375 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 122737884521484375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 122737884521484374)
  have hInt43 : ((314159265358979323847 : Int) * ((6435 * 2 ^ 520 : Nat) : Int) - (462800477850206399763912659896708682103012360237936251957829245022919605616315102835789574200744068466800592469562009612686206488928572364129785392616660178657 : Int) * 200000000000000000000) * (((122737884521484375 * 2 ^ 520 : Nat) : Int) : Int) = (652926295083374283629442021306038932897130917699230297234705085692562683083030170705806789028954453761583012159135824059150102979777509276016206333127111451292672633284107107 : Int) * 200000000000000000000 * ((6435 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS002G002082F04AtanShifted.lo) = N3.frac (652926295083374283629442021306038932897130917699230297234705085692562683083030170705806789028954453761583012159135824059150102979777509276016206333127111451292672633284107107) (((122737884521484375 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS002G002082F04AtanPositive.lo = N3.frac (652926295082991126814252055622595356112454236074756931867134394703079630751559390831119465949161848376340673849878126624602402878903772752503495852023281327336282544627999901) (((122737884521484375 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_2e378c92b9d64216
  have hBridge46 : q11EdgeS002G002082F04AtanPositive.hi = N3.frac (652926295083374283629442021306038932897130917699230297234705085692562683083030170705806789028954453761583012159135824059150102979777509276016206333127111451292672633284107107) (((122737884521484375 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_f8f232cce08de232
  have hInt47 : (((122737884521484375 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 122737884521484375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 122737884521484374)
  have hInt48 : (((122737884521484375 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 122737884521484375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 122737884521484374)
  have hInt49 : (652926295082991126814252055622595356112454236074756931867134394703079630751559390831119465949161848376340673849878126624602402878903772752503495852023281327336282544627999901 : Int) * ((122737884521484375 * 2 ^ 520 : Nat) : Int) = (652926295082991126814252055622595356112454236074756931867134394703079630751559390831119465949161848376340673849878126624602402878903772752503495852023281327336282544627999901 : Int) * ((122737884521484375 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS002G002082F04AtanShifted.hi) = q11EdgeS002G002082F04AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((122737884521484375 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 122737884521484375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 122737884521484374)
  have hInt52 : (((122737884521484375 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 122737884521484375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 122737884521484374)
  have hInt53 : (652926295083374283629442021306038932897130917699230297234705085692562683083030170705806789028954453761583012159135824059150102979777509276016206333127111451292672633284107107 : Int) * ((122737884521484375 * 2 ^ 520 : Nat) : Int) = (652926295083374283629442021306038932897130917699230297234705085692562683083030170705806789028954453761583012159135824059150102979777509276016206333127111451292672633284107107 : Int) * ((122737884521484375 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS002G002082F04AtanShifted.lo) = q11EdgeS002G002082F04AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS002G002082F04AtanValue_exact : atanI q11EdgeS002G002082F04AtanArgument = q11EdgeS002G002082F04AtanValue := by
  refine q11AtanI082_exact q11EdgeS002G002082F04AtanArgument q11EdgeS002G002082F04AtanMagnitude q11EdgeS002G002082F04AtanPositive q11EdgeS002G002082F04AtanValue
    q11EdgeS002G002082F04AtanMagnitude_exact q11EdgeS002G002082F04AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G002082F04AtanArgument = N3.frac (1384772588136398848669) (29019473110000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (29019473110000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 29019473109999999999 rfl
  have hInt7 : (0 : Int) * 29019473110000000000 ≤ (1384772588136398848669 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1384772588136398848669 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS002G002082F04AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS002G002082F04AtanPositive.lo = N3.frac (652926295082991126814252055622595356112454236074756931867134394703079630751559390831119465949161848376340673849878126624602402878903772752503495852023281327336282544627999901) (((122737884521484375 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_2e378c92b9d64216
  have hBridge10 : q11EdgeS002G002082F04AtanPositive.hi = N3.frac (652926295083374283629442021306038932897130917699230297234705085692562683083030170705806789028954453761583012159135824059150102979777509276016206333127111451292672633284107107) (((122737884521484375 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_f8f232cce08de232
  have hInt11 : 0 < ((122737884521484375 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 122737884521484375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 122737884521484374)
  have hInt12 : (1704070690652 : Int) * ((122737884521484375 * 2 ^ 520 : Nat) : Int) ≤ (652926295082991126814252055622595356112454236074756931867134394703079630751559390831119465949161848376340673849878126624602402878903772752503495852023281327336282544627999901 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 339913890416508388158500229816642710677289178742123156794276307456870324491508780086116584896623060902900241989664302502251799143582418619583324236619244388587535535676850176 rfl
  have hInt13 : (652926295082991126814252055622595356112454236074756931867134394703079630751559390831119465949161848376340673849878126624602402878903772752503495852023281327336282544627999901 : Int) * 1099511627776 < ((1704070690652 : Int)+1) * ((122737884521484375 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 81371480819725070512197284165069300212992652583619281612223291617102095105772835127360275985720804122418874257552678636634461773873031466380057264133446811412464464323149823 rfl
  have hBridge14 : (rdn q11EdgeS002G002082F04AtanPositive.lo) = N3.frac (1704070690652) 1099511627776 := root129_rdn_cert (1704070690652 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((122737884521484375 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 122737884521484375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 122737884521484374)
  have hInt16 : ((1704070690654 : Int)-1) * ((122737884521484375 * 2 ^ 520 : Nat) : Int) < (652926295083374283629442021306038932897130917699230297234705085692562683083030170705806789028954453761583012159135824059150102979777509276016206333127111451292672633284107107 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 339913892743262100752430159406433166581825261470815730983383674123326997091867063367420803630106158521995722259688277592126983040930567037908291595340872803696921888300204031 rfl
  have hInt17 : (652926295083374283629442021306038932897130917699230297234705085692562683083030170705806789028954453761583012159135824059150102979777509276016206333127111451292672633284107107 : Int) * 1099511627776 ≤ (1704070690654 : Int) * ((122737884521484375 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 81371478492971357918267354575278844308456569854926707423115924950645422505414551846056057252237706503323393987528703546759277876524883048055089905411818396303078111699795968 rfl
  have hBridge18 : (rup q11EdgeS002G002082F04AtanPositive.hi) = N3.frac (1704070690654) 1099511627776 := root129_rup_cert (1704070690654 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS002G002082F04AtanValue.lo = N3.frac (426017672663) (274877906944) := rfl
  have hBridge20 : q11EdgeS002G002082F04AtanValue.hi = N3.frac (852035345327) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1704070690652 : Int) * 274877906944 = (426017672663 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS002G002082F04AtanPositive.lo) = q11EdgeS002G002082F04AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1704070690654 : Int) * 549755813888 = (852035345327 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS002G002082F04AtanPositive.hi) = q11EdgeS002G002082F04AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS002G002082F04 : EV := ⟨⟨((913365386729 : Rat) / 137438953472), ((3653461547039 : Rat) / 549755813888)⟩, ⟨((2123362295027 : Rat) / 1099511627776), ((4246724590125 : Rat) / 2199023255552)⟩, ⟨((426017672663 : Rat) / 274877906944), ((852035345327 : Rat) / 549755813888)⟩⟩
theorem q11EdgeS002G002082F04AtU_exact : edge q11EdgeS002G002082F04U q11EdgeS002G002082Y = q11EdgeS002G002082F04 := by
  refine q11Edge082_exact q11EdgeS002G002082F04U q11EdgeS002G002082Y q11EdgeS002G002082F04LogArgument q11EdgeS002G002082F04AtanArgument q11EdgeS002G002082F04LogValue q11EdgeS002G002082F04AtanValue q11EdgeS002G002082F04
    q11EdgeS002G002082F04LogArgument_exact q11EdgeS002G002082F04AtanArgument_exact q11EdgeS002G002082F04LogValue_exact q11EdgeS002G002082F04AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G002082F04U = N3.frac (1384772588136398848669) (200802930740815405000) := rfl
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
  have hInt18 : (0 : Int) * 200802930740815405000 ≤ (1384772588136398848669 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1384772588136398848669 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS002G002082F04U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (40160586148163081 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 40160586148163080 rfl
  have hInt22 : (0 : Int) * 40160586148163081 ≤ (5803894622000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5803894622000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS002G002082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS002G002082F04LogValue.lo = N3.frac (2123362295027) (549755813888) := rfl
  have hBridge25 : q11EdgeS002G002082F04LogValue.hi = N3.frac (4246724590125) (1099511627776) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (2123362295027 : Int) * (1099511627776 : Int) = (2123362295027 : Int) * 2 * 549755813888 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G002082F04LogValue.lo) = N3.frac (2123362295027) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (4246724590125 : Int) * (2199023255552 : Int) = (4246724590125 : Int) * 2 * 1099511627776 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G002082F04LogValue.hi) = N3.frac (4246724590125) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS002G002082F04AtanValue.lo = N3.frac (426017672663) (274877906944) := rfl
  have hBridge37 : q11EdgeS002G002082F04AtanValue.hi = N3.frac (852035345327) (549755813888) := rfl
  have hInt38 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((2123362295027 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (1023850667251 : Int) * 1099511627776 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G002082F04LogValue.lo) - (1 : Rat)) = N3.frac (1023850667251) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (200802930740815405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (220785157241025335513086689280000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (1384772588136398848669 : Int) * (1023850667251 : Int) * (220785157241025335513086689280000 : Int) = (1417800338354346167810023823238919 : Int) * 200802930740815405000 * 1099511627776 := rfl
  have hBridge47 : (q11EdgeS002G002082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G002082F04LogValue.lo) - (1 : Rat))) = N3.frac (1417800338354346167810023823238919) (220785157241025335513086689280000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (40160586148163081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (86244202047275521684799488 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (5803894622000000 : Int) * (426017672663 : Int) * (86244202047275521684799488 : Int) = (19316888119107360299890625 : Int) * 40160586148163081 * 274877906944 := rfl
  have hBridge52 : (q11EdgeS002G002082Y * q11EdgeS002G002082F04AtanValue.lo) = N3.frac (19316888119107360299890625) (86244202047275521684799488) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (220785157241025335513086689280000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (86244202047275521684799488 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (220785157241025335513086689280000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((1417800338354346167810023823238919 : Int) * 86244202047275521684799488 + (19316888119107360299890625 : Int) * 220785157241025335513086689280000) * (220785157241025335513086689280000 : Int) = (1467251571939261010177743823238919 : Int) * 220785157241025335513086689280000 * 86244202047275521684799488 := rfl
  have hBridge57 : ((q11EdgeS002G002082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G002082F04LogValue.lo) - (1 : Rat))) + (q11EdgeS002G002082Y * q11EdgeS002G002082F04AtanValue.lo)) = N3.frac (1467251571939261010177743823238919) (220785157241025335513086689280000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((4246724590125 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (2047701334573 : Int) * 2199023255552 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G002082F04LogValue.hi) - (1 : Rat)) = N3.frac (2047701334573) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (200802930740815405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (441570314482050671026173378560000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (1384772588136398848669 : Int) * (2047701334573 : Int) * (441570314482050671026173378560000 : Int) = (2835600676807011189377731964733337 : Int) * 200802930740815405000 * 2199023255552 := rfl
  have hBridge67 : (q11EdgeS002G002082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G002082F04LogValue.hi) - (1 : Rat))) = N3.frac (2835600676807011189377731964733337) (441570314482050671026173378560000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (40160586148163081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (172488404094551043369598976 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (5803894622000000 : Int) * (852035345327 : Int) * (172488404094551043369598976 : Int) = (38633776238260063526515625 : Int) * 40160586148163081 * 549755813888 := rfl
  have hBridge72 : (q11EdgeS002G002082Y * q11EdgeS002G002082F04AtanValue.hi) = N3.frac (38633776238260063526515625) (172488404094551043369598976) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (441570314482050671026173378560000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (172488404094551043369598976 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (441570314482050671026173378560000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((2835600676807011189377731964733337 : Int) * 172488404094551043369598976 + (38633776238260063526515625 : Int) * 441570314482050671026173378560000) * (441570314482050671026173378560000 : Int) = (2934503143976956952005611964733337 : Int) * 441570314482050671026173378560000 * 172488404094551043369598976 := rfl
  have hBridge77 : ((q11EdgeS002G002082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G002082F04LogValue.hi) - (1 : Rat))) + (q11EdgeS002G002082Y * q11EdgeS002G002082F04AtanValue.hi)) = N3.frac (2934503143976956952005611964733337) (441570314482050671026173378560000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (220785157241025335513086689280000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (7306923093832 : Int) * 220785157241025335513086689280000 ≤ (1467251571939261010177743823238919 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 54196419882001418717777723654144 rfl
  have hInt80 : (1467251571939261010177743823238919 : Int) * 1099511627776 < ((7306923093832 : Int)+1) * 220785157241025335513086689280000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 166588737359023916795308965625855 rfl
  have hBridge81 : (rdn ((q11EdgeS002G002082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G002082F04LogValue.lo) - (1 : Rat))) + (q11EdgeS002G002082Y * q11EdgeS002G002082F04AtanValue.lo))) = N3.frac (7306923093832) 1099511627776 := root129_rdn_cert (7306923093832 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (441570314482050671026173378560000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((7306923094078 : Int)-1) * 441570314482050671026173378560000 < (2934503143976956952005611964733337 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 154017720309079313889055853248511 rfl
  have hInt84 : (2934503143976956952005611964733337 : Int) * 1099511627776 ≤ (7306923094078 : Int) * 441570314482050671026173378560000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 287552594172971357137117525311488 rfl
  have hBridge85 : (rup ((q11EdgeS002G002082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G002082F04LogValue.hi) - (1 : Rat))) + (q11EdgeS002G002082Y * q11EdgeS002G002082F04AtanValue.hi))) = N3.frac (7306923094078) 1099511627776 := root129_rup_cert (7306923094078 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS002G002082F04.g.lo = N3.frac (913365386729) (137438953472) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (7306923093832 : Int) * 137438953472 = (913365386729 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS002G002082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G002082F04LogValue.lo) - (1 : Rat))) + (q11EdgeS002G002082Y * q11EdgeS002G002082F04AtanValue.lo))) = q11EdgeS002G002082F04.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS002G002082F04.g.hi = N3.frac (3653461547039) (549755813888) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (7306923094078 : Int) * 549755813888 = (3653461547039 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS002G002082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G002082F04LogValue.hi) - (1 : Rat))) + (q11EdgeS002G002082Y * q11EdgeS002G002082F04AtanValue.hi))) = q11EdgeS002G002082F04.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS002G002082F04.l.lo = N3.frac (2123362295027) (1099511627776) := rfl
  have hInt97 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (2123362295027 : Int) * 1099511627776 = (2123362295027 : Int) * 1099511627776 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G002082F04LogValue.lo) = q11EdgeS002G002082F04.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS002G002082F04.l.hi = N3.frac (4246724590125) (2199023255552) := rfl
  have hInt102 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (4246724590125 : Int) * 2199023255552 = (4246724590125 : Int) * 2199023255552 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G002082F04LogValue.hi) = q11EdgeS002G002082F04.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS002G002082F04.a.lo = N3.frac (426017672663) (274877906944) := rfl
  have hInt107 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (426017672663 : Int) * 274877906944 = (426017672663 : Int) * 274877906944 := rfl
  have hBridge110 : q11EdgeS002G002082F04AtanValue.lo = q11EdgeS002G002082F04.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS002G002082F04.a.hi = N3.frac (852035345327) (549755813888) := rfl
  have hInt112 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (852035345327 : Int) * 549755813888 = (852035345327 : Int) * 549755813888 := rfl
  have hBridge115 : q11EdgeS002G002082F04AtanValue.hi = q11EdgeS002G002082F04.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS002G002082F04_exact : edge (q11EdgeS002G002082X + frequencyEdge 4) q11EdgeS002G002082Y = q11EdgeS002G002082F04 := by
  rw [q11EdgeS002G002082F04U_exact]
  exact q11EdgeS002G002082F04AtU_exact

end Li2Lean.P0.Q11Data
end
