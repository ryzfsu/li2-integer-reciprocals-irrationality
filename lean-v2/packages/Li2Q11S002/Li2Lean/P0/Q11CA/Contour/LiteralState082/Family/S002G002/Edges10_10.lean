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
def q11EdgeS002G002082F01U : Rat := ((782363795913952633669 : Rat) / 200802930740815405000)
def q11EdgeS002G002082F01LogArgument : Rat := ((612935238976470940762456644300501312401561 : Rat) / 40321816994100708375080764285314025000000)
def q11EdgeS002G002082F01AtanArgument : Rat := ((41177041890208033351 : Rat) / 1527340690000000000)
theorem q11EdgeS002G002082F01U_exact : q11EdgeS002G002082X + frequencyEdge 1 = q11EdgeS002G002082F01U := by
  have hBridge1 : q11EdgeS002G002082X = N3.frac (481159399802729526169) (200802930740815405000) := rfl
  have hBridge2 : frequencyEdge 1 = N3.frac (3) (2) := by simp only [frequencyEdge, frequencyEdge2Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (200802930740815405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (200802930740815405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((481159399802729526169 : Int) * 2 + (3 : Int) * 200802930740815405000) * (200802930740815405000 : Int) = (782363795913952633669 : Int) * 200802930740815405000 * 2 := rfl
  have hBridge7 : (q11EdgeS002G002082X + frequencyEdge 1) = N3.frac (782363795913952633669) (200802930740815405000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge2).trans (N3.add hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS002G002082F01U = N3.frac (782363795913952633669) (200802930740815405000) := rfl
  have hInt9 : (200802930740815405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (200802930740815405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (782363795913952633669 : Int) * 200802930740815405000 = (782363795913952633669 : Int) * 200802930740815405000 := rfl
  have hBridge12 : (q11EdgeS002G002082X + frequencyEdge 1) = q11EdgeS002G002082F01U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS002G002082F01LogArgument_exact : q11EdgeS002G002082F01U ^ 2 + q11EdgeS002G002082Y ^ 2 = q11EdgeS002G002082F01LogArgument := by
  have hBridge1 : q11EdgeS002G002082F01U = N3.frac (782363795913952633669) (200802930740815405000) := rfl
  have hInt2 : (200802930740815405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (200802930740815405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (40321816994100708375080764285314025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (782363795913952633669 : Int) * (782363795913952633669 : Int) * (40321816994100708375080764285314025000000 : Int) = (612093109156888927690356644300501312401561 : Int) * 200802930740815405000 * 200802930740815405000 := rfl
  have hBridge6 : (q11EdgeS002G002082F01U * q11EdgeS002G002082F01U) = N3.frac (612093109156888927690356644300501312401561) (40321816994100708375080764285314025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G002082F01U ^ 2) = (q11EdgeS002G002082F01U * q11EdgeS002G002082F01U) := pow_two q11EdgeS002G002082F01U
  have hBridge8 : (q11EdgeS002G002082F01U ^ 2) = N3.frac (612093109156888927690356644300501312401561) (40321816994100708375080764285314025000000) := hBridge7.trans hBridge6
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
  have hInt20 : ((612093109156888927690356644300501312401561 : Int) * 1612872679764028335003230571412561 + (33685192783280522884000000000000 : Int) * 40321816994100708375080764285314025000000) * (40321816994100708375080764285314025000000 : Int) = (612935238976470940762456644300501312401561 : Int) * 40321816994100708375080764285314025000000 * 1612872679764028335003230571412561 := rfl
  have hBridge21 : ((q11EdgeS002G002082F01U ^ 2) + (q11EdgeS002G002082Y ^ 2)) = N3.frac (612935238976470940762456644300501312401561) (40321816994100708375080764285314025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS002G002082F01LogArgument = N3.frac (612935238976470940762456644300501312401561) (40321816994100708375080764285314025000000) := rfl
  have hInt23 : (40321816994100708375080764285314025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (40321816994100708375080764285314025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (612935238976470940762456644300501312401561 : Int) * 40321816994100708375080764285314025000000 = (612935238976470940762456644300501312401561 : Int) * 40321816994100708375080764285314025000000 := rfl
  have hBridge26 : ((q11EdgeS002G002082F01U ^ 2) + (q11EdgeS002G002082Y ^ 2)) = q11EdgeS002G002082F01LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS002G002082F01AtanArgument_exact : q11EdgeS002G002082F01U / q11EdgeS002G002082Y = q11EdgeS002G002082F01AtanArgument := by
  have hBridge1 : q11EdgeS002G002082F01U = N3.frac (782363795913952633669) (200802930740815405000) := rfl
  have hBridge2 : q11EdgeS002G002082Y = N3.frac (5803894622000000) (40160586148163081) := rfl
  have hInt3 : (200802930740815405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (40160586148163081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1527340690000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5803894622000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (782363795913952633669 : Int) * 40160586148163081 * (1527340690000000000 : Int) = (41177041890208033351 : Int) * 200802930740815405000 * (5803894622000000 : Int) := rfl
  have hBridge8 : (q11EdgeS002G002082F01U / q11EdgeS002G002082Y) = N3.frac (41177041890208033351) (1527340690000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS002G002082F01AtanArgument = N3.frac (41177041890208033351) (1527340690000000000) := rfl
  have hInt10 : (1527340690000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1527340690000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (41177041890208033351 : Int) * 1527340690000000000 = (41177041890208033351 : Int) * 1527340690000000000 := rfl
  have hBridge13 : (q11EdgeS002G002082F01U / q11EdgeS002G002082Y) = q11EdgeS002G002082F01AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS002G002082F01LogK : Int := 4
def q11EdgeS002G002082F01LogDown : Rat := ((1044610388011 : Rat) / 1099511627776)
def q11EdgeS002G002082F01LogUp : Rat := ((261152597003 : Rat) / 274877906944)
def q11EdgeS002G002082F01LogY : Rat := ((-54901239765 : Rat) / 2144122015787)
theorem q11EdgeS002G002082F01LogK_exact : logRed q11EdgeS002G002082F01LogArgument = q11EdgeS002G002082F01LogK := by
  have hBridge1 : q11EdgeS002G002082F01LogArgument = N3.frac (612935238976470940762456644300501312401561) (40321816994100708375080764285314025000000) := rfl
  have hInt2 : (40321816994100708375080764285314025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (10514238269773621524079202220848963976041 : Int) * 612935238976470940762456644300501312401561 + (-159827796140291044643885940865639442252919 : Int) * 40321816994100708375080764285314025000000 = 1 := rfl
  have hBridge4 : q11EdgeS002G002082F01LogArgument.num = (612935238976470940762456644300501312401561 : Int) ∧ q11EdgeS002G002082F01LogArgument.den = (40321816994100708375080764285314025000000 : Nat) := N3.canonical hInt2 (10514238269773621524079202220848963976041) (-159827796140291044643885940865639442252919) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 138 ≤ 612935238976470940762456644300501312401561 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (612935238976470940762456644300501312401561 : Nat) < 2 ^ (138 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 612935238976470940762456644300501312401561 = 138 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 134 ≤ 40321816994100708375080764285314025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (40321816994100708375080764285314025000000 : Nat) < 2 ^ (134 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 40321816994100708375080764285314025000000 = 134 := N3.log2 hInt8 hInt9
  have hBridge11 : (16 : Rat) = N3.frac (16) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (16 : Int)
  have hInt12 : 0 ≤ (4 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4 rfl
  have hInt13 : ((2 : Int) ^ 4) = 16 := rfl
  have hBridge14 : pow2z (4 : Int) = (16 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (4 : Int) = (16 : Rat) := hBridge14
  have hBridge16 : pow2z (4 : Int) = N3.frac (16) (1) := hBridge15.trans hBridge11
  have hInt17 : (40321816994100708375080764285314025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (645149071905611334001292228565024400000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (16 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (612935238976470940762456644300501312401561 : Int) * 1 * (645149071905611334001292228565024400000000 : Int) = (612935238976470940762456644300501312401561 : Int) * 40321816994100708375080764285314025000000 * (16 : Int) := rfl
  have hBridge22 : (q11EdgeS002G002082F01LogArgument / pow2z (4 : Int)) = N3.frac (612935238976470940762456644300501312401561) (645149071905611334001292228565024400000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (645149071905611334001292228565024400000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 645149071905611334001292228565024399999999 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (612935238976470940762456644300501312401561 : Int) * 3 ≤ (4 : Int) * 645149071905611334001292228565024400000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 741790570693032513717798981358593662795317 rfl
  have hBridge42 : (q11EdgeS002G002082F01LogArgument / pow2z (4 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (645149071905611334001292228565024400000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 645149071905611334001292228565024399999999 rfl
  have hInt45 : (2 : Int) * 645149071905611334001292228565024400000000 ≤ (612935238976470940762456644300501312401561 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 548507573118190154284785475771455137204683 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS002G002082F01LogArgument / pow2z (4 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (138 : Int) - 134 = 4 := rfl
  have he : (Nat.log2 q11EdgeS002G002082F01LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS002G002082F01LogArgument.den : Int) = 4 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 612935238976470940762456644300501312401561 : Int) - (Nat.log2 40321816994100708375080764285314025000000 : Int)) = 4
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS002G002082F01LogArgument (4) he hBridge42 hBridge46
theorem q11EdgeS002G002082F01LogDown_exact : rdn (q11EdgeS002G002082F01LogArgument / pow2z q11EdgeS002G002082F01LogK) = q11EdgeS002G002082F01LogDown := by
  have hBridge1 : (16 : Rat) = N3.frac (16) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (16 : Int)
  have hInt2 : 0 ≤ (4 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4 rfl
  have hInt3 : ((2 : Int) ^ 4) = 16 := rfl
  have hBridge4 : pow2z (4 : Int) = (16 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (4 : Int) = (16 : Rat) := hBridge4
  have hBridge6 : pow2z (4 : Int) = N3.frac (16) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS002G002082F01LogK = pow2z (4 : Int) := by simp only [q11EdgeS002G002082F01LogK]
  have hBridge8 : pow2z q11EdgeS002G002082F01LogK = N3.frac (16) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G002082F01LogArgument = N3.frac (612935238976470940762456644300501312401561) (40321816994100708375080764285314025000000) := rfl
  have hInt10 : (40321816994100708375080764285314025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (645149071905611334001292228565024400000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (16 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (612935238976470940762456644300501312401561 : Int) * 1 * (645149071905611334001292228565024400000000 : Int) = (612935238976470940762456644300501312401561 : Int) * 40321816994100708375080764285314025000000 * (16 : Int) := rfl
  have hBridge15 : (q11EdgeS002G002082F01LogArgument / pow2z q11EdgeS002G002082F01LogK) = N3.frac (612935238976470940762456644300501312401561) (645149071905611334001292228565024400000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (645149071905611334001292228565024400000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (1044610388011 : Int) * 645149071905611334001292228565024400000000 ≤ (612935238976470940762456644300501312401561 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 33929462441583466761794663782162473358336 rfl
  have hInt18 : (612935238976470940762456644300501312401561 : Int) * 1099511627776 < ((1044610388011 : Int)+1) * 645149071905611334001292228565024400000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 611219609464027867239497564782861926641663 rfl
  have hBridge19 : (rdn (q11EdgeS002G002082F01LogArgument / pow2z q11EdgeS002G002082F01LogK)) = N3.frac (1044610388011) 1099511627776 := root129_rdn_cert (1044610388011 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS002G002082F01LogDown = N3.frac (1044610388011) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1044610388011 : Int) * 1099511627776 = (1044610388011 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS002G002082F01LogArgument / pow2z q11EdgeS002G002082F01LogK)) = q11EdgeS002G002082F01LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS002G002082F01LogUp_exact : rup (q11EdgeS002G002082F01LogArgument / pow2z q11EdgeS002G002082F01LogK) = q11EdgeS002G002082F01LogUp := by
  have hBridge1 : (16 : Rat) = N3.frac (16) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (16 : Int)
  have hInt2 : 0 ≤ (4 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4 rfl
  have hInt3 : ((2 : Int) ^ 4) = 16 := rfl
  have hBridge4 : pow2z (4 : Int) = (16 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (4 : Int) = (16 : Rat) := hBridge4
  have hBridge6 : pow2z (4 : Int) = N3.frac (16) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS002G002082F01LogK = pow2z (4 : Int) := by simp only [q11EdgeS002G002082F01LogK]
  have hBridge8 : pow2z q11EdgeS002G002082F01LogK = N3.frac (16) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G002082F01LogArgument = N3.frac (612935238976470940762456644300501312401561) (40321816994100708375080764285314025000000) := rfl
  have hInt10 : (40321816994100708375080764285314025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (645149071905611334001292228565024400000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (16 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (612935238976470940762456644300501312401561 : Int) * 1 * (645149071905611334001292228565024400000000 : Int) = (612935238976470940762456644300501312401561 : Int) * 40321816994100708375080764285314025000000 * (16 : Int) := rfl
  have hBridge15 : (q11EdgeS002G002082F01LogArgument / pow2z q11EdgeS002G002082F01LogK) = N3.frac (612935238976470940762456644300501312401561) (645149071905611334001292228565024400000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (645149071905611334001292228565024400000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((1044610388012 : Int)-1) * 645149071905611334001292228565024400000000 < (612935238976470940762456644300501312401561 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 33929462441583466761794663782162473358335 rfl
  have hInt18 : (612935238976470940762456644300501312401561 : Int) * 1099511627776 ≤ (1044610388012 : Int) * 645149071905611334001292228565024400000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 611219609464027867239497564782861926641664 rfl
  have hBridge19 : (rup (q11EdgeS002G002082F01LogArgument / pow2z q11EdgeS002G002082F01LogK)) = N3.frac (1044610388012) 1099511627776 := root129_rup_cert (1044610388012 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS002G002082F01LogUp = N3.frac (261152597003) (274877906944) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1044610388012 : Int) * 274877906944 = (261152597003 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS002G002082F01LogArgument / pow2z q11EdgeS002G002082F01LogK)) = q11EdgeS002G002082F01LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS002G002082F01LogY_exact : logCoordinate q11EdgeS002G002082F01LogDown = q11EdgeS002G002082F01LogY := by
  have hBridge1 : q11EdgeS002G002082F01LogDown = N3.frac (1044610388011) (1099511627776) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((1044610388011 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-54901239765 : Int) * 1099511627776 * 1 := rfl
  have hBridge7 : (q11EdgeS002G002082F01LogDown - (1 : Rat)) = N3.frac (-54901239765) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((1044610388011 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (2144122015787 : Int) * 1099511627776 * 1 := rfl
  have hBridge13 : (q11EdgeS002G002082F01LogDown + (1 : Rat)) = N3.frac (2144122015787) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (2144122015787 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2144122015787 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-54901239765 : Int) * 1099511627776 * (2144122015787 : Int) = (-54901239765 : Int) * 1099511627776 * (2144122015787 : Int) := rfl
  have hBridge19 : ((q11EdgeS002G002082F01LogDown - (1 : Rat)) / (q11EdgeS002G002082F01LogDown + (1 : Rat))) = N3.frac (-54901239765) (2144122015787) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS002G002082F01LogDown = ((q11EdgeS002G002082F01LogDown - (1 : Rat)) / (q11EdgeS002G002082F01LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS002G002082F01LogDown = N3.frac (-54901239765) (2144122015787) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS002G002082F01LogY = N3.frac (-54901239765) (2144122015787) := rfl
  have hInt23 : (2144122015787 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (2144122015787 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-54901239765 : Int) * 2144122015787 = (-54901239765 : Int) * 2144122015787 := rfl
  have hBridge26 : logCoordinate q11EdgeS002G002082F01LogDown = q11EdgeS002G002082F01LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS002G002082F01LogH0 : Rat := ((158154162754711627117762004142763856538174223015878266046381189260745746018616194630821336591152325532011031166316301130169148 : Rat) / 158119592654853754461552545317584246528691629934817527177582739594559540349300162902802509806540897700077679755922648026554373)
def q11EdgeS002G002082F01LogH1 : Rat := ((34407853892467241405262114121553357445631213664310531210647660778563081155105332657778942202247131597 : Rat) / 103182952148350304246272693271157564824938283812877187146517973193496365162938926633778100617186703751)
def q11EdgeS002G002082F01LogH2 : Rat := ((7484988622622602985061480400529443728869946905533376670947825962176347286368 : Rat) / 37407415753019442733084038038420802166019916107460176502219941949569777407465)
def q11EdgeS002G002082F01LogH3 : Rat := ((232601331863746862647794833754494907214340001694471 : Rat) / 1627379008858822805620445808642446078649081782638397)
def q11EdgeS002G002082F01LogH4 : Rat := ((50596978719557197204820084 : Rat) / 455128662639668319445707531)
def q11EdgeS002G002082F01LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS002G002082F01LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS002G002082F01LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS002G002082F01LogP1 : Rat := ((3014146127734017255225 : Rat) / 4597259218582508277229369)
def q11EdgeS002G002082F01LogP2 : Rat := ((9085076879333970663513989858118042789800625 : Rat) / 21134792322841854618447348164187611411027036138161)
def q11EdgeS002G002082F01LogP3 : Rat := ((27383749296010337209439142413696989072742121898547931387489515625 : Rat) / 97162118839011539566452046853041044587064717162234224681090758310570850409)
def q11EdgeS002G002082F01LogP4 : Rat := ((82538621903408678947822012710145416641346733354291124495677778284346414537527250390625 : Rat) / 446679446529654996737111226282067380194538025163970507127783433738079502869865483263108660680461921)
def q11EdgeS002G002082F01LogP5 : Rat := ((248783467598661410448358258288353135937652606637633679193358732333623615296926322703767370949742871572265625 : Rat) / 2053501203309789018981201887241353851021969219932695158150425189539734290250651466270162465020011658442567269557436987357849)
def q11EdgeS002G002082F01LogP6 : Rat := ((749869725506746638719403548109736319251058693194755119639145196575548660679280295660403772227211714386847498219968469297119140625 : Rat) / 9440477337286201125374928761021533786631355327428636226296096403778129682831488903566984668835908781418360559676485388316831163995093167769455467281)
theorem q11EdgeS002G002082F01LogH6_exact : hsum (q11EdgeS002G002082F01LogY ^ 2) 6 0 = q11EdgeS002G002082F01LogH6 := by
  have hBridge1 : q11EdgeS002G002082F01LogY = N3.frac (-54901239765) (2144122015787) := rfl
  have hInt2 : (2144122015787 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2144122015787 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4597259218582508277229369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-54901239765 : Int) * (-54901239765 : Int) * (4597259218582508277229369 : Int) = (3014146127734017255225 : Int) * 2144122015787 * 2144122015787 := rfl
  have hBridge6 : (q11EdgeS002G002082F01LogY * q11EdgeS002G002082F01LogY) = N3.frac (3014146127734017255225) (4597259218582508277229369) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G002082F01LogY ^ 2) = (q11EdgeS002G002082F01LogY * q11EdgeS002G002082F01LogY) := pow_two q11EdgeS002G002082F01LogY
  have hBridge8 : (q11EdgeS002G002082F01LogY ^ 2) = N3.frac (3014146127734017255225) (4597259218582508277229369) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G002082F01LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS002G002082F01LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS002G002082F01LogH5_exact : hsum (q11EdgeS002G002082F01LogY ^ 2) 5 1 = q11EdgeS002G002082F01LogH5 := by
  have hBridge1 : q11EdgeS002G002082F01LogY = N3.frac (-54901239765) (2144122015787) := rfl
  have hInt2 : (2144122015787 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2144122015787 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4597259218582508277229369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-54901239765 : Int) * (-54901239765 : Int) * (4597259218582508277229369 : Int) = (3014146127734017255225 : Int) * 2144122015787 * 2144122015787 := rfl
  have hBridge6 : (q11EdgeS002G002082F01LogY * q11EdgeS002G002082F01LogY) = N3.frac (3014146127734017255225) (4597259218582508277229369) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G002082F01LogY ^ 2) = (q11EdgeS002G002082F01LogY * q11EdgeS002G002082F01LogY) := pow_two q11EdgeS002G002082F01LogY
  have hBridge8 : (q11EdgeS002G002082F01LogY ^ 2) = N3.frac (3014146127734017255225) (4597259218582508277229369) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G002082F01LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G002082F01LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (4597259218582508277229369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (3014146127734017255225 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 4597259218582508277229369 * 1 := rfl
  have hBridge23 : ((q11EdgeS002G002082F01LogY ^ 2) * q11EdgeS002G002082F01LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS002G002082F01LogY ^ 2) * q11EdgeS002G002082F01LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS002G002082F01LogY ^ 2) * q11EdgeS002G002082F01LogH6)) = q11EdgeS002G002082F01LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G002082F01LogY ^ 2) 5 0 q11EdgeS002G002082F01LogH6 q11EdgeS002G002082F01LogH5 q11EdgeS002G002082F01LogH6_exact hBridge32
theorem q11EdgeS002G002082F01LogH4_exact : hsum (q11EdgeS002G002082F01LogY ^ 2) 4 2 = q11EdgeS002G002082F01LogH4 := by
  have hBridge1 : q11EdgeS002G002082F01LogY = N3.frac (-54901239765) (2144122015787) := rfl
  have hInt2 : (2144122015787 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2144122015787 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4597259218582508277229369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-54901239765 : Int) * (-54901239765 : Int) * (4597259218582508277229369 : Int) = (3014146127734017255225 : Int) * 2144122015787 * 2144122015787 := rfl
  have hBridge6 : (q11EdgeS002G002082F01LogY * q11EdgeS002G002082F01LogY) = N3.frac (3014146127734017255225) (4597259218582508277229369) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G002082F01LogY ^ 2) = (q11EdgeS002G002082F01LogY * q11EdgeS002G002082F01LogY) := pow_two q11EdgeS002G002082F01LogY
  have hBridge8 : (q11EdgeS002G002082F01LogY ^ 2) = N3.frac (3014146127734017255225) (4597259218582508277229369) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G002082F01LogH4 = N3.frac (50596978719557197204820084) (455128662639668319445707531) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G002082F01LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (4597259218582508277229369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (50569851404407591049523059 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (3014146127734017255225 : Int) * (1 : Int) * (50569851404407591049523059 : Int) = (3014146127734017255225 : Int) * 4597259218582508277229369 * 11 := rfl
  have hBridge23 : ((q11EdgeS002G002082F01LogY ^ 2) * q11EdgeS002G002082F01LogH5) = N3.frac (3014146127734017255225) (50569851404407591049523059) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (50569851404407591049523059 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (455128662639668319445707531 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 50569851404407591049523059 + (3014146127734017255225 : Int) * 9) * (455128662639668319445707531 : Int) = (50596978719557197204820084 : Int) * 9 * 50569851404407591049523059 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS002G002082F01LogY ^ 2) * q11EdgeS002G002082F01LogH5)) = N3.frac (50596978719557197204820084) (455128662639668319445707531) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (455128662639668319445707531 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (455128662639668319445707531 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (50596978719557197204820084 : Int) * 455128662639668319445707531 = (50596978719557197204820084 : Int) * 455128662639668319445707531 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS002G002082F01LogY ^ 2) * q11EdgeS002G002082F01LogH5)) = q11EdgeS002G002082F01LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G002082F01LogY ^ 2) 4 1 q11EdgeS002G002082F01LogH5 q11EdgeS002G002082F01LogH4 q11EdgeS002G002082F01LogH5_exact hBridge32
theorem q11EdgeS002G002082F01LogH3_exact : hsum (q11EdgeS002G002082F01LogY ^ 2) 3 3 = q11EdgeS002G002082F01LogH3 := by
  have hBridge1 : q11EdgeS002G002082F01LogY = N3.frac (-54901239765) (2144122015787) := rfl
  have hInt2 : (2144122015787 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2144122015787 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4597259218582508277229369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-54901239765 : Int) * (-54901239765 : Int) * (4597259218582508277229369 : Int) = (3014146127734017255225 : Int) * 2144122015787 * 2144122015787 := rfl
  have hBridge6 : (q11EdgeS002G002082F01LogY * q11EdgeS002G002082F01LogY) = N3.frac (3014146127734017255225) (4597259218582508277229369) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G002082F01LogY ^ 2) = (q11EdgeS002G002082F01LogY * q11EdgeS002G002082F01LogY) := pow_two q11EdgeS002G002082F01LogY
  have hBridge8 : (q11EdgeS002G002082F01LogY ^ 2) = N3.frac (3014146127734017255225) (4597259218582508277229369) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G002082F01LogH3 = N3.frac (232601331863746862647794833754494907214340001694471) (1627379008858822805620445808642446078649081782638397) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G002082F01LogH4 = N3.frac (50596978719557197204820084) (455128662639668319445707531) := rfl
  have hInt19 : (4597259218582508277229369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (455128662639668319445707531 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (232482715551260400802920829806063725521297397519771 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (3014146127734017255225 : Int) * (50596978719557197204820084 : Int) * (232482715551260400802920829806063725521297397519771 : Int) = (16945187498065977839143421204454527577514882100 : Int) * 4597259218582508277229369 * 455128662639668319445707531 := rfl
  have hBridge23 : ((q11EdgeS002G002082F01LogY ^ 2) * q11EdgeS002G002082F01LogH4) = N3.frac (16945187498065977839143421204454527577514882100) (232482715551260400802920829806063725521297397519771) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (232482715551260400802920829806063725521297397519771 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1627379008858822805620445808642446078649081782638397 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 232482715551260400802920829806063725521297397519771 + (16945187498065977839143421204454527577514882100 : Int) * 7) * (1627379008858822805620445808642446078649081782638397 : Int) = (232601331863746862647794833754494907214340001694471 : Int) * 7 * 232482715551260400802920829806063725521297397519771 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS002G002082F01LogY ^ 2) * q11EdgeS002G002082F01LogH4)) = N3.frac (232601331863746862647794833754494907214340001694471) (1627379008858822805620445808642446078649081782638397) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1627379008858822805620445808642446078649081782638397 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1627379008858822805620445808642446078649081782638397 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (232601331863746862647794833754494907214340001694471 : Int) * 1627379008858822805620445808642446078649081782638397 = (232601331863746862647794833754494907214340001694471 : Int) * 1627379008858822805620445808642446078649081782638397 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS002G002082F01LogY ^ 2) * q11EdgeS002G002082F01LogH4)) = q11EdgeS002G002082F01LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G002082F01LogY ^ 2) 3 2 q11EdgeS002G002082F01LogH4 q11EdgeS002G002082F01LogH3 q11EdgeS002G002082F01LogH4_exact hBridge32
theorem q11EdgeS002G002082F01LogH2_exact : hsum (q11EdgeS002G002082F01LogY ^ 2) 2 4 = q11EdgeS002G002082F01LogH2 := by
  have hBridge1 : q11EdgeS002G002082F01LogY = N3.frac (-54901239765) (2144122015787) := rfl
  have hInt2 : (2144122015787 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2144122015787 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4597259218582508277229369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-54901239765 : Int) * (-54901239765 : Int) * (4597259218582508277229369 : Int) = (3014146127734017255225 : Int) * 2144122015787 * 2144122015787 := rfl
  have hBridge6 : (q11EdgeS002G002082F01LogY * q11EdgeS002G002082F01LogY) = N3.frac (3014146127734017255225) (4597259218582508277229369) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G002082F01LogY ^ 2) = (q11EdgeS002G002082F01LogY * q11EdgeS002G002082F01LogY) := pow_two q11EdgeS002G002082F01LogY
  have hBridge8 : (q11EdgeS002G002082F01LogY ^ 2) = N3.frac (3014146127734017255225) (4597259218582508277229369) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G002082F01LogH2 = N3.frac (7484988622622602985061480400529443728869946905533376670947825962176347286368) (37407415753019442733084038038420802166019916107460176502219941949569777407465) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G002082F01LogH3 = N3.frac (232601331863746862647794833754494907214340001694471) (1627379008858822805620445808642446078649081782638397) := rfl
  have hInt19 : (4597259218582508277229369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1627379008858822805620445808642446078649081782638397 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (7481483150603888546616807607684160433203983221492035300443988389913955481493 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (3014146127734017255225 : Int) * (232601331863746862647794833754494907214340001694471 : Int) * (7481483150603888546616807607684160433203983221492035300443988389913955481493 : Int) = (701094403742887688934558569056659133192736808268274100767514452478360975 : Int) * 4597259218582508277229369 * 1627379008858822805620445808642446078649081782638397 := rfl
  have hBridge23 : ((q11EdgeS002G002082F01LogY ^ 2) * q11EdgeS002G002082F01LogH3) = N3.frac (701094403742887688934558569056659133192736808268274100767514452478360975) (7481483150603888546616807607684160433203983221492035300443988389913955481493) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (7481483150603888546616807607684160433203983221492035300443988389913955481493 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (37407415753019442733084038038420802166019916107460176502219941949569777407465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 7481483150603888546616807607684160433203983221492035300443988389913955481493 + (701094403742887688934558569056659133192736808268274100767514452478360975 : Int) * 5) * (37407415753019442733084038038420802166019916107460176502219941949569777407465 : Int) = (7484988622622602985061480400529443728869946905533376670947825962176347286368 : Int) * 5 * 7481483150603888546616807607684160433203983221492035300443988389913955481493 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS002G002082F01LogY ^ 2) * q11EdgeS002G002082F01LogH3)) = N3.frac (7484988622622602985061480400529443728869946905533376670947825962176347286368) (37407415753019442733084038038420802166019916107460176502219941949569777407465) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (37407415753019442733084038038420802166019916107460176502219941949569777407465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (37407415753019442733084038038420802166019916107460176502219941949569777407465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (7484988622622602985061480400529443728869946905533376670947825962176347286368 : Int) * 37407415753019442733084038038420802166019916107460176502219941949569777407465 = (7484988622622602985061480400529443728869946905533376670947825962176347286368 : Int) * 37407415753019442733084038038420802166019916107460176502219941949569777407465 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS002G002082F01LogY ^ 2) * q11EdgeS002G002082F01LogH3)) = q11EdgeS002G002082F01LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G002082F01LogY ^ 2) 2 3 q11EdgeS002G002082F01LogH3 q11EdgeS002G002082F01LogH2 q11EdgeS002G002082F01LogH3_exact hBridge32
theorem q11EdgeS002G002082F01LogH1_exact : hsum (q11EdgeS002G002082F01LogY ^ 2) 1 5 = q11EdgeS002G002082F01LogH1 := by
  have hBridge1 : q11EdgeS002G002082F01LogY = N3.frac (-54901239765) (2144122015787) := rfl
  have hInt2 : (2144122015787 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2144122015787 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4597259218582508277229369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-54901239765 : Int) * (-54901239765 : Int) * (4597259218582508277229369 : Int) = (3014146127734017255225 : Int) * 2144122015787 * 2144122015787 := rfl
  have hBridge6 : (q11EdgeS002G002082F01LogY * q11EdgeS002G002082F01LogY) = N3.frac (3014146127734017255225) (4597259218582508277229369) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G002082F01LogY ^ 2) = (q11EdgeS002G002082F01LogY * q11EdgeS002G002082F01LogY) := pow_two q11EdgeS002G002082F01LogY
  have hBridge8 : (q11EdgeS002G002082F01LogY ^ 2) = N3.frac (3014146127734017255225) (4597259218582508277229369) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G002082F01LogH1 = N3.frac (34407853892467241405262114121553357445631213664310531210647660778563081155105332657778942202247131597) (103182952148350304246272693271157564824938283812877187146517973193496365162938926633778100617186703751) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G002082F01LogH2 = N3.frac (7484988622622602985061480400529443728869946905533376670947825962176347286368) (37407415753019442733084038038420802166019916107460176502219941949569777407465) := rfl
  have hInt19 : (4597259218582508277229369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (37407415753019442733084038038420802166019916107460176502219941949569777407465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (34394317382783434748757564423719188274979427937625729048839324397832121720979642211259366872395567917 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (3014146127734017255225 : Int) * (7484988622622602985061480400529443728869946905533376670947825962176347286368 : Int) * (34394317382783434748757564423719188274979427937625729048839324397832121720979642211259366872395567917 : Int) = (4512169894602218834849899278056390217261908894934053936112126910319811375230148839858443283854560 : Int) * 4597259218582508277229369 * 37407415753019442733084038038420802166019916107460176502219941949569777407465 := rfl
  have hBridge23 : ((q11EdgeS002G002082F01LogY ^ 2) * q11EdgeS002G002082F01LogH2) = N3.frac (4512169894602218834849899278056390217261908894934053936112126910319811375230148839858443283854560) (34394317382783434748757564423719188274979427937625729048839324397832121720979642211259366872395567917) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (34394317382783434748757564423719188274979427937625729048839324397832121720979642211259366872395567917 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (103182952148350304246272693271157564824938283812877187146517973193496365162938926633778100617186703751 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 34394317382783434748757564423719188274979427937625729048839324397832121720979642211259366872395567917 + (4512169894602218834849899278056390217261908894934053936112126910319811375230148839858443283854560 : Int) * 3) * (103182952148350304246272693271157564824938283812877187146517973193496365162938926633778100617186703751 : Int) = (34407853892467241405262114121553357445631213664310531210647660778563081155105332657778942202247131597 : Int) * 3 * 34394317382783434748757564423719188274979427937625729048839324397832121720979642211259366872395567917 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS002G002082F01LogY ^ 2) * q11EdgeS002G002082F01LogH2)) = N3.frac (34407853892467241405262114121553357445631213664310531210647660778563081155105332657778942202247131597) (103182952148350304246272693271157564824938283812877187146517973193496365162938926633778100617186703751) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (103182952148350304246272693271157564824938283812877187146517973193496365162938926633778100617186703751 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (103182952148350304246272693271157564824938283812877187146517973193496365162938926633778100617186703751 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (34407853892467241405262114121553357445631213664310531210647660778563081155105332657778942202247131597 : Int) * 103182952148350304246272693271157564824938283812877187146517973193496365162938926633778100617186703751 = (34407853892467241405262114121553357445631213664310531210647660778563081155105332657778942202247131597 : Int) * 103182952148350304246272693271157564824938283812877187146517973193496365162938926633778100617186703751 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS002G002082F01LogY ^ 2) * q11EdgeS002G002082F01LogH2)) = q11EdgeS002G002082F01LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G002082F01LogY ^ 2) 1 4 q11EdgeS002G002082F01LogH2 q11EdgeS002G002082F01LogH1 q11EdgeS002G002082F01LogH2_exact hBridge32
theorem q11EdgeS002G002082F01LogH0_exact : hsum (q11EdgeS002G002082F01LogY ^ 2) 0 6 = q11EdgeS002G002082F01LogH0 := by
  have hBridge1 : q11EdgeS002G002082F01LogY = N3.frac (-54901239765) (2144122015787) := rfl
  have hInt2 : (2144122015787 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2144122015787 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4597259218582508277229369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-54901239765 : Int) * (-54901239765 : Int) * (4597259218582508277229369 : Int) = (3014146127734017255225 : Int) * 2144122015787 * 2144122015787 := rfl
  have hBridge6 : (q11EdgeS002G002082F01LogY * q11EdgeS002G002082F01LogY) = N3.frac (3014146127734017255225) (4597259218582508277229369) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G002082F01LogY ^ 2) = (q11EdgeS002G002082F01LogY * q11EdgeS002G002082F01LogY) := pow_two q11EdgeS002G002082F01LogY
  have hBridge8 : (q11EdgeS002G002082F01LogY ^ 2) = N3.frac (3014146127734017255225) (4597259218582508277229369) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G002082F01LogH0 = N3.frac (158154162754711627117762004142763856538174223015878266046381189260745746018616194630821336591152325532011031166316301130169148) (158119592654853754461552545317584246528691629934817527177582739594559540349300162902802509806540897700077679755922648026554373) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G002082F01LogH1 = N3.frac (34407853892467241405262114121553357445631213664310531210647660778563081155105332657778942202247131597) (103182952148350304246272693271157564824938283812877187146517973193496365162938926633778100617186703751) := rfl
  have hInt19 : (4597259218582508277229369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (103182952148350304246272693271157564824938283812877187146517973193496365162938926633778100617186703751 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (158119592654853754461552545317584246528691629934817527177582739594559540349300162902802509806540897700077679755922648026554373 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (3014146127734017255225 : Int) * (34407853892467241405262114121553357445631213664310531210647660778563081155105332657778942202247131597 : Int) * (158119592654853754461552545317584246528691629934817527177582739594559540349300162902802509806540897700077679755922648026554373 : Int) = (34570099857872656209458825179610009482593081060738868798449666186205669316031728018826784611427831933351410393653103614775 : Int) * 4597259218582508277229369 * 103182952148350304246272693271157564824938283812877187146517973193496365162938926633778100617186703751 := rfl
  have hBridge23 : ((q11EdgeS002G002082F01LogY ^ 2) * q11EdgeS002G002082F01LogH1) = N3.frac (34570099857872656209458825179610009482593081060738868798449666186205669316031728018826784611427831933351410393653103614775) (158119592654853754461552545317584246528691629934817527177582739594559540349300162902802509806540897700077679755922648026554373) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (158119592654853754461552545317584246528691629934817527177582739594559540349300162902802509806540897700077679755922648026554373 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (158119592654853754461552545317584246528691629934817527177582739594559540349300162902802509806540897700077679755922648026554373 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 158119592654853754461552545317584246528691629934817527177582739594559540349300162902802509806540897700077679755922648026554373 + (34570099857872656209458825179610009482593081060738868798449666186205669316031728018826784611427831933351410393653103614775 : Int) * 1) * (158119592654853754461552545317584246528691629934817527177582739594559540349300162902802509806540897700077679755922648026554373 : Int) = (158154162754711627117762004142763856538174223015878266046381189260745746018616194630821336591152325532011031166316301130169148 : Int) * 1 * 158119592654853754461552545317584246528691629934817527177582739594559540349300162902802509806540897700077679755922648026554373 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS002G002082F01LogY ^ 2) * q11EdgeS002G002082F01LogH1)) = N3.frac (158154162754711627117762004142763856538174223015878266046381189260745746018616194630821336591152325532011031166316301130169148) (158119592654853754461552545317584246528691629934817527177582739594559540349300162902802509806540897700077679755922648026554373) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (158119592654853754461552545317584246528691629934817527177582739594559540349300162902802509806540897700077679755922648026554373 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (158119592654853754461552545317584246528691629934817527177582739594559540349300162902802509806540897700077679755922648026554373 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (158154162754711627117762004142763856538174223015878266046381189260745746018616194630821336591152325532011031166316301130169148 : Int) * 158119592654853754461552545317584246528691629934817527177582739594559540349300162902802509806540897700077679755922648026554373 = (158154162754711627117762004142763856538174223015878266046381189260745746018616194630821336591152325532011031166316301130169148 : Int) * 158119592654853754461552545317584246528691629934817527177582739594559540349300162902802509806540897700077679755922648026554373 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS002G002082F01LogY ^ 2) * q11EdgeS002G002082F01LogH1)) = q11EdgeS002G002082F01LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G002082F01LogY ^ 2) 0 5 q11EdgeS002G002082F01LogH1 q11EdgeS002G002082F01LogH0 q11EdgeS002G002082F01LogH1_exact hBridge32
theorem q11EdgeS002G002082F01LogP0_exact : (q11EdgeS002G002082F01LogY ^ 2) ^ (0 : Nat) = q11EdgeS002G002082F01LogP0 := by
  have hBridge1 : q11EdgeS002G002082F01LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS002G002082F01LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS002G002082F01LogP1_exact : (q11EdgeS002G002082F01LogY ^ 2) ^ (1 : Nat) = q11EdgeS002G002082F01LogP1 := by
  have hBridge1 : q11EdgeS002G002082F01LogP1 = N3.frac (3014146127734017255225) (4597259218582508277229369) := rfl
  have hBridge2 : q11EdgeS002G002082F01LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS002G002082F01LogY = N3.frac (-54901239765) (2144122015787) := rfl
  have hInt4 : (2144122015787 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2144122015787 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4597259218582508277229369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-54901239765 : Int) * (-54901239765 : Int) * (4597259218582508277229369 : Int) = (3014146127734017255225 : Int) * 2144122015787 * 2144122015787 := rfl
  have hBridge8 : (q11EdgeS002G002082F01LogY * q11EdgeS002G002082F01LogY) = N3.frac (3014146127734017255225) (4597259218582508277229369) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G002082F01LogY ^ 2) = (q11EdgeS002G002082F01LogY * q11EdgeS002G002082F01LogY) := pow_two q11EdgeS002G002082F01LogY
  have hBridge10 : (q11EdgeS002G002082F01LogY ^ 2) = N3.frac (3014146127734017255225) (4597259218582508277229369) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4597259218582508277229369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4597259218582508277229369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (3014146127734017255225 : Int) * (4597259218582508277229369 : Int) = (3014146127734017255225 : Int) * 1 * 4597259218582508277229369 := rfl
  have hBridge15 : (q11EdgeS002G002082F01LogP0 * (q11EdgeS002G002082F01LogY ^ 2)) = N3.frac (3014146127734017255225) (4597259218582508277229369) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (4597259218582508277229369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (4597259218582508277229369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (3014146127734017255225 : Int) * 4597259218582508277229369 = (3014146127734017255225 : Int) * 4597259218582508277229369 := rfl
  have hBridge19 : (q11EdgeS002G002082F01LogP0 * (q11EdgeS002G002082F01LogY ^ 2)) = q11EdgeS002G002082F01LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G002082F01LogY ^ 2) 0 q11EdgeS002G002082F01LogP0 q11EdgeS002G002082F01LogP1 q11EdgeS002G002082F01LogP0_exact hBridge19
theorem q11EdgeS002G002082F01LogP2_exact : (q11EdgeS002G002082F01LogY ^ 2) ^ (2 : Nat) = q11EdgeS002G002082F01LogP2 := by
  have hBridge1 : q11EdgeS002G002082F01LogP2 = N3.frac (9085076879333970663513989858118042789800625) (21134792322841854618447348164187611411027036138161) := rfl
  have hBridge2 : q11EdgeS002G002082F01LogP1 = N3.frac (3014146127734017255225) (4597259218582508277229369) := rfl
  have hBridge3 : q11EdgeS002G002082F01LogY = N3.frac (-54901239765) (2144122015787) := rfl
  have hInt4 : (2144122015787 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2144122015787 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4597259218582508277229369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-54901239765 : Int) * (-54901239765 : Int) * (4597259218582508277229369 : Int) = (3014146127734017255225 : Int) * 2144122015787 * 2144122015787 := rfl
  have hBridge8 : (q11EdgeS002G002082F01LogY * q11EdgeS002G002082F01LogY) = N3.frac (3014146127734017255225) (4597259218582508277229369) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G002082F01LogY ^ 2) = (q11EdgeS002G002082F01LogY * q11EdgeS002G002082F01LogY) := pow_two q11EdgeS002G002082F01LogY
  have hBridge10 : (q11EdgeS002G002082F01LogY ^ 2) = N3.frac (3014146127734017255225) (4597259218582508277229369) := hBridge9.trans hBridge8
  have hInt11 : (4597259218582508277229369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4597259218582508277229369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (21134792322841854618447348164187611411027036138161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3014146127734017255225 : Int) * (3014146127734017255225 : Int) * (21134792322841854618447348164187611411027036138161 : Int) = (9085076879333970663513989858118042789800625 : Int) * 4597259218582508277229369 * 4597259218582508277229369 := rfl
  have hBridge15 : (q11EdgeS002G002082F01LogP1 * (q11EdgeS002G002082F01LogY ^ 2)) = N3.frac (9085076879333970663513989858118042789800625) (21134792322841854618447348164187611411027036138161) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (21134792322841854618447348164187611411027036138161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (21134792322841854618447348164187611411027036138161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (9085076879333970663513989858118042789800625 : Int) * 21134792322841854618447348164187611411027036138161 = (9085076879333970663513989858118042789800625 : Int) * 21134792322841854618447348164187611411027036138161 := rfl
  have hBridge19 : (q11EdgeS002G002082F01LogP1 * (q11EdgeS002G002082F01LogY ^ 2)) = q11EdgeS002G002082F01LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G002082F01LogY ^ 2) 1 q11EdgeS002G002082F01LogP1 q11EdgeS002G002082F01LogP2 q11EdgeS002G002082F01LogP1_exact hBridge19
theorem q11EdgeS002G002082F01LogP3_exact : (q11EdgeS002G002082F01LogY ^ 2) ^ (3 : Nat) = q11EdgeS002G002082F01LogP3 := by
  have hBridge1 : q11EdgeS002G002082F01LogP3 = N3.frac (27383749296010337209439142413696989072742121898547931387489515625) (97162118839011539566452046853041044587064717162234224681090758310570850409) := rfl
  have hBridge2 : q11EdgeS002G002082F01LogP2 = N3.frac (9085076879333970663513989858118042789800625) (21134792322841854618447348164187611411027036138161) := rfl
  have hBridge3 : q11EdgeS002G002082F01LogY = N3.frac (-54901239765) (2144122015787) := rfl
  have hInt4 : (2144122015787 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2144122015787 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4597259218582508277229369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-54901239765 : Int) * (-54901239765 : Int) * (4597259218582508277229369 : Int) = (3014146127734017255225 : Int) * 2144122015787 * 2144122015787 := rfl
  have hBridge8 : (q11EdgeS002G002082F01LogY * q11EdgeS002G002082F01LogY) = N3.frac (3014146127734017255225) (4597259218582508277229369) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G002082F01LogY ^ 2) = (q11EdgeS002G002082F01LogY * q11EdgeS002G002082F01LogY) := pow_two q11EdgeS002G002082F01LogY
  have hBridge10 : (q11EdgeS002G002082F01LogY ^ 2) = N3.frac (3014146127734017255225) (4597259218582508277229369) := hBridge9.trans hBridge8
  have hInt11 : (21134792322841854618447348164187611411027036138161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4597259218582508277229369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (97162118839011539566452046853041044587064717162234224681090758310570850409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9085076879333970663513989858118042789800625 : Int) * (3014146127734017255225 : Int) * (97162118839011539566452046853041044587064717162234224681090758310570850409 : Int) = (27383749296010337209439142413696989072742121898547931387489515625 : Int) * 21134792322841854618447348164187611411027036138161 * 4597259218582508277229369 := rfl
  have hBridge15 : (q11EdgeS002G002082F01LogP2 * (q11EdgeS002G002082F01LogY ^ 2)) = N3.frac (27383749296010337209439142413696989072742121898547931387489515625) (97162118839011539566452046853041044587064717162234224681090758310570850409) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (97162118839011539566452046853041044587064717162234224681090758310570850409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (97162118839011539566452046853041044587064717162234224681090758310570850409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (27383749296010337209439142413696989072742121898547931387489515625 : Int) * 97162118839011539566452046853041044587064717162234224681090758310570850409 = (27383749296010337209439142413696989072742121898547931387489515625 : Int) * 97162118839011539566452046853041044587064717162234224681090758310570850409 := rfl
  have hBridge19 : (q11EdgeS002G002082F01LogP2 * (q11EdgeS002G002082F01LogY ^ 2)) = q11EdgeS002G002082F01LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G002082F01LogY ^ 2) 2 q11EdgeS002G002082F01LogP2 q11EdgeS002G002082F01LogP3 q11EdgeS002G002082F01LogP2_exact hBridge19
theorem q11EdgeS002G002082F01LogP4_exact : (q11EdgeS002G002082F01LogY ^ 2) ^ (4 : Nat) = q11EdgeS002G002082F01LogP4 := by
  have hBridge1 : q11EdgeS002G002082F01LogP4 = N3.frac (82538621903408678947822012710145416641346733354291124495677778284346414537527250390625) (446679446529654996737111226282067380194538025163970507127783433738079502869865483263108660680461921) := rfl
  have hBridge2 : q11EdgeS002G002082F01LogP3 = N3.frac (27383749296010337209439142413696989072742121898547931387489515625) (97162118839011539566452046853041044587064717162234224681090758310570850409) := rfl
  have hBridge3 : q11EdgeS002G002082F01LogY = N3.frac (-54901239765) (2144122015787) := rfl
  have hInt4 : (2144122015787 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2144122015787 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4597259218582508277229369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-54901239765 : Int) * (-54901239765 : Int) * (4597259218582508277229369 : Int) = (3014146127734017255225 : Int) * 2144122015787 * 2144122015787 := rfl
  have hBridge8 : (q11EdgeS002G002082F01LogY * q11EdgeS002G002082F01LogY) = N3.frac (3014146127734017255225) (4597259218582508277229369) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G002082F01LogY ^ 2) = (q11EdgeS002G002082F01LogY * q11EdgeS002G002082F01LogY) := pow_two q11EdgeS002G002082F01LogY
  have hBridge10 : (q11EdgeS002G002082F01LogY ^ 2) = N3.frac (3014146127734017255225) (4597259218582508277229369) := hBridge9.trans hBridge8
  have hInt11 : (97162118839011539566452046853041044587064717162234224681090758310570850409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4597259218582508277229369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (446679446529654996737111226282067380194538025163970507127783433738079502869865483263108660680461921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (27383749296010337209439142413696989072742121898547931387489515625 : Int) * (3014146127734017255225 : Int) * (446679446529654996737111226282067380194538025163970507127783433738079502869865483263108660680461921 : Int) = (82538621903408678947822012710145416641346733354291124495677778284346414537527250390625 : Int) * 97162118839011539566452046853041044587064717162234224681090758310570850409 * 4597259218582508277229369 := rfl
  have hBridge15 : (q11EdgeS002G002082F01LogP3 * (q11EdgeS002G002082F01LogY ^ 2)) = N3.frac (82538621903408678947822012710145416641346733354291124495677778284346414537527250390625) (446679446529654996737111226282067380194538025163970507127783433738079502869865483263108660680461921) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (446679446529654996737111226282067380194538025163970507127783433738079502869865483263108660680461921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (446679446529654996737111226282067380194538025163970507127783433738079502869865483263108660680461921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (82538621903408678947822012710145416641346733354291124495677778284346414537527250390625 : Int) * 446679446529654996737111226282067380194538025163970507127783433738079502869865483263108660680461921 = (82538621903408678947822012710145416641346733354291124495677778284346414537527250390625 : Int) * 446679446529654996737111226282067380194538025163970507127783433738079502869865483263108660680461921 := rfl
  have hBridge19 : (q11EdgeS002G002082F01LogP3 * (q11EdgeS002G002082F01LogY ^ 2)) = q11EdgeS002G002082F01LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G002082F01LogY ^ 2) 3 q11EdgeS002G002082F01LogP3 q11EdgeS002G002082F01LogP4 q11EdgeS002G002082F01LogP3_exact hBridge19
theorem q11EdgeS002G002082F01LogP5_exact : (q11EdgeS002G002082F01LogY ^ 2) ^ (5 : Nat) = q11EdgeS002G002082F01LogP5 := by
  have hBridge1 : q11EdgeS002G002082F01LogP5 = N3.frac (248783467598661410448358258288353135937652606637633679193358732333623615296926322703767370949742871572265625) (2053501203309789018981201887241353851021969219932695158150425189539734290250651466270162465020011658442567269557436987357849) := rfl
  have hBridge2 : q11EdgeS002G002082F01LogP4 = N3.frac (82538621903408678947822012710145416641346733354291124495677778284346414537527250390625) (446679446529654996737111226282067380194538025163970507127783433738079502869865483263108660680461921) := rfl
  have hBridge3 : q11EdgeS002G002082F01LogY = N3.frac (-54901239765) (2144122015787) := rfl
  have hInt4 : (2144122015787 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2144122015787 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4597259218582508277229369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-54901239765 : Int) * (-54901239765 : Int) * (4597259218582508277229369 : Int) = (3014146127734017255225 : Int) * 2144122015787 * 2144122015787 := rfl
  have hBridge8 : (q11EdgeS002G002082F01LogY * q11EdgeS002G002082F01LogY) = N3.frac (3014146127734017255225) (4597259218582508277229369) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G002082F01LogY ^ 2) = (q11EdgeS002G002082F01LogY * q11EdgeS002G002082F01LogY) := pow_two q11EdgeS002G002082F01LogY
  have hBridge10 : (q11EdgeS002G002082F01LogY ^ 2) = N3.frac (3014146127734017255225) (4597259218582508277229369) := hBridge9.trans hBridge8
  have hInt11 : (446679446529654996737111226282067380194538025163970507127783433738079502869865483263108660680461921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4597259218582508277229369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2053501203309789018981201887241353851021969219932695158150425189539734290250651466270162465020011658442567269557436987357849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (82538621903408678947822012710145416641346733354291124495677778284346414537527250390625 : Int) * (3014146127734017255225 : Int) * (2053501203309789018981201887241353851021969219932695158150425189539734290250651466270162465020011658442567269557436987357849 : Int) = (248783467598661410448358258288353135937652606637633679193358732333623615296926322703767370949742871572265625 : Int) * 446679446529654996737111226282067380194538025163970507127783433738079502869865483263108660680461921 * 4597259218582508277229369 := rfl
  have hBridge15 : (q11EdgeS002G002082F01LogP4 * (q11EdgeS002G002082F01LogY ^ 2)) = N3.frac (248783467598661410448358258288353135937652606637633679193358732333623615296926322703767370949742871572265625) (2053501203309789018981201887241353851021969219932695158150425189539734290250651466270162465020011658442567269557436987357849) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (2053501203309789018981201887241353851021969219932695158150425189539734290250651466270162465020011658442567269557436987357849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2053501203309789018981201887241353851021969219932695158150425189539734290250651466270162465020011658442567269557436987357849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (248783467598661410448358258288353135937652606637633679193358732333623615296926322703767370949742871572265625 : Int) * 2053501203309789018981201887241353851021969219932695158150425189539734290250651466270162465020011658442567269557436987357849 = (248783467598661410448358258288353135937652606637633679193358732333623615296926322703767370949742871572265625 : Int) * 2053501203309789018981201887241353851021969219932695158150425189539734290250651466270162465020011658442567269557436987357849 := rfl
  have hBridge19 : (q11EdgeS002G002082F01LogP4 * (q11EdgeS002G002082F01LogY ^ 2)) = q11EdgeS002G002082F01LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G002082F01LogY ^ 2) 4 q11EdgeS002G002082F01LogP4 q11EdgeS002G002082F01LogP5 q11EdgeS002G002082F01LogP4_exact hBridge19
theorem q11EdgeS002G002082F01LogP6_exact : (q11EdgeS002G002082F01LogY ^ 2) ^ (6 : Nat) = q11EdgeS002G002082F01LogP6 := by
  have hBridge1 : q11EdgeS002G002082F01LogP6 = N3.frac (749869725506746638719403548109736319251058693194755119639145196575548660679280295660403772227211714386847498219968469297119140625) (9440477337286201125374928761021533786631355327428636226296096403778129682831488903566984668835908781418360559676485388316831163995093167769455467281) := rfl
  have hBridge2 : q11EdgeS002G002082F01LogP5 = N3.frac (248783467598661410448358258288353135937652606637633679193358732333623615296926322703767370949742871572265625) (2053501203309789018981201887241353851021969219932695158150425189539734290250651466270162465020011658442567269557436987357849) := rfl
  have hBridge3 : q11EdgeS002G002082F01LogY = N3.frac (-54901239765) (2144122015787) := rfl
  have hInt4 : (2144122015787 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2144122015787 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4597259218582508277229369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-54901239765 : Int) * (-54901239765 : Int) * (4597259218582508277229369 : Int) = (3014146127734017255225 : Int) * 2144122015787 * 2144122015787 := rfl
  have hBridge8 : (q11EdgeS002G002082F01LogY * q11EdgeS002G002082F01LogY) = N3.frac (3014146127734017255225) (4597259218582508277229369) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G002082F01LogY ^ 2) = (q11EdgeS002G002082F01LogY * q11EdgeS002G002082F01LogY) := pow_two q11EdgeS002G002082F01LogY
  have hBridge10 : (q11EdgeS002G002082F01LogY ^ 2) = N3.frac (3014146127734017255225) (4597259218582508277229369) := hBridge9.trans hBridge8
  have hInt11 : (2053501203309789018981201887241353851021969219932695158150425189539734290250651466270162465020011658442567269557436987357849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4597259218582508277229369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (9440477337286201125374928761021533786631355327428636226296096403778129682831488903566984668835908781418360559676485388316831163995093167769455467281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (248783467598661410448358258288353135937652606637633679193358732333623615296926322703767370949742871572265625 : Int) * (3014146127734017255225 : Int) * (9440477337286201125374928761021533786631355327428636226296096403778129682831488903566984668835908781418360559676485388316831163995093167769455467281 : Int) = (749869725506746638719403548109736319251058693194755119639145196575548660679280295660403772227211714386847498219968469297119140625 : Int) * 2053501203309789018981201887241353851021969219932695158150425189539734290250651466270162465020011658442567269557436987357849 * 4597259218582508277229369 := rfl
  have hBridge15 : (q11EdgeS002G002082F01LogP5 * (q11EdgeS002G002082F01LogY ^ 2)) = N3.frac (749869725506746638719403548109736319251058693194755119639145196575548660679280295660403772227211714386847498219968469297119140625) (9440477337286201125374928761021533786631355327428636226296096403778129682831488903566984668835908781418360559676485388316831163995093167769455467281) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (9440477337286201125374928761021533786631355327428636226296096403778129682831488903566984668835908781418360559676485388316831163995093167769455467281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (9440477337286201125374928761021533786631355327428636226296096403778129682831488903566984668835908781418360559676485388316831163995093167769455467281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (749869725506746638719403548109736319251058693194755119639145196575548660679280295660403772227211714386847498219968469297119140625 : Int) * 9440477337286201125374928761021533786631355327428636226296096403778129682831488903566984668835908781418360559676485388316831163995093167769455467281 = (749869725506746638719403548109736319251058693194755119639145196575548660679280295660403772227211714386847498219968469297119140625 : Int) * 9440477337286201125374928761021533786631355327428636226296096403778129682831488903566984668835908781418360559676485388316831163995093167769455467281 := rfl
  have hBridge19 : (q11EdgeS002G002082F01LogP5 * (q11EdgeS002G002082F01LogY ^ 2)) = q11EdgeS002G002082F01LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G002082F01LogY ^ 2) 5 q11EdgeS002G002082F01LogP5 q11EdgeS002G002082F01LogP6 q11EdgeS002G002082F01LogP5_exact hBridge19
def q11EdgeS002G002082F01LogPositive : QI := ⟨((2992174217093 : Rat) / 1099511627776), ((2992174217095 : Rat) / 1099511627776)⟩
theorem q11EdgeS002G002082F01LogPositive_exact : logPos q11EdgeS002G002082F01LogArgument q11EdgeS002G002082F01LogK = q11EdgeS002G002082F01LogPositive := by
  refine q11LogPos082_exact q11EdgeS002G002082F01LogArgument q11EdgeS002G002082F01LogK q11EdgeS002G002082F01LogDown q11EdgeS002G002082F01LogUp q11EdgeS002G002082F01LogY q11EdgeS002G002082F01LogH0 q11EdgeS002G002082F01LogP6 q11EdgeS002G002082F01LogPositive
    q11EdgeS002G002082F01LogDown_exact q11EdgeS002G002082F01LogUp_exact q11EdgeS002G002082F01LogY_exact q11EdgeS002G002082F01LogH0_exact q11EdgeS002G002082F01LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G002082F01LogDown = N3.frac (1044610388011) (1099511627776) := rfl
  have hBridge5 : q11EdgeS002G002082F01LogUp = N3.frac (261152597003) (274877906944) := rfl
  have hBridge6 : q11EdgeS002G002082F01LogY = N3.frac (-54901239765) (2144122015787) := rfl
  have hBridge7 : q11EdgeS002G002082F01LogH0 = N3.frac (158154162754711627117762004142763856538174223015878266046381189260745746018616194630821336591152325532011031166316301130169148) (158119592654853754461552545317584246528691629934817527177582739594559540349300162902802509806540897700077679755922648026554373) := rfl
  have hBridge8 : q11EdgeS002G002082F01LogP6 = N3.frac (749869725506746638719403548109736319251058693194755119639145196575548660679280295660403772227211714386847498219968469297119140625) (9440477337286201125374928761021533786631355327428636226296096403778129682831488903566984668835908781418360559676485388316831163995093167769455467281) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt11 : (0 : Int) * 1099511627776 < (1044610388011 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1044610388010 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS002G002082F01LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (2144122015787 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2144122015786 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-54901239765 : Int) * 1 < (0 : Int) * 2144122015787 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 54901239764 rfl
  have hBridge16 : q11EdgeS002G002082F01LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS002G002082F01LogY) = N3.frac (54901239765) (2144122015787) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-54901239765) (2144122015787))
  have hInt18 : (2144122015787 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (158119592654853754461552545317584246528691629934817527177582739594559540349300162902802509806540897700077679755922648026554373 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (339027699738544350965789188255959402764293854907555587788017360337464900752133627377884394677963304974347106864754710238742659740719886551 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-54901239765 : Int) * (158154162754711627117762004142763856538174223015878266046381189260745746018616194630821336591152325532011031166316301130169148 : Int) * (339027699738544350965789188255959402764293854907555587788017360337464900752133627377884394677963304974347106864754710238742659740719886551 : Int) = (-8682859609229255923825527679648801777578365893137314086264832282190045304871841854938627859068621601670268804686818840175356869353770220 : Int) * 2144122015787 * 158119592654853754461552545317584246528691629934817527177582739594559540349300162902802509806540897700077679755922648026554373 := rfl
  have hBridge22 : (q11EdgeS002G002082F01LogY * q11EdgeS002G002082F01LogH0) = N3.frac (-8682859609229255923825527679648801777578365893137314086264832282190045304871841854938627859068621601670268804686818840175356869353770220) (339027699738544350965789188255959402764293854907555587788017360337464900752133627377884394677963304974347106864754710238742659740719886551) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (339027699738544350965789188255959402764293854907555587788017360337464900752133627377884394677963304974347106864754710238742659740719886551 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (339027699738544350965789188255959402764293854907555587788017360337464900752133627377884394677963304974347106864754710238742659740719886551 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-8682859609229255923825527679648801777578365893137314086264832282190045304871841854938627859068621601670268804686818840175356869353770220 : Int) * (339027699738544350965789188255959402764293854907555587788017360337464900752133627377884394677963304974347106864754710238742659740719886551 : Int) = (-17365719218458511847651055359297603555156731786274628172529664564380090609743683709877255718137243203340537609373637680350713738707540440 : Int) * 1 * 339027699738544350965789188255959402764293854907555587788017360337464900752133627377884394677963304974347106864754710238742659740719886551 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS002G002082F01LogY * q11EdgeS002G002082F01LogH0)) = N3.frac (-17365719218458511847651055359297603555156731786274628172529664564380090609743683709877255718137243203340537609373637680350713738707540440) (339027699738544350965789188255959402764293854907555587788017360337464900752133627377884394677963304974347106864754710238742659740719886551) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (2144122015787 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (9440477337286201125374928761021533786631355327428636226296096403778129682831488903566984668835908781418360559676485388316831163995093167769455467281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (20241535298413579853078400171233013415906548736906148916914318917998044898257350953754565622725773375144790012186323359381335494365300739054716234993865743965147 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (54901239765 : Int) * (749869725506746638719403548109736319251058693194755119639145196575548660679280295660403772227211714386847498219968469297119140625 : Int) * (20241535298413579853078400171233013415906548736906148916914318917998044898257350953754565622725773375144790012186323359381335494365300739054716234993865743965147 : Int) = (41168777592560633337441806752564346194130958545172824663769970716842253956377795279691916515756598388969014462264899643621178963223876953125 : Int) * 2144122015787 * 9440477337286201125374928761021533786631355327428636226296096403778129682831488903566984668835908781418360559676485388316831163995093167769455467281 := rfl
  have hBridge32 : ((-q11EdgeS002G002082F01LogY) * q11EdgeS002G002082F01LogP6) = N3.frac (41168777592560633337441806752564346194130958545172824663769970716842253956377795279691916515756598388969014462264899643621178963223876953125) (20241535298413579853078400171233013415906548736906148916914318917998044898257350953754565622725773375144790012186323359381335494365300739054716234993865743965147) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (2144122015787 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (2144122015787 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (4597259218582508277229369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-54901239765 : Int) * (-54901239765 : Int) * (4597259218582508277229369 : Int) = (3014146127734017255225 : Int) * 2144122015787 * 2144122015787 := rfl
  have hBridge37 : (q11EdgeS002G002082F01LogY * q11EdgeS002G002082F01LogY) = N3.frac (3014146127734017255225) (4597259218582508277229369) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS002G002082F01LogY ^ 2) = (q11EdgeS002G002082F01LogY * q11EdgeS002G002082F01LogY) := pow_two q11EdgeS002G002082F01LogY
  have hBridge39 : (q11EdgeS002G002082F01LogY ^ 2) = N3.frac (3014146127734017255225) (4597259218582508277229369) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (4597259218582508277229369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (4597259218582508277229369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 4597259218582508277229369 - (3014146127734017255225 : Int) * 1) * (4597259218582508277229369 : Int) = (4594245072454774259974144 : Int) * 1 * 4597259218582508277229369 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS002G002082F01LogY ^ 2)) = N3.frac (4594245072454774259974144) (4597259218582508277229369) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (20241535298413579853078400171233013415906548736906148916914318917998044898257350953754565622725773375144790012186323359381335494365300739054716234993865743965147 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (4597259218582508277229369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (20228264142201092781004522327519857421408485755838284165343110614461263011561506294973625758090673892999524721414627315549018605522320196693708762795570439913472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (4594245072454774259974144 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (41168777592560633337441806752564346194130958545172824663769970716842253956377795279691916515756598388969014462264899643621178963223876953125 : Int) * 4597259218582508277229369 * (20228264142201092781004522327519857421408485755838284165343110614461263011561506294973625758090673892999524721414627315549018605522320196693708762795570439913472 : Int) = (41168777592560633337441806752564346194130958545172824663769970716842253956377795279691916515756598388969014462264899643621178963223876953125 : Int) * 20241535298413579853078400171233013415906548736906148916914318917998044898257350953754565622725773375144790012186323359381335494365300739054716234993865743965147 * (4594245072454774259974144 : Int) := rfl
  have hBridge50 : (((-q11EdgeS002G002082F01LogY) * q11EdgeS002G002082F01LogP6) / ((1 : Rat) - (q11EdgeS002G002082F01LogY ^ 2))) = N3.frac (41168777592560633337441806752564346194130958545172824663769970716842253956377795279691916515756598388969014462264899643621178963223876953125) (20228264142201092781004522327519857421408485755838284165343110614461263011561506294973625758090673892999524721414627315549018605522320196693708762795570439913472) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (20228264142201092781004522327519857421408485755838284165343110614461263011561506294973625758090673892999524721414627315549018605522320196693708762795570439913472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (10114132071100546390502261163759928710704242877919142082671555307230631505780753147486812879045336946499762360707313657774509302761160098346854381397785219956736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (41168777592560633337441806752564346194130958545172824663769970716842253956377795279691916515756598388969014462264899643621178963223876953125 : Int) * (10114132071100546390502261163759928710704242877919142082671555307230631505780753147486812879045336946499762360707313657774509302761160098346854381397785219956736 : Int) = (41168777592560633337441806752564346194130958545172824663769970716842253956377795279691916515756598388969014462264899643621178963223876953125 : Int) * 1 * 20228264142201092781004522327519857421408485755838284165343110614461263011561506294973625758090673892999524721414627315549018605522320196693708762795570439913472 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS002G002082F01LogY) * q11EdgeS002G002082F01LogP6) / ((1 : Rat) - (q11EdgeS002G002082F01LogY ^ 2)))) = N3.frac (41168777592560633337441806752564346194130958545172824663769970716842253956377795279691916515756598388969014462264899643621178963223876953125) (10114132071100546390502261163759928710704242877919142082671555307230631505780753147486812879045336946499762360707313657774509302761160098346854381397785219956736) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hBridge61 : (q11EdgeS002G002082F01LogK : Rat) = (4 : Rat) := by simp only [q11EdgeS002G002082F01LogK, Int.cast_ofNat]
  have hBridge62 : (q11EdgeS002G002082F01LogK : Rat) = N3.frac (4) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (4 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS002G002082F01LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((261152597003 : Int) * 1099511627776 - (1044610388011 : Int) * 274877906944) * (1099511627776 : Int) = (1 : Int) * 274877906944 * 1099511627776 := rfl
  have hBridge71 : (q11EdgeS002G002082F01LogUp - q11EdgeS002G002082F01LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (1044610388011 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (1044610388011 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 1099511627776 * (1044610388011 : Int) = (1 : Int) * 1099511627776 * (1044610388011 : Int) := rfl
  have hBridge77 : ((q11EdgeS002G002082F01LogUp - q11EdgeS002G002082F01LogDown) / q11EdgeS002G002082F01LogDown) = N3.frac (1) (1044610388011) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (339027699738544350965789188255959402764293854907555587788017360337464900752133627377884394677963304974347106864754710238742659740719886551 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (10114132071100546390502261163759928710704242877919142082671555307230631505780753147486812879045336946499762360707313657774509302761160098346854381397785219956736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (778788169474742072068674109609514510724226701599773940365709758656758625945117992356484591686490944880481701774463151648637216312609327572707787367629461936668672 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-17365719218458511847651055359297603555156731786274628172529664564380090609743683709877255718137243203340537609373637680350713738707540440 : Int) * 10114132071100546390502261163759928710704242877919142082671555307230631505780753147486812879045336946499762360707313657774509302761160098346854381397785219956736 - (41168777592560633337441806752564346194130958545172824663769970716842253956377795279691916515756598388969014462264899643621178963223876953125 : Int) * 339027699738544350965789188255959402764293854907555587788017360337464900752133627377884394677963304974347106864754710238742659740719886551) * (778788169474742072068674109609514510724226701599773940365709758656758625945117992356484591686490944880481701774463151648637216312609327572707787367629461936668672 : Int) = (-39891184974518095802678853819705410102782634762906325039386167270772143380617110308213243921622991026864680512756539015302749126045127732978890122964764642582305 : Int) * 339027699738544350965789188255959402764293854907555587788017360337464900752133627377884394677963304974347106864754710238742659740719886551 * 10114132071100546390502261163759928710704242877919142082671555307230631505780753147486812879045336946499762360707313657774509302761160098346854381397785219956736 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS002G002082F01LogY * q11EdgeS002G002082F01LogH0)) - ((2 : Rat) * (((-q11EdgeS002G002082F01LogY) * q11EdgeS002G002082F01LogP6) / ((1 : Rat) - (q11EdgeS002G002082F01LogY ^ 2))))) = N3.frac (-39891184974518095802678853819705410102782634762906325039386167270772143380617110308213243921622991026864680512756539015302749126045127732978890122964764642582305) (778788169474742072068674109609514510724226701599773940365709758656758625945117992356484591686490944880481701774463151648637216312609327572707787367629461936668672) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (4 : Int) * (693147180559945309417 : Int) * (250000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS002G002082F01LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (250000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (778788169474742072068674109609514510724226701599773940365709758656758625945117992356484591686490944880481701774463151648637216312609327572707787367629461936668672 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (371355137574549709352814726643330817567933417129408807928900603607539475414809223345033927767987701835862017523986411880797012478165305887559789356055003136000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-39891184974518095802678853819705410102782634762906325039386167270772143380617110308213243921622991026864680512756539015302749126045127732978890122964764642582305 : Int) * 250000000000000000000 + (693147180559945309417 : Int) * 778788169474742072068674109609514510724226701599773940365709758656758625945117992356484591686490944880481701774463151648637216312609327572707787367629461936668672) * (371355137574549709352814726643330817567933417129408807928900603607539475414809223345033927767987701835862017523986411880797012478165305887559789356055003136000000000000000000000 : Int) = (1010593467104394544711917869321214617405163598935101889281219661768055821642406838789421838285756111986179802872564341372390818495912612285651235529920511680157423658519980623723 : Int) * 778788169474742072068674109609514510724226701599773940365709758656758625945117992356484591686490944880481701774463151648637216312609327572707787367629461936668672 * 250000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS002G002082F01LogY * q11EdgeS002G002082F01LogH0)) - ((2 : Rat) * (((-q11EdgeS002G002082F01LogY) * q11EdgeS002G002082F01LogP6) / ((1 : Rat) - (q11EdgeS002G002082F01LogY ^ 2))))) + ((q11EdgeS002G002082F01LogK : Rat) * L2.lo)) = N3.frac (1010593467104394544711917869321214617405163598935101889281219661768055821642406838789421838285756111986179802872564341372390818495912612285651235529920511680157423658519980623723) (371355137574549709352814726643330817567933417129408807928900603607539475414809223345033927767987701835862017523986411880797012478165305887559789356055003136000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (339027699738544350965789188255959402764293854907555587788017360337464900752133627377884394677963304974347106864754710238742659740719886551 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (10114132071100546390502261163759928710704242877919142082671555307230631505780753147486812879045336946499762360707313657774509302761160098346854381397785219956736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (778788169474742072068674109609514510724226701599773940365709758656758625945117992356484591686490944880481701774463151648637216312609327572707787367629461936668672 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-17365719218458511847651055359297603555156731786274628172529664564380090609743683709877255718137243203340537609373637680350713738707540440 : Int) * 10114132071100546390502261163759928710704242877919142082671555307230631505780753147486812879045336946499762360707313657774509302761160098346854381397785219956736 + (41168777592560633337441806752564346194130958545172824663769970716842253956377795279691916515756598388969014462264899643621178963223876953125 : Int) * 339027699738544350965789188255959402764293854907555587788017360337464900752133627377884394677963304974347106864754710238742659740719886551) * (778788169474742072068674109609514510724226701599773940365709758656758625945117992356484591686490944880481701774463151648637216312609327572707787367629461936668672 : Int) = (-39891184974518095796338862070451072568816596523011415725489999654815528382396534817819536812340810553792125369330022863401520898856333187861228562628287591801055 : Int) * 339027699738544350965789188255959402764293854907555587788017360337464900752133627377884394677963304974347106864754710238742659740719886551 * 10114132071100546390502261163759928710704242877919142082671555307230631505780753147486812879045336946499762360707313657774509302761160098346854381397785219956736 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS002G002082F01LogY * q11EdgeS002G002082F01LogH0)) + ((2 : Rat) * (((-q11EdgeS002G002082F01LogY) * q11EdgeS002G002082F01LogP6) / ((1 : Rat) - (q11EdgeS002G002082F01LogY ^ 2))))) = N3.frac (-39891184974518095796338862070451072568816596523011415725489999654815528382396534817819536812340810553792125369330022863401520898856333187861228562628287591801055) (778788169474742072068674109609514510724226701599773940365709758656758625945117992356484591686490944880481701774463151648637216312609327572707787367629461936668672) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (778788169474742072068674109609514510724226701599773940365709758656758625945117992356484591686490944880481701774463151648637216312609327572707787367629461936668672 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (1044610388011 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (778788169474742072068674109609514510724226701599773940365709758656758625945117992356484591686490944880481701774463151648637216312609327572707787367629461936668672 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-39891184974518095796338862070451072568816596523011415725489999654815528382396534817819536812340810553792125369330022863401520898856333187861228562628287591801055 : Int) * 1044610388011 + (1 : Int) * 778788169474742072068674109609514510724226701599773940365709758656758625945117992356484591686490944880481701774463151648637216312609327572707787367629461936668672) * (778788169474742072068674109609514510724226701599773940365709758656758625945117992356484591686490944880481701774463151648637216312609327572707787367629461936668672 : Int) = (-39891184973772566000337502332572743952681053272079532664568798834155513512211749270413047349654160334881093639792540652618115548181206877079047313484799470919903 : Int) * 778788169474742072068674109609514510724226701599773940365709758656758625945117992356484591686490944880481701774463151648637216312609327572707787367629461936668672 * 1044610388011 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS002G002082F01LogY * q11EdgeS002G002082F01LogH0)) + ((2 : Rat) * (((-q11EdgeS002G002082F01LogY) * q11EdgeS002G002082F01LogP6) / ((1 : Rat) - (q11EdgeS002G002082F01LogY ^ 2))))) + ((q11EdgeS002G002082F01LogUp - q11EdgeS002G002082F01LogDown) / q11EdgeS002G002082F01LogDown)) = N3.frac (-39891184973772566000337502332572743952681053272079532664568798834155513512211749270413047349654160334881093639792540652618115548181206877079047313484799470919903) (778788169474742072068674109609514510724226701599773940365709758656758625945117992356484591686490944880481701774463151648637216312609327572707787367629461936668672) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (125000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (4 : Int) * (693147180559945309418 : Int) * (125000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS002G002082F01LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (125000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (778788169474742072068674109609514510724226701599773940365709758656758625945117992356484591686490944880481701774463151648637216312609327572707787367629461936668672 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (125000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (371355137574549709352814726643330817567933417129408807928900603607539475414809223345033927767987701835862017523986411880797012478165305887559789356055003136000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-39891184973772566000337502332572743952681053272079532664568798834155513512211749270413047349654160334881093639792540652618115548181206877079047313484799470919903 : Int) * 125000000000000000000 + (346573590279972654709 : Int) * 778788169474742072068674109609514510724226701599773940365709758656758625945117992356484591686490944880481701774463151648637216312609327572707787367629461936668672) * (371355137574549709352814726643330817567933417129408807928900603607539475414809223345033927767987701835862017523986411880797012478165305887559789356055003136000000000000000000000 : Int) = (1010593467104750041025707477401616817359375920182805847038079572372063411759798520495100411453437473499989734265095718278884272658968877860342241081606990524777762646571642042517 : Int) * 778788169474742072068674109609514510724226701599773940365709758656758625945117992356484591686490944880481701774463151648637216312609327572707787367629461936668672 * 125000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS002G002082F01LogY * q11EdgeS002G002082F01LogH0)) + ((2 : Rat) * (((-q11EdgeS002G002082F01LogY) * q11EdgeS002G002082F01LogP6) / ((1 : Rat) - (q11EdgeS002G002082F01LogY ^ 2))))) + ((q11EdgeS002G002082F01LogUp - q11EdgeS002G002082F01LogDown) / q11EdgeS002G002082F01LogDown)) + ((q11EdgeS002G002082F01LogK : Rat) * L2.hi)) = N3.frac (1010593467104750041025707477401616817359375920182805847038079572372063411759798520495100411453437473499989734265095718278884272658968877860342241081606990524777762646571642042517) (371355137574549709352814726643330817567933417129408807928900603607539475414809223345033927767987701835862017523986411880797012478165305887559789356055003136000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (371355137574549709352814726643330817567933417129408807928900603607539475414809223345033927767987701835862017523986411880797012478165305887559789356055003136000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (2992174217093 : Int) * 371355137574549709352814726643330817567933417129408807928900603607539475414809223345033927767987701835862017523986411880797012478165305887559789356055003136000000000000000000000 ≤ (1010593467104394544711917869321214617405163598935101889281219661768055821642406838789421838285756111986179802872564341372390818495912612285651235529920511680157423658519980623723 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 152771674366125074301139286465707231575303137410182529606649331477163827409351274792625436092748396618531355856736176570218435700689661046594121834249763061757066609655491330048 rfl
  have hInt115 : (1010593467104394544711917869321214617405163598935101889281219661768055821642406838789421838285756111986179802872564341372390818495912612285651235529920511680157423658519980623723 : Int) * 1099511627776 < ((2992174217093 : Int)+1) * 371355137574549709352814726643330817567933417129408807928900603607539475414809223345033927767987701835862017523986411880797012478165305887559789356055003136000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 218583463208424635051675440177623585992630279719226278322251272130375648005457948552408491675239305217330661667250235310578576777475644840965667521805240074242933390344508669951 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS002G002082F01LogY * q11EdgeS002G002082F01LogH0)) - ((2 : Rat) * (((-q11EdgeS002G002082F01LogY) * q11EdgeS002G002082F01LogP6) / ((1 : Rat) - (q11EdgeS002G002082F01LogY ^ 2))))) + ((q11EdgeS002G002082F01LogK : Rat) * L2.lo))) = N3.frac (2992174217093) 1099511627776 := root129_rdn_cert (2992174217093 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (371355137574549709352814726643330817567933417129408807928900603607539475414809223345033927767987701835862017523986411880797012478165305887559789356055003136000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((2992174217095 : Int)-1) * 371355137574549709352814726643330817567933417129408807928900603607539475414809223345033927767987701835862017523986411880797012478165305887559789356055003136000000000000000000000 < (1010593467104750041025707477401616817359375920182805847038079572372063411759798520495100411453437473499989734265095718278884272658968877860342241081606990524777762646571642042517 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 172288867434755020624430116249798416985779616083355660287977486901963231567270177690041902069837863659725969945942895800259708326783977520087588936491461395355927969064070152191 rfl
  have hInt119 : (1010593467104750041025707477401616817359375920182805847038079572372063411759798520495100411453437473499989734265095718278884272658968877860342241081606990524777762646571642042517 : Int) * 1099511627776 ≤ (2992174217095 : Int) * 371355137574549709352814726643330817567933417129408807928900603607539475414809223345033927767987701835862017523986411880797012478165305887559789356055003136000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 199066270139794688728384610393532400582153801046053147640923116705576243847539045654992025698149838176136047578043516080537304151381328367472200419563541740644072030935929847808 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS002G002082F01LogY * q11EdgeS002G002082F01LogH0)) + ((2 : Rat) * (((-q11EdgeS002G002082F01LogY) * q11EdgeS002G002082F01LogP6) / ((1 : Rat) - (q11EdgeS002G002082F01LogY ^ 2))))) + ((q11EdgeS002G002082F01LogUp - q11EdgeS002G002082F01LogDown) / q11EdgeS002G002082F01LogDown)) + ((q11EdgeS002G002082F01LogK : Rat) * L2.hi))) = N3.frac (2992174217095) 1099511627776 := root129_rup_cert (2992174217095 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS002G002082F01LogPositive.lo = N3.frac (2992174217093) (1099511627776) := rfl
  have hBridge122 : q11EdgeS002G002082F01LogPositive.hi = N3.frac (2992174217095) (1099511627776) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (2992174217093 : Int) * 1099511627776 = (2992174217093 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS002G002082F01LogY * q11EdgeS002G002082F01LogH0)) - ((2 : Rat) * (((-q11EdgeS002G002082F01LogY) * q11EdgeS002G002082F01LogP6) / ((1 : Rat) - (q11EdgeS002G002082F01LogY ^ 2))))) + ((q11EdgeS002G002082F01LogK : Rat) * L2.lo))) = q11EdgeS002G002082F01LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (2992174217095 : Int) * 1099511627776 = (2992174217095 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS002G002082F01LogY * q11EdgeS002G002082F01LogH0)) + ((2 : Rat) * (((-q11EdgeS002G002082F01LogY) * q11EdgeS002G002082F01LogP6) / ((1 : Rat) - (q11EdgeS002G002082F01LogY ^ 2))))) + ((q11EdgeS002G002082F01LogUp - q11EdgeS002G002082F01LogDown) / q11EdgeS002G002082F01LogDown)) + ((q11EdgeS002G002082F01LogK : Rat) * L2.hi))) = q11EdgeS002G002082F01LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS002G002082F01LogValue : QI := ⟨((2992174217093 : Rat) / 1099511627776), ((2992174217095 : Rat) / 1099511627776)⟩
theorem q11EdgeS002G002082F01LogValue_exact : logI q11EdgeS002G002082F01LogArgument = q11EdgeS002G002082F01LogValue := by
  refine q11LogI082_exact q11EdgeS002G002082F01LogArgument q11EdgeS002G002082F01LogK q11EdgeS002G002082F01LogPositive q11EdgeS002G002082F01LogValue q11EdgeS002G002082F01LogK_exact q11EdgeS002G002082F01LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G002082F01LogArgument = N3.frac (612935238976470940762456644300501312401561) (40321816994100708375080764285314025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (40321816994100708375080764285314025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 40321816994100708375080764285314024999999 rfl
  have hInt7 : (0 : Int) * 40321816994100708375080764285314025000000 < (612935238976470940762456644300501312401561 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 612935238976470940762456644300501312401560 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS002G002082F01LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS002G002082F01LogPositive.lo = N3.frac (2992174217093) (1099511627776) := rfl
  have hBridge10 : q11EdgeS002G002082F01LogPositive.hi = N3.frac (2992174217095) (1099511627776) := rfl
  have hBridge11 : q11EdgeS002G002082F01LogValue.lo = N3.frac (2992174217093) (1099511627776) := rfl
  have hBridge12 : q11EdgeS002G002082F01LogValue.hi = N3.frac (2992174217095) (1099511627776) := rfl
  have hInt13 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (2992174217093 : Int) * 1099511627776 = (2992174217093 : Int) * 1099511627776 := rfl
  have hBridge16 : q11EdgeS002G002082F01LogPositive.lo = q11EdgeS002G002082F01LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (2992174217095 : Int) * 1099511627776 = (2992174217095 : Int) * 1099511627776 := rfl
  have hBridge20 : q11EdgeS002G002082F01LogPositive.hi = q11EdgeS002G002082F01LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS002G002082F01AtanMagnitude : Rat := ((41177041890208033351 : Rat) / 1527340690000000000)
def q11EdgeS002G002082F01AtanReduced : Rat := ((1527340690000000000 : Rat) / 41177041890208033351)
def q11EdgeS002G002082F01AtanRatio : Rat := ((1527340690000000000 : Rat) / 41177041890208033351)
def q11EdgeS002G002082F01AtanDown : Rat := ((40783134755 : Rat) / 1099511627776)
def q11EdgeS002G002082F01AtanUp : Rat := ((10195783689 : Rat) / 274877906944)
def q11EdgeS002G002082F01AtanIndex : Nat := 0
theorem q11EdgeS002G002082F01AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS002G002082F01AtanArgument = q11EdgeS002G002082F01AtanMagnitude := by
  have hBridge1 : q11EdgeS002G002082F01AtanArgument = N3.frac (41177041890208033351) (1527340690000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (1527340690000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1527340689999999999 rfl
  have hInt5 : (0 : Int) * 1527340690000000000 ≤ (41177041890208033351 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 41177041890208033351 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS002G002082F01AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS002G002082F01AtanMagnitude = N3.frac (41177041890208033351) (1527340690000000000) := rfl
  have hInt8 : (1527340690000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (1527340690000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (41177041890208033351 : Int) * 1527340690000000000 = (41177041890208033351 : Int) * 1527340690000000000 := rfl
  have hBridge11 : q11EdgeS002G002082F01AtanArgument = q11EdgeS002G002082F01AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS002G002082F01AtanReduced_exact : q11AtanPArg082 q11EdgeS002G002082F01AtanMagnitude = q11EdgeS002G002082F01AtanReduced := by
  have hBridge1 : q11EdgeS002G002082F01AtanMagnitude = N3.frac (41177041890208033351) (1527340690000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (1527340690000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1527340689999999999 rfl
  have hInt5 : (1 : Int) * 1527340690000000000 < (41177041890208033351 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 39649701200208033350 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS002G002082F01AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1527340690000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (41177041890208033351 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (41177041890208033351 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 1527340690000000000 * (41177041890208033351 : Int) = (1527340690000000000 : Int) * 1 * (41177041890208033351 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS002G002082F01AtanMagnitude) = N3.frac (1527340690000000000) (41177041890208033351) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS002G002082F01AtanReduced = N3.frac (1527340690000000000) (41177041890208033351) := rfl
  have hInt14 : (41177041890208033351 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (41177041890208033351 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1527340690000000000 : Int) * 41177041890208033351 = (1527340690000000000 : Int) * 41177041890208033351 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS002G002082F01AtanMagnitude) = q11EdgeS002G002082F01AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS002G002082F01AtanIndex_exact : atIdx q11EdgeS002G002082F01AtanReduced = q11EdgeS002G002082F01AtanIndex := by
  have hBridge1 : q11EdgeS002G002082F01AtanReduced = N3.frac (1527340690000000000) (41177041890208033351) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (41177041890208033351 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 41177041890208033350 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (1527340690000000000 : Int) * 8 < (1 : Int) * 41177041890208033351 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 28958316370208033350 rfl
  have hBridge13 : q11EdgeS002G002082F01AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS002G002082F01AtanIndex]
theorem q11EdgeS002G002082F01AtanRatio_exact : (q11EdgeS002G002082F01AtanReduced - (q11EdgeS002G002082F01AtanIndex : Rat) / 4) / (1 + q11EdgeS002G002082F01AtanReduced * ((q11EdgeS002G002082F01AtanIndex : Rat) / 4)) = q11EdgeS002G002082F01AtanRatio := by
  have hBridge1 : q11EdgeS002G002082F01AtanReduced = N3.frac (1527340690000000000) (41177041890208033351) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS002G002082F01AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS002G002082F01AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS002G002082F01AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS002G002082F01AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (41177041890208033351 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (41177041890208033351 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((1527340690000000000 : Int) * 1 - (0 : Int) * 41177041890208033351) * (41177041890208033351 : Int) = (1527340690000000000 : Int) * 41177041890208033351 * 1 := rfl
  have hBridge16 : (q11EdgeS002G002082F01AtanReduced - ((q11EdgeS002G002082F01AtanIndex : Rat) / (4 : Rat))) = N3.frac (1527340690000000000) (41177041890208033351) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (41177041890208033351 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1527340690000000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 41177041890208033351 * 1 := rfl
  have hBridge22 : (q11EdgeS002G002082F01AtanReduced * ((q11EdgeS002G002082F01AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS002G002082F01AtanReduced * ((q11EdgeS002G002082F01AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (41177041890208033351 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (41177041890208033351 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1527340690000000000 : Int) * 1 * (41177041890208033351 : Int) = (1527340690000000000 : Int) * 41177041890208033351 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS002G002082F01AtanReduced - ((q11EdgeS002G002082F01AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS002G002082F01AtanReduced * ((q11EdgeS002G002082F01AtanIndex : Rat) / (4 : Rat))))) = N3.frac (1527340690000000000) (41177041890208033351) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS002G002082F01AtanRatio = N3.frac (1527340690000000000) (41177041890208033351) := rfl
  have hInt35 : (41177041890208033351 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (41177041890208033351 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (1527340690000000000 : Int) * 41177041890208033351 = (1527340690000000000 : Int) * 41177041890208033351 := rfl
  have hBridge38 : ((q11EdgeS002G002082F01AtanReduced - ((q11EdgeS002G002082F01AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS002G002082F01AtanReduced * ((q11EdgeS002G002082F01AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS002G002082F01AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS002G002082F01AtanDown_exact : rdn q11EdgeS002G002082F01AtanRatio = q11EdgeS002G002082F01AtanDown := by
  have hBridge1 : q11EdgeS002G002082F01AtanRatio = N3.frac (1527340690000000000) (41177041890208033351) := rfl
  have hInt2 : 0 < (41177041890208033351 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (40783134755 : Int) * 41177041890208033351 ≤ (1527340690000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 9784866302632785995 rfl
  have hInt4 : (1527340690000000000 : Int) * 1099511627776 < ((40783134755 : Int)+1) * 41177041890208033351 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 31392175587575247355 rfl
  have hBridge5 : (rdn q11EdgeS002G002082F01AtanRatio) = N3.frac (40783134755) 1099511627776 := root129_rdn_cert (40783134755 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS002G002082F01AtanDown = N3.frac (40783134755) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (40783134755 : Int) * 1099511627776 = (40783134755 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS002G002082F01AtanRatio) = q11EdgeS002G002082F01AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS002G002082F01AtanUp_exact : rup q11EdgeS002G002082F01AtanRatio = q11EdgeS002G002082F01AtanUp := by
  have hBridge1 : q11EdgeS002G002082F01AtanRatio = N3.frac (1527340690000000000) (41177041890208033351) := rfl
  have hInt2 : 0 < (41177041890208033351 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((40783134756 : Int)-1) * 41177041890208033351 < (1527340690000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 9784866302632785994 rfl
  have hInt4 : (1527340690000000000 : Int) * 1099511627776 ≤ (40783134756 : Int) * 41177041890208033351 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 31392175587575247356 rfl
  have hBridge5 : (rup q11EdgeS002G002082F01AtanRatio) = N3.frac (40783134756) 1099511627776 := root129_rup_cert (40783134756 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS002G002082F01AtanUp = N3.frac (10195783689) (274877906944) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (40783134756 : Int) * 274877906944 = (10195783689 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS002G002082F01AtanRatio) = q11EdgeS002G002082F01AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS002G002082F01AtanH0 : Rat := ((162607196925647580964763860950376244027798338232810829258510108848278290382501114077901743349821428602488118916123988603163 : Rat) / (63 * 2 ^ 400))
def q11EdgeS002G002082F01AtanH1 : Rat := ((44818736064894007941820032905592944045427875773743036183411396772851089781337549451181416654590781 : Rat) / (63 * 2 ^ 320))
def q11EdgeS002G002082F01AtanH2 : Rat := ((111202093161352252130236980067412858774346877084654666837850640387386082263 : Rat) / (315 * 2 ^ 240))
def q11EdgeS002G002082F01AtanH3 : Rat := ((13139455239935070661918870675012635669740659144109 : Rat) / (63 * 2 ^ 160))
def q11EdgeS002G002082F01AtanH4 : Rat := ((1207564967185174592870701 : Rat) / (9 * 2 ^ 80))
def q11EdgeS002G002082F01AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS002G002082F01AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS002G002082F01AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS002G002082F01AtanP1 : Rat := ((1663264080444488910025 : Rat) / (1 * 2 ^ 80))
def q11EdgeS002G002082F01AtanP2 : Rat := ((2766447401296851276203439195135212545500625 : Rat) / (1 * 2 ^ 160))
def q11EdgeS002G002082F01AtanP3 : Rat := ((4601332593016053334855270380956706678098569086896278524206265625 : Rat) / (1 * 2 ^ 240))
def q11EdgeS002G002082F01AtanP4 : Rat := ((7653231224142101684161195697470291725535585729694650267934378476454508585931875390625 : Rat) / (1 * 2 ^ 320))
def q11EdgeS002G002082F01AtanP5 : Rat := ((12729344594451762951961040976758409776173848124863790119159546890679635982257166312120394591283027353515625 : Rat) / (1 * 2 ^ 400))
def q11EdgeS002G002082F01AtanP6 : Rat := ((21172261631551837114792054793007217358654508340625114965787590303998717183274931278753179052426883649212298975896420508056640625 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS002G002082F01AtanH6_exact : hsum (-q11EdgeS002G002082F01AtanDown ^ 2) 6 0 = q11EdgeS002G002082F01AtanH6 := by
  have hBridge1 : q11EdgeS002G002082F01AtanDown = N3.frac (40783134755) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (40783134755 : Int) * (40783134755 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1663264080444488910025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G002082F01AtanDown * q11EdgeS002G002082F01AtanDown) = N3.frac (1663264080444488910025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G002082F01AtanDown ^ 2) = (q11EdgeS002G002082F01AtanDown * q11EdgeS002G002082F01AtanDown) := pow_two q11EdgeS002G002082F01AtanDown
  have hBridge8 : (q11EdgeS002G002082F01AtanDown ^ 2) = N3.frac (1663264080444488910025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G002082F01AtanDown ^ 2)) = N3.frac (-1663264080444488910025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1663264080444488910025) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G002082F01AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS002G002082F01AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS002G002082F01AtanH5_exact : hsum (-q11EdgeS002G002082F01AtanDown ^ 2) 5 1 = q11EdgeS002G002082F01AtanH5 := by
  have hBridge1 : q11EdgeS002G002082F01AtanDown = N3.frac (40783134755) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (40783134755 : Int) * (40783134755 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1663264080444488910025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G002082F01AtanDown * q11EdgeS002G002082F01AtanDown) = N3.frac (1663264080444488910025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G002082F01AtanDown ^ 2) = (q11EdgeS002G002082F01AtanDown * q11EdgeS002G002082F01AtanDown) := pow_two q11EdgeS002G002082F01AtanDown
  have hBridge8 : (q11EdgeS002G002082F01AtanDown ^ 2) = N3.frac (1663264080444488910025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G002082F01AtanDown ^ 2)) = N3.frac (-1663264080444488910025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1663264080444488910025) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G002082F01AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G002082F01AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-1663264080444488910025 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS002G002082F01AtanDown ^ 2)) * q11EdgeS002G002082F01AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS002G002082F01AtanDown ^ 2)) * q11EdgeS002G002082F01AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS002G002082F01AtanDown ^ 2)) * q11EdgeS002G002082F01AtanH6)) = q11EdgeS002G002082F01AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G002082F01AtanDown ^ 2) 5 0 q11EdgeS002G002082F01AtanH6 q11EdgeS002G002082F01AtanH5 q11EdgeS002G002082F01AtanH6_exact hBridge33
private theorem root158SharedFracBridge_4fdb06ced54f3c36 : q11EdgeS002G002082F01AtanH4 = N3.frac (1207564967185174592870701) (((9 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS002G002082F01AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G002082F01AtanH4_exact : hsum (-q11EdgeS002G002082F01AtanDown ^ 2) 4 2 = q11EdgeS002G002082F01AtanH4 := by
  have hBridge1 : q11EdgeS002G002082F01AtanDown = N3.frac (40783134755) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (40783134755 : Int) * (40783134755 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1663264080444488910025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G002082F01AtanDown * q11EdgeS002G002082F01AtanDown) = N3.frac (1663264080444488910025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G002082F01AtanDown ^ 2) = (q11EdgeS002G002082F01AtanDown * q11EdgeS002G002082F01AtanDown) := pow_two q11EdgeS002G002082F01AtanDown
  have hBridge8 : (q11EdgeS002G002082F01AtanDown ^ 2) = N3.frac (1663264080444488910025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G002082F01AtanDown ^ 2)) = N3.frac (-1663264080444488910025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1663264080444488910025) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G002082F01AtanH4 = N3.frac (1207564967185174592870701) (((9 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_4fdb06ced54f3c36
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G002082F01AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt23 : (-1663264080444488910025 : Int) * (1 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (-151205825494953537275 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS002G002082F01AtanDown ^ 2)) * q11EdgeS002G002082F01AtanH5) = N3.frac (-151205825494953537275) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt27 : (((9 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt28 : ((1 : Int) * ((1 * 2 ^ 80 : Nat) : Int) + (-151205825494953537275 : Int) * 9) * (((9 * 2 ^ 80 : Nat) : Int) : Int) = (1207564967185174592870701 : Int) * 9 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS002G002082F01AtanDown ^ 2)) * q11EdgeS002G002082F01AtanH5)) = N3.frac (1207564967185174592870701) (((9 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((9 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt31 : (((9 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt32 : (1207564967185174592870701 : Int) * ((9 * 2 ^ 80 : Nat) : Int) = (1207564967185174592870701 : Int) * ((9 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS002G002082F01AtanDown ^ 2)) * q11EdgeS002G002082F01AtanH5)) = q11EdgeS002G002082F01AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G002082F01AtanDown ^ 2) 4 1 q11EdgeS002G002082F01AtanH5 q11EdgeS002G002082F01AtanH4 q11EdgeS002G002082F01AtanH5_exact hBridge33
private theorem root158SharedFracBridge_15f7f72fd672a4a5 : q11EdgeS002G002082F01AtanH3 = N3.frac (13139455239935070661918870675012635669740659144109) (((63 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS002G002082F01AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G002082F01AtanH3_exact : hsum (-q11EdgeS002G002082F01AtanDown ^ 2) 3 3 = q11EdgeS002G002082F01AtanH3 := by
  have hBridge1 : q11EdgeS002G002082F01AtanDown = N3.frac (40783134755) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (40783134755 : Int) * (40783134755 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1663264080444488910025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G002082F01AtanDown * q11EdgeS002G002082F01AtanDown) = N3.frac (1663264080444488910025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G002082F01AtanDown ^ 2) = (q11EdgeS002G002082F01AtanDown * q11EdgeS002G002082F01AtanDown) := pow_two q11EdgeS002G002082F01AtanDown
  have hBridge8 : (q11EdgeS002G002082F01AtanDown ^ 2) = N3.frac (1663264080444488910025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G002082F01AtanDown ^ 2)) = N3.frac (-1663264080444488910025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1663264080444488910025) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G002082F01AtanH3 = N3.frac (13139455239935070661918870675012635669740659144109) (((63 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_15f7f72fd672a4a5
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G002082F01AtanH4 = N3.frac (1207564967185174592870701) (((9 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_4fdb06ced54f3c36
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((9 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt22 : (((9 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt23 : (-1663264080444488910025 : Int) * (1207564967185174592870701 : Int) * (((9 * 2 ^ 160 : Nat) : Int) : Int) = (-2008499434722228844898974204844501023247677525 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((9 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G002082F01AtanDown ^ 2)) * q11EdgeS002G002082F01AtanH4) = N3.frac (-2008499434722228844898974204844501023247677525) (((9 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((9 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt27 : (((63 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt28 : ((1 : Int) * ((9 * 2 ^ 160 : Nat) : Int) + (-2008499434722228844898974204844501023247677525 : Int) * 7) * (((63 * 2 ^ 160 : Nat) : Int) : Int) = (13139455239935070661918870675012635669740659144109 : Int) * 7 * ((9 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS002G002082F01AtanDown ^ 2)) * q11EdgeS002G002082F01AtanH4)) = N3.frac (13139455239935070661918870675012635669740659144109) (((63 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((63 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt31 : (((63 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt32 : (13139455239935070661918870675012635669740659144109 : Int) * ((63 * 2 ^ 160 : Nat) : Int) = (13139455239935070661918870675012635669740659144109 : Int) * ((63 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS002G002082F01AtanDown ^ 2)) * q11EdgeS002G002082F01AtanH4)) = q11EdgeS002G002082F01AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G002082F01AtanDown ^ 2) 3 2 q11EdgeS002G002082F01AtanH4 q11EdgeS002G002082F01AtanH3 q11EdgeS002G002082F01AtanH4_exact hBridge33
private theorem root158SharedFracBridge_c2977c7b3d571a8a : q11EdgeS002G002082F01AtanH2 = N3.frac (111202093161352252130236980067412858774346877084654666837850640387386082263) (((315 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS002G002082F01AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G002082F01AtanH2_exact : hsum (-q11EdgeS002G002082F01AtanDown ^ 2) 2 4 = q11EdgeS002G002082F01AtanH2 := by
  have hBridge1 : q11EdgeS002G002082F01AtanDown = N3.frac (40783134755) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (40783134755 : Int) * (40783134755 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1663264080444488910025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G002082F01AtanDown * q11EdgeS002G002082F01AtanDown) = N3.frac (1663264080444488910025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G002082F01AtanDown ^ 2) = (q11EdgeS002G002082F01AtanDown * q11EdgeS002G002082F01AtanDown) := pow_two q11EdgeS002G002082F01AtanDown
  have hBridge8 : (q11EdgeS002G002082F01AtanDown ^ 2) = N3.frac (1663264080444488910025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G002082F01AtanDown ^ 2)) = N3.frac (-1663264080444488910025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1663264080444488910025) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G002082F01AtanH2 = N3.frac (111202093161352252130236980067412858774346877084654666837850640387386082263) (((315 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_c2977c7b3d571a8a
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G002082F01AtanH3 = N3.frac (13139455239935070661918870675012635669740659144109) (((63 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_15f7f72fd672a4a5
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((63 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt22 : (((63 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt23 : (-1663264080444488910025 : Int) * (13139455239935070661918870675012635669740659144109 : Int) * (((63 * 2 ^ 240 : Nat) : Int) : Int) = (-21854383937192126702152495878201544556921683701865504762110058809792725 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((63 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G002082F01AtanDown ^ 2)) * q11EdgeS002G002082F01AtanH3) = N3.frac (-21854383937192126702152495878201544556921683701865504762110058809792725) (((63 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((63 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt27 : (((315 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt28 : ((1 : Int) * ((63 * 2 ^ 240 : Nat) : Int) + (-21854383937192126702152495878201544556921683701865504762110058809792725 : Int) * 5) * (((315 * 2 ^ 240 : Nat) : Int) : Int) = (111202093161352252130236980067412858774346877084654666837850640387386082263 : Int) * 5 * ((63 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS002G002082F01AtanDown ^ 2)) * q11EdgeS002G002082F01AtanH3)) = N3.frac (111202093161352252130236980067412858774346877084654666837850640387386082263) (((315 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((315 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt31 : (((315 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt32 : (111202093161352252130236980067412858774346877084654666837850640387386082263 : Int) * ((315 * 2 ^ 240 : Nat) : Int) = (111202093161352252130236980067412858774346877084654666837850640387386082263 : Int) * ((315 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS002G002082F01AtanDown ^ 2)) * q11EdgeS002G002082F01AtanH3)) = q11EdgeS002G002082F01AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G002082F01AtanDown ^ 2) 2 3 q11EdgeS002G002082F01AtanH3 q11EdgeS002G002082F01AtanH2 q11EdgeS002G002082F01AtanH3_exact hBridge33
private theorem root158SharedFracBridge_f9bbd8af93509092 : q11EdgeS002G002082F01AtanH1 = N3.frac (44818736064894007941820032905592944045427875773743036183411396772851089781337549451181416654590781) (((63 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS002G002082F01AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G002082F01AtanH1_exact : hsum (-q11EdgeS002G002082F01AtanDown ^ 2) 1 5 = q11EdgeS002G002082F01AtanH1 := by
  have hBridge1 : q11EdgeS002G002082F01AtanDown = N3.frac (40783134755) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (40783134755 : Int) * (40783134755 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1663264080444488910025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G002082F01AtanDown * q11EdgeS002G002082F01AtanDown) = N3.frac (1663264080444488910025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G002082F01AtanDown ^ 2) = (q11EdgeS002G002082F01AtanDown * q11EdgeS002G002082F01AtanDown) := pow_two q11EdgeS002G002082F01AtanDown
  have hBridge8 : (q11EdgeS002G002082F01AtanDown ^ 2) = N3.frac (1663264080444488910025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G002082F01AtanDown ^ 2)) = N3.frac (-1663264080444488910025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1663264080444488910025) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G002082F01AtanH1 = N3.frac (44818736064894007941820032905592944045427875773743036183411396772851089781337549451181416654590781) (((63 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_f9bbd8af93509092
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G002082F01AtanH2 = N3.frac (111202093161352252130236980067412858774346877084654666837850640387386082263) (((315 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_c2977c7b3d571a8a
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((315 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt22 : (((63 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt23 : (-1663264080444488910025 : Int) * (111202093161352252130236980067412858774346877084654666837850640387386082263 : Int) * (((63 * 2 ^ 320 : Nat) : Int) : Int) = (-36991689445103788475422923967650361228919195746671985476476991415524460055902099300787171077315 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((315 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G002082F01AtanDown ^ 2)) * q11EdgeS002G002082F01AtanH2) = N3.frac (-36991689445103788475422923967650361228919195746671985476476991415524460055902099300787171077315) (((63 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((63 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt27 : (((63 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt28 : ((1 : Int) * ((63 * 2 ^ 320 : Nat) : Int) + (-36991689445103788475422923967650361228919195746671985476476991415524460055902099300787171077315 : Int) * 3) * (((63 * 2 ^ 320 : Nat) : Int) : Int) = (44818736064894007941820032905592944045427875773743036183411396772851089781337549451181416654590781 : Int) * 3 * ((63 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS002G002082F01AtanDown ^ 2)) * q11EdgeS002G002082F01AtanH2)) = N3.frac (44818736064894007941820032905592944045427875773743036183411396772851089781337549451181416654590781) (((63 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((63 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt31 : (((63 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt32 : (44818736064894007941820032905592944045427875773743036183411396772851089781337549451181416654590781 : Int) * ((63 * 2 ^ 320 : Nat) : Int) = (44818736064894007941820032905592944045427875773743036183411396772851089781337549451181416654590781 : Int) * ((63 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS002G002082F01AtanDown ^ 2)) * q11EdgeS002G002082F01AtanH2)) = q11EdgeS002G002082F01AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G002082F01AtanDown ^ 2) 1 4 q11EdgeS002G002082F01AtanH2 q11EdgeS002G002082F01AtanH1 q11EdgeS002G002082F01AtanH2_exact hBridge33
private theorem root158SharedFracBridge_78b6fed8cb416ac0 : q11EdgeS002G002082F01AtanH0 = N3.frac (162607196925647580964763860950376244027798338232810829258510108848278290382501114077901743349821428602488118916123988603163) (((63 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS002G002082F01AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G002082F01AtanH0_exact : hsum (-q11EdgeS002G002082F01AtanDown ^ 2) 0 6 = q11EdgeS002G002082F01AtanH0 := by
  have hBridge1 : q11EdgeS002G002082F01AtanDown = N3.frac (40783134755) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (40783134755 : Int) * (40783134755 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1663264080444488910025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G002082F01AtanDown * q11EdgeS002G002082F01AtanDown) = N3.frac (1663264080444488910025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G002082F01AtanDown ^ 2) = (q11EdgeS002G002082F01AtanDown * q11EdgeS002G002082F01AtanDown) := pow_two q11EdgeS002G002082F01AtanDown
  have hBridge8 : (q11EdgeS002G002082F01AtanDown ^ 2) = N3.frac (1663264080444488910025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G002082F01AtanDown ^ 2)) = N3.frac (-1663264080444488910025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1663264080444488910025) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G002082F01AtanH0 = N3.frac (162607196925647580964763860950376244027798338232810829258510108848278290382501114077901743349821428602488118916123988603163) (((63 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_78b6fed8cb416ac0
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G002082F01AtanH1 = N3.frac (44818736064894007941820032905592944045427875773743036183411396772851089781337549451181416654590781) (((63 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_f9bbd8af93509092
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((63 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt22 : (((63 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt23 : (-1663264080444488910025 : Int) * (44818736064894007941820032905592944045427875773743036183411396772851089781337549451181416654590781 : Int) * (((63 * 2 ^ 400 : Nat) : Int) : Int) = (-74545393827660183559046885813504054973126715430252049821430613782509804559881183765913906827254777973780918159103479525 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((63 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G002082F01AtanDown ^ 2)) * q11EdgeS002G002082F01AtanH1) = N3.frac (-74545393827660183559046885813504054973126715430252049821430613782509804559881183765913906827254777973780918159103479525) (((63 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((63 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt27 : (((63 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt28 : ((1 : Int) * ((63 * 2 ^ 400 : Nat) : Int) + (-74545393827660183559046885813504054973126715430252049821430613782509804559881183765913906827254777973780918159103479525 : Int) * 1) * (((63 * 2 ^ 400 : Nat) : Int) : Int) = (162607196925647580964763860950376244027798338232810829258510108848278290382501114077901743349821428602488118916123988603163 : Int) * 1 * ((63 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS002G002082F01AtanDown ^ 2)) * q11EdgeS002G002082F01AtanH1)) = N3.frac (162607196925647580964763860950376244027798338232810829258510108848278290382501114077901743349821428602488118916123988603163) (((63 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((63 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt31 : (((63 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt32 : (162607196925647580964763860950376244027798338232810829258510108848278290382501114077901743349821428602488118916123988603163 : Int) * ((63 * 2 ^ 400 : Nat) : Int) = (162607196925647580964763860950376244027798338232810829258510108848278290382501114077901743349821428602488118916123988603163 : Int) * ((63 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS002G002082F01AtanDown ^ 2)) * q11EdgeS002G002082F01AtanH1)) = q11EdgeS002G002082F01AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G002082F01AtanDown ^ 2) 0 5 q11EdgeS002G002082F01AtanH1 q11EdgeS002G002082F01AtanH0 q11EdgeS002G002082F01AtanH1_exact hBridge33
theorem q11EdgeS002G002082F01AtanP0_exact : (q11EdgeS002G002082F01AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS002G002082F01AtanP0 := by
  have hBridge1 : q11EdgeS002G002082F01AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS002G002082F01AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_f6e9bf717f99feee : q11EdgeS002G002082F01AtanP1 = N3.frac (1663264080444488910025) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS002G002082F01AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G002082F01AtanP1_exact : (q11EdgeS002G002082F01AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS002G002082F01AtanP1 := by
  have hBridge1 : q11EdgeS002G002082F01AtanP1 = N3.frac (1663264080444488910025) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_f6e9bf717f99feee
  have hBridge2 : q11EdgeS002G002082F01AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS002G002082F01AtanDown = N3.frac (40783134755) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (40783134755 : Int) * (40783134755 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1663264080444488910025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G002082F01AtanDown * q11EdgeS002G002082F01AtanDown) = N3.frac (1663264080444488910025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G002082F01AtanDown ^ 2) = (q11EdgeS002G002082F01AtanDown * q11EdgeS002G002082F01AtanDown) := pow_two q11EdgeS002G002082F01AtanDown
  have hBridge10 : (q11EdgeS002G002082F01AtanDown ^ 2) = N3.frac (1663264080444488910025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (1663264080444488910025 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1663264080444488910025 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G002082F01AtanP0 * (q11EdgeS002G002082F01AtanDown ^ 2)) = N3.frac (1663264080444488910025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1663264080444488910025 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (1663264080444488910025 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G002082F01AtanP0 * (q11EdgeS002G002082F01AtanDown ^ 2)) = q11EdgeS002G002082F01AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G002082F01AtanDown ^ 2) 0 q11EdgeS002G002082F01AtanP0 q11EdgeS002G002082F01AtanP1 q11EdgeS002G002082F01AtanP0_exact hBridge19
private theorem root158SharedFracBridge_d92b744d0528cc1d : q11EdgeS002G002082F01AtanP2 = N3.frac (2766447401296851276203439195135212545500625) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS002G002082F01AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G002082F01AtanP2_exact : (q11EdgeS002G002082F01AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS002G002082F01AtanP2 := by
  have hBridge1 : q11EdgeS002G002082F01AtanP2 = N3.frac (2766447401296851276203439195135212545500625) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_d92b744d0528cc1d
  have hBridge2 : q11EdgeS002G002082F01AtanP1 = N3.frac (1663264080444488910025) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_f6e9bf717f99feee
  have hBridge3 : q11EdgeS002G002082F01AtanDown = N3.frac (40783134755) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (40783134755 : Int) * (40783134755 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1663264080444488910025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G002082F01AtanDown * q11EdgeS002G002082F01AtanDown) = N3.frac (1663264080444488910025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G002082F01AtanDown ^ 2) = (q11EdgeS002G002082F01AtanDown * q11EdgeS002G002082F01AtanDown) := pow_two q11EdgeS002G002082F01AtanDown
  have hBridge10 : (q11EdgeS002G002082F01AtanDown ^ 2) = N3.frac (1663264080444488910025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1663264080444488910025 : Int) * (1663264080444488910025 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (2766447401296851276203439195135212545500625 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G002082F01AtanP1 * (q11EdgeS002G002082F01AtanDown ^ 2)) = N3.frac (2766447401296851276203439195135212545500625) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (2766447401296851276203439195135212545500625 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (2766447401296851276203439195135212545500625 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G002082F01AtanP1 * (q11EdgeS002G002082F01AtanDown ^ 2)) = q11EdgeS002G002082F01AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G002082F01AtanDown ^ 2) 1 q11EdgeS002G002082F01AtanP1 q11EdgeS002G002082F01AtanP2 q11EdgeS002G002082F01AtanP1_exact hBridge19
private theorem root158SharedFracBridge_1bf0dc03f388a35c : q11EdgeS002G002082F01AtanP3 = N3.frac (4601332593016053334855270380956706678098569086896278524206265625) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS002G002082F01AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G002082F01AtanP3_exact : (q11EdgeS002G002082F01AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS002G002082F01AtanP3 := by
  have hBridge1 : q11EdgeS002G002082F01AtanP3 = N3.frac (4601332593016053334855270380956706678098569086896278524206265625) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_1bf0dc03f388a35c
  have hBridge2 : q11EdgeS002G002082F01AtanP2 = N3.frac (2766447401296851276203439195135212545500625) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_d92b744d0528cc1d
  have hBridge3 : q11EdgeS002G002082F01AtanDown = N3.frac (40783134755) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (40783134755 : Int) * (40783134755 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1663264080444488910025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G002082F01AtanDown * q11EdgeS002G002082F01AtanDown) = N3.frac (1663264080444488910025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G002082F01AtanDown ^ 2) = (q11EdgeS002G002082F01AtanDown * q11EdgeS002G002082F01AtanDown) := pow_two q11EdgeS002G002082F01AtanDown
  have hBridge10 : (q11EdgeS002G002082F01AtanDown ^ 2) = N3.frac (1663264080444488910025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (2766447401296851276203439195135212545500625 : Int) * (1663264080444488910025 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (4601332593016053334855270380956706678098569086896278524206265625 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G002082F01AtanP2 * (q11EdgeS002G002082F01AtanDown ^ 2)) = N3.frac (4601332593016053334855270380956706678098569086896278524206265625) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (4601332593016053334855270380956706678098569086896278524206265625 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (4601332593016053334855270380956706678098569086896278524206265625 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G002082F01AtanP2 * (q11EdgeS002G002082F01AtanDown ^ 2)) = q11EdgeS002G002082F01AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G002082F01AtanDown ^ 2) 2 q11EdgeS002G002082F01AtanP2 q11EdgeS002G002082F01AtanP3 q11EdgeS002G002082F01AtanP2_exact hBridge19
private theorem root158SharedFracBridge_fdaa2714c4e8bb10 : q11EdgeS002G002082F01AtanP4 = N3.frac (7653231224142101684161195697470291725535585729694650267934378476454508585931875390625) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS002G002082F01AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G002082F01AtanP4_exact : (q11EdgeS002G002082F01AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS002G002082F01AtanP4 := by
  have hBridge1 : q11EdgeS002G002082F01AtanP4 = N3.frac (7653231224142101684161195697470291725535585729694650267934378476454508585931875390625) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_fdaa2714c4e8bb10
  have hBridge2 : q11EdgeS002G002082F01AtanP3 = N3.frac (4601332593016053334855270380956706678098569086896278524206265625) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_1bf0dc03f388a35c
  have hBridge3 : q11EdgeS002G002082F01AtanDown = N3.frac (40783134755) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (40783134755 : Int) * (40783134755 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1663264080444488910025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G002082F01AtanDown * q11EdgeS002G002082F01AtanDown) = N3.frac (1663264080444488910025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G002082F01AtanDown ^ 2) = (q11EdgeS002G002082F01AtanDown * q11EdgeS002G002082F01AtanDown) := pow_two q11EdgeS002G002082F01AtanDown
  have hBridge10 : (q11EdgeS002G002082F01AtanDown ^ 2) = N3.frac (1663264080444488910025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (4601332593016053334855270380956706678098569086896278524206265625 : Int) * (1663264080444488910025 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (7653231224142101684161195697470291725535585729694650267934378476454508585931875390625 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G002082F01AtanP3 * (q11EdgeS002G002082F01AtanDown ^ 2)) = N3.frac (7653231224142101684161195697470291725535585729694650267934378476454508585931875390625) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (7653231224142101684161195697470291725535585729694650267934378476454508585931875390625 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (7653231224142101684161195697470291725535585729694650267934378476454508585931875390625 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G002082F01AtanP3 * (q11EdgeS002G002082F01AtanDown ^ 2)) = q11EdgeS002G002082F01AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G002082F01AtanDown ^ 2) 3 q11EdgeS002G002082F01AtanP3 q11EdgeS002G002082F01AtanP4 q11EdgeS002G002082F01AtanP3_exact hBridge19
private theorem root158SharedFracBridge_7de529263a13b50d : q11EdgeS002G002082F01AtanP5 = N3.frac (12729344594451762951961040976758409776173848124863790119159546890679635982257166312120394591283027353515625) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS002G002082F01AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G002082F01AtanP5_exact : (q11EdgeS002G002082F01AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS002G002082F01AtanP5 := by
  have hBridge1 : q11EdgeS002G002082F01AtanP5 = N3.frac (12729344594451762951961040976758409776173848124863790119159546890679635982257166312120394591283027353515625) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_7de529263a13b50d
  have hBridge2 : q11EdgeS002G002082F01AtanP4 = N3.frac (7653231224142101684161195697470291725535585729694650267934378476454508585931875390625) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_fdaa2714c4e8bb10
  have hBridge3 : q11EdgeS002G002082F01AtanDown = N3.frac (40783134755) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (40783134755 : Int) * (40783134755 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1663264080444488910025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G002082F01AtanDown * q11EdgeS002G002082F01AtanDown) = N3.frac (1663264080444488910025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G002082F01AtanDown ^ 2) = (q11EdgeS002G002082F01AtanDown * q11EdgeS002G002082F01AtanDown) := pow_two q11EdgeS002G002082F01AtanDown
  have hBridge10 : (q11EdgeS002G002082F01AtanDown ^ 2) = N3.frac (1663264080444488910025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (7653231224142101684161195697470291725535585729694650267934378476454508585931875390625 : Int) * (1663264080444488910025 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (12729344594451762951961040976758409776173848124863790119159546890679635982257166312120394591283027353515625 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G002082F01AtanP4 * (q11EdgeS002G002082F01AtanDown ^ 2)) = N3.frac (12729344594451762951961040976758409776173848124863790119159546890679635982257166312120394591283027353515625) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (12729344594451762951961040976758409776173848124863790119159546890679635982257166312120394591283027353515625 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (12729344594451762951961040976758409776173848124863790119159546890679635982257166312120394591283027353515625 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G002082F01AtanP4 * (q11EdgeS002G002082F01AtanDown ^ 2)) = q11EdgeS002G002082F01AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G002082F01AtanDown ^ 2) 4 q11EdgeS002G002082F01AtanP4 q11EdgeS002G002082F01AtanP5 q11EdgeS002G002082F01AtanP4_exact hBridge19
private theorem root158SharedFracBridge_bec5ed444b746c67 : q11EdgeS002G002082F01AtanP6 = N3.frac (21172261631551837114792054793007217358654508340625114965787590303998717183274931278753179052426883649212298975896420508056640625) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS002G002082F01AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G002082F01AtanP6_exact : (q11EdgeS002G002082F01AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS002G002082F01AtanP6 := by
  have hBridge1 : q11EdgeS002G002082F01AtanP6 = N3.frac (21172261631551837114792054793007217358654508340625114965787590303998717183274931278753179052426883649212298975896420508056640625) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_bec5ed444b746c67
  have hBridge2 : q11EdgeS002G002082F01AtanP5 = N3.frac (12729344594451762951961040976758409776173848124863790119159546890679635982257166312120394591283027353515625) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_7de529263a13b50d
  have hBridge3 : q11EdgeS002G002082F01AtanDown = N3.frac (40783134755) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (40783134755 : Int) * (40783134755 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1663264080444488910025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G002082F01AtanDown * q11EdgeS002G002082F01AtanDown) = N3.frac (1663264080444488910025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G002082F01AtanDown ^ 2) = (q11EdgeS002G002082F01AtanDown * q11EdgeS002G002082F01AtanDown) := pow_two q11EdgeS002G002082F01AtanDown
  have hBridge10 : (q11EdgeS002G002082F01AtanDown ^ 2) = N3.frac (1663264080444488910025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (12729344594451762951961040976758409776173848124863790119159546890679635982257166312120394591283027353515625 : Int) * (1663264080444488910025 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (21172261631551837114792054793007217358654508340625114965787590303998717183274931278753179052426883649212298975896420508056640625 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G002082F01AtanP5 * (q11EdgeS002G002082F01AtanDown ^ 2)) = N3.frac (21172261631551837114792054793007217358654508340625114965787590303998717183274931278753179052426883649212298975896420508056640625) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (21172261631551837114792054793007217358654508340625114965787590303998717183274931278753179052426883649212298975896420508056640625 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (21172261631551837114792054793007217358654508340625114965787590303998717183274931278753179052426883649212298975896420508056640625 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G002082F01AtanP5 * (q11EdgeS002G002082F01AtanDown ^ 2)) = q11EdgeS002G002082F01AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G002082F01AtanDown ^ 2) 5 q11EdgeS002G002082F01AtanP5 q11EdgeS002G002082F01AtanP6 q11EdgeS002G002082F01AtanP5_exact hBridge19
def q11EdgeS002G002082F01AtanSeries : QI := ⟨((104222952772654460917833159394522512898931430223165471444191095453989746155406706999199745750776296925442544786176347368851515015120793822815158448083424380595 : Rat) / (819 * 2 ^ 520)), ((104222952775211173089339328129673577365499255005319752453457036198685569283312282722706732170966907497750721290207115137406895720176024742176157314279061190989 : Rat) / (819 * 2 ^ 520))⟩
def q11EdgeS002G002082F01AtanShifted : QI := ⟨((104222952772654460917833159394522512898931430223165471444191095453989746155406706999199745750776296925442544786176347368851515015120793822815158448083424380595 : Rat) / (819 * 2 ^ 520)), ((104222952775211173089339328129673577365499255005319752453457036198685569283312282722706732170966907497750721290207115137406895720176024742176157314279061190989 : Rat) / (819 * 2 ^ 520))⟩
def q11EdgeS002G002082F01AtanPositive : QI := ⟨((411176397011471359545134964808019870010081049134899922871498204003772658851071447287660677879941057521384233516370351497798617681484844998301252531185380885726917322211781187 : Rat) / (78105926513671875 * 2 ^ 520)), ((411176397011715186619716286709748355866899559826378025900904285157808154700074355961537381722885899987646013050546710290091345619433957697446760928919551478855145063732286909 : Rat) / (78105926513671875 * 2 ^ 520))⟩
def q11EdgeS002G002082F01AtanValue : QI := ⟨((1686344379413 : Rat) / 1099511627776), ((1686344379415 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_6d8ad3475e1f4a8c : q11EdgeS002G002082F01AtanSeries.lo = N3.frac (104222952772654460917833159394522512898931430223165471444191095453989746155406706999199745750776296925442544786176347368851515015120793822815158448083424380595) (((819 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G002082F01AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_ad7115fda5d8b124 : q11EdgeS002G002082F01AtanSeries.hi = N3.frac (104222952775211173089339328129673577365499255005319752453457036198685569283312282722706732170966907497750721290207115137406895720176024742176157314279061190989) (((819 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G002082F01AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G002082F01AtanSeries_exact : atser q11EdgeS002G002082F01AtanRatio = q11EdgeS002G002082F01AtanSeries := by
  refine q11Atser082_exact q11EdgeS002G002082F01AtanRatio q11EdgeS002G002082F01AtanDown q11EdgeS002G002082F01AtanUp q11EdgeS002G002082F01AtanH0 q11EdgeS002G002082F01AtanP6 q11EdgeS002G002082F01AtanSeries
    q11EdgeS002G002082F01AtanDown_exact q11EdgeS002G002082F01AtanUp_exact q11EdgeS002G002082F01AtanH0_exact q11EdgeS002G002082F01AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G002082F01AtanDown = N3.frac (40783134755) (1099511627776) := rfl
  have hBridge5 : q11EdgeS002G002082F01AtanUp = N3.frac (10195783689) (274877906944) := rfl
  have hBridge6 : q11EdgeS002G002082F01AtanH0 = N3.frac (162607196925647580964763860950376244027798338232810829258510108848278290382501114077901743349821428602488118916123988603163) (((63 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_78b6fed8cb416ac0
  have hBridge7 : q11EdgeS002G002082F01AtanP6 = N3.frac (21172261631551837114792054793007217358654508340625114965787590303998717183274931278753179052426883649212298975896420508056640625) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_bec5ed444b746c67
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt10 : (0 : Int) * 1099511627776 ≤ (40783134755 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 40783134755 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS002G002082F01AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((63 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt14 : (((63 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt15 : (40783134755 : Int) * (162607196925647580964763860950376244027798338232810829258510108848278290382501114077901743349821428602488118916123988603163 : Int) * (((63 * 2 ^ 440 : Nat) : Int) : Int) = (6631631224351507010125737447893276728136463594113792612073114499689051366410563429376694366685192427881884282042749169490880848230065 : Int) * 1099511627776 * ((63 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS002G002082F01AtanDown * q11EdgeS002G002082F01AtanH0) = N3.frac (6631631224351507010125737447893276728136463594113792612073114499689051366410563429376694366685192427881884282042749169490880848230065) (((63 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (40783134755 : Int) * (21172261631551837114792054793007217358654508340625114965787590303998717183274931278753179052426883649212298975896420508056640625 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (863471199187694732820374774426556977225581979143985504587082510074711098232635554554755369679768805650531338737332214502219537781982421875 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS002G002082F01AtanDown * q11EdgeS002G002082F01AtanP6) = N3.frac (863471199187694732820374774426556977225581979143985504587082510074711098232635554554755369679768805650531338737332214502219537781982421875) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (863471199187694732820374774426556977225581979143985504587082510074711098232635554554755369679768805650531338737332214502219537781982421875 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (863471199187694732820374774426556977225581979143985504587082510074711098232635554554755369679768805650531338737332214502219537781982421875 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS002G002082F01AtanDown * q11EdgeS002G002082F01AtanP6) / (13 : Rat)) = N3.frac (863471199187694732820374774426556977225581979143985504587082510074711098232635554554755369679768805650531338737332214502219537781982421875) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((63 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt30 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((819 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 819 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 818)
  have hInt32 : ((6631631224351507010125737447893276728136463594113792612073114499689051366410563429376694366685192427881884282042749169490880848230065 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (863471199187694732820374774426556977225581979143985504587082510074711098232635554554755369679768805650531338737332214502219537781982421875 : Int) * ((63 * 2 ^ 440 : Nat) : Int)) * (((819 * 2 ^ 520 : Nat) : Int) : Int) = (104222952772654460917833159394522512898931430223165471444191095453989746155406706999199745750776296925442544786176347368851515015120793822815158448083424380595 : Int) * ((63 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS002G002082F01AtanDown * q11EdgeS002G002082F01AtanH0) - ((q11EdgeS002G002082F01AtanDown * q11EdgeS002G002082F01AtanP6) / (13 : Rat))) = N3.frac (104222952772654460917833159394522512898931430223165471444191095453989746155406706999199745750776296925442544786176347368851515015120793822815158448083424380595) (((819 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((63 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt35 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((819 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 819 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 818)
  have hInt37 : ((6631631224351507010125737447893276728136463594113792612073114499689051366410563429376694366685192427881884282042749169490880848230065 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (863471199187694732820374774426556977225581979143985504587082510074711098232635554554755369679768805650531338737332214502219537781982421875 : Int) * ((63 * 2 ^ 440 : Nat) : Int)) * (((819 * 2 ^ 520 : Nat) : Int) : Int) = (104222952772654461026630530492172049234298651800911650574614424826131919733379103268613344128088376799341721365827216880818463696024652850094820208613209536845 : Int) * ((63 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS002G002082F01AtanDown * q11EdgeS002G002082F01AtanH0) + ((q11EdgeS002G002082F01AtanDown * q11EdgeS002G002082F01AtanP6) / (13 : Rat))) = N3.frac (104222952772654461026630530492172049234298651800911650574614424826131919733379103268613344128088376799341721365827216880818463696024652850094820208613209536845) (((819 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((10195783689 : Int) * 1099511627776 - (40783134755 : Int) * 274877906944) * (1099511627776 : Int) = (1 : Int) * 274877906944 * 1099511627776 := rfl
  have hBridge43 : (q11EdgeS002G002082F01AtanUp - q11EdgeS002G002082F01AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((819 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 819 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 818)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((819 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 819 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 818)
  have hInt47 : ((104222952772654461026630530492172049234298651800911650574614424826131919733379103268613344128088376799341721365827216880818463696024652850094820208613209536845 : Int) * 1099511627776 + (1 : Int) * ((819 * 2 ^ 520 : Nat) : Int)) * (((819 * 2 ^ 520 : Nat) : Int) : Int) = (104222952775211173089339328129673577365499255005319752453457036198685569283312282722706732170966907497750721290207115137406895720176024742176157314279061190989 : Int) * ((819 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS002G002082F01AtanDown * q11EdgeS002G002082F01AtanH0) + ((q11EdgeS002G002082F01AtanDown * q11EdgeS002G002082F01AtanP6) / (13 : Rat))) + (q11EdgeS002G002082F01AtanUp - q11EdgeS002G002082F01AtanDown)) = N3.frac (104222952775211173089339328129673577365499255005319752453457036198685569283312282722706732170966907497750721290207115137406895720176024742176157314279061190989) (((819 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS002G002082F01AtanSeries.lo = N3.frac (104222952772654460917833159394522512898931430223165471444191095453989746155406706999199745750776296925442544786176347368851515015120793822815158448083424380595) (((819 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_6d8ad3475e1f4a8c
  have hBridge52 : q11EdgeS002G002082F01AtanSeries.hi = N3.frac (104222952775211173089339328129673577365499255005319752453457036198685569283312282722706732170966907497750721290207115137406895720176024742176157314279061190989) (((819 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_ad7115fda5d8b124
  have hInt53 : (((819 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 819 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 818)
  have hInt54 : (((819 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 819 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 818)
  have hInt55 : (104222952772654460917833159394522512898931430223165471444191095453989746155406706999199745750776296925442544786176347368851515015120793822815158448083424380595 : Int) * ((819 * 2 ^ 520 : Nat) : Int) = (104222952772654460917833159394522512898931430223165471444191095453989746155406706999199745750776296925442544786176347368851515015120793822815158448083424380595 : Int) * ((819 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS002G002082F01AtanDown * q11EdgeS002G002082F01AtanH0) - ((q11EdgeS002G002082F01AtanDown * q11EdgeS002G002082F01AtanP6) / (13 : Rat))) = q11EdgeS002G002082F01AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((819 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 819 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 818)
  have hInt58 : (((819 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 819 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 818)
  have hInt59 : (104222952775211173089339328129673577365499255005319752453457036198685569283312282722706732170966907497750721290207115137406895720176024742176157314279061190989 : Int) * ((819 * 2 ^ 520 : Nat) : Int) = (104222952775211173089339328129673577365499255005319752453457036198685569283312282722706732170966907497750721290207115137406895720176024742176157314279061190989 : Int) * ((819 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS002G002082F01AtanDown * q11EdgeS002G002082F01AtanH0) + ((q11EdgeS002G002082F01AtanDown * q11EdgeS002G002082F01AtanP6) / (13 : Rat))) + (q11EdgeS002G002082F01AtanUp - q11EdgeS002G002082F01AtanDown)) = q11EdgeS002G002082F01AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_836b27f66175775c : q11EdgeS002G002082F01AtanShifted.lo = N3.frac (104222952772654460917833159394522512898931430223165471444191095453989746155406706999199745750776296925442544786176347368851515015120793822815158448083424380595) (((819 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G002082F01AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_d2e7581b1aae3728 : q11EdgeS002G002082F01AtanShifted.hi = N3.frac (104222952775211173089339328129673577365499255005319752453457036198685569283312282722706732170966907497750721290207115137406895720176024742176157314279061190989) (((819 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G002082F01AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G002082F01AtanShifted_exact : atanS q11EdgeS002G002082F01AtanReduced = q11EdgeS002G002082F01AtanShifted := by
  refine q11AtanS082_exact q11EdgeS002G002082F01AtanReduced q11EdgeS002G002082F01AtanRatio q11EdgeS002G002082F01AtanIndex q11EdgeS002G002082F01AtanSeries q11EdgeS002G002082F01AtanShifted
    q11EdgeS002G002082F01AtanIndex_exact q11EdgeS002G002082F01AtanRatio_exact q11EdgeS002G002082F01AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G002082F01AtanSeries.lo = N3.frac (104222952772654460917833159394522512898931430223165471444191095453989746155406706999199745750776296925442544786176347368851515015120793822815158448083424380595) (((819 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_6d8ad3475e1f4a8c
  have hBridge5 : q11EdgeS002G002082F01AtanSeries.hi = N3.frac (104222952775211173089339328129673577365499255005319752453457036198685569283312282722706732170966907497750721290207115137406895720176024742176157314279061190989) (((819 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_ad7115fda5d8b124
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((819 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 819 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 818)
  have hInt8 : (((819 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 819 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 818)
  have hInt9 : ((0 : Int) * ((819 * 2 ^ 520 : Nat) : Int) + (104222952772654460917833159394522512898931430223165471444191095453989746155406706999199745750776296925442544786176347368851515015120793822815158448083424380595 : Int) * 1) * (((819 * 2 ^ 520 : Nat) : Int) : Int) = (104222952772654460917833159394522512898931430223165471444191095453989746155406706999199745750776296925442544786176347368851515015120793822815158448083424380595 : Int) * 1 * ((819 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS002G002082F01AtanSeries.lo) = N3.frac (104222952772654460917833159394522512898931430223165471444191095453989746155406706999199745750776296925442544786176347368851515015120793822815158448083424380595) (((819 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((819 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 819 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 818)
  have hInt13 : (((819 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 819 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 818)
  have hInt14 : ((0 : Int) * ((819 * 2 ^ 520 : Nat) : Int) + (104222952775211173089339328129673577365499255005319752453457036198685569283312282722706732170966907497750721290207115137406895720176024742176157314279061190989 : Int) * 1) * (((819 * 2 ^ 520 : Nat) : Int) : Int) = (104222952775211173089339328129673577365499255005319752453457036198685569283312282722706732170966907497750721290207115137406895720176024742176157314279061190989 : Int) * 1 * ((819 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS002G002082F01AtanSeries.hi) = N3.frac (104222952775211173089339328129673577365499255005319752453457036198685569283312282722706732170966907497750721290207115137406895720176024742176157314279061190989) (((819 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS002G002082F01AtanShifted.lo = N3.frac (104222952772654460917833159394522512898931430223165471444191095453989746155406706999199745750776296925442544786176347368851515015120793822815158448083424380595) (((819 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_836b27f66175775c
  have hBridge17 : q11EdgeS002G002082F01AtanShifted.hi = N3.frac (104222952775211173089339328129673577365499255005319752453457036198685569283312282722706732170966907497750721290207115137406895720176024742176157314279061190989) (((819 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_d2e7581b1aae3728
  have hInt18 : (((819 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 819 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 818)
  have hInt19 : (((819 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 819 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 818)
  have hInt20 : (104222952772654460917833159394522512898931430223165471444191095453989746155406706999199745750776296925442544786176347368851515015120793822815158448083424380595 : Int) * ((819 * 2 ^ 520 : Nat) : Int) = (104222952772654460917833159394522512898931430223165471444191095453989746155406706999199745750776296925442544786176347368851515015120793822815158448083424380595 : Int) * ((819 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS002G002082F01AtanSeries.lo) = q11EdgeS002G002082F01AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((819 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 819 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 818)
  have hInt23 : (((819 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 819 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 818)
  have hInt24 : (104222952775211173089339328129673577365499255005319752453457036198685569283312282722706732170966907497750721290207115137406895720176024742176157314279061190989 : Int) * ((819 * 2 ^ 520 : Nat) : Int) = (104222952775211173089339328129673577365499255005319752453457036198685569283312282722706732170966907497750721290207115137406895720176024742176157314279061190989 : Int) * ((819 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS002G002082F01AtanSeries.hi) = q11EdgeS002G002082F01AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS002G002082F01AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_d97b65794eec1671 : q11EdgeS002G002082F01AtanPositive.lo = N3.frac (411176397011471359545134964808019870010081049134899922871498204003772658851071447287660677879941057521384233516370351497798617681484844998301252531185380885726917322211781187) (((78105926513671875 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G002082F01AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_d316603eb984ed95 : q11EdgeS002G002082F01AtanPositive.hi = N3.frac (411176397011715186619716286709748355866899559826378025900904285157808154700074355961537381722885899987646013050546710290091345619433957697446760928919551478855145063732286909) (((78105926513671875 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G002082F01AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G002082F01AtanPositive_exact : atanP q11EdgeS002G002082F01AtanMagnitude = q11EdgeS002G002082F01AtanPositive := by
  refine q11AtanP082_exact q11EdgeS002G002082F01AtanMagnitude q11EdgeS002G002082F01AtanReduced q11EdgeS002G002082F01AtanShifted q11EdgeS002G002082F01AtanPositive
    q11EdgeS002G002082F01AtanReduced_exact q11EdgeS002G002082F01AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G002082F01AtanMagnitude = N3.frac (41177041890208033351) (1527340690000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (1527340690000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1527340689999999999 rfl
  have hInt7 : (1 : Int) * 1527340690000000000 < (41177041890208033351 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 39649701200208033350 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS002G002082F01AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS002G002082F01AtanShifted.lo = N3.frac (104222952772654460917833159394522512898931430223165471444191095453989746155406706999199745750776296925442544786176347368851515015120793822815158448083424380595) (((819 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_836b27f66175775c
  have hBridge24 : q11EdgeS002G002082F01AtanShifted.hi = N3.frac (104222952775211173089339328129673577365499255005319752453457036198685569283312282722706732170966907497750721290207115137406895720176024742176157314279061190989) (((819 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_d2e7581b1aae3728
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((819 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 819 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 818)
  have hInt32 : (((78105926513671875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 78105926513671875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 78105926513671874)
  have hInt33 : ((157079632679489661923 : Int) * ((819 * 2 ^ 520 : Nat) : Int) - (104222952775211173089339328129673577365499255005319752453457036198685569283312282722706732170966907497750721290207115137406895720176024742176157314279061190989 : Int) * 100000000000000000000) * (((78105926513671875 * 2 ^ 520 : Nat) : Int) : Int) = (411176397011471359545134964808019870010081049134899922871498204003772658851071447287660677879941057521384233516370351497798617681484844998301252531185380885726917322211781187 : Int) * 100000000000000000000 * ((819 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS002G002082F01AtanShifted.hi) = N3.frac (411176397011471359545134964808019870010081049134899922871498204003772658851071447287660677879941057521384233516370351497798617681484844998301252531185380885726917322211781187) (((78105926513671875 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((819 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 819 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 818)
  have hInt42 : (((78105926513671875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 78105926513671875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 78105926513671874)
  have hInt43 : ((314159265358979323847 : Int) * ((819 * 2 ^ 520 : Nat) : Int) - (104222952772654460917833159394522512898931430223165471444191095453989746155406706999199745750776296925442544786176347368851515015120793822815158448083424380595 : Int) * 200000000000000000000) * (((78105926513671875 * 2 ^ 520 : Nat) : Int) : Int) = (411176397011715186619716286709748355866899559826378025900904285157808154700074355961537381722885899987646013050546710290091345619433957697446760928919551478855145063732286909 : Int) * 200000000000000000000 * ((819 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS002G002082F01AtanShifted.lo) = N3.frac (411176397011715186619716286709748355866899559826378025900904285157808154700074355961537381722885899987646013050546710290091345619433957697446760928919551478855145063732286909) (((78105926513671875 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS002G002082F01AtanPositive.lo = N3.frac (411176397011471359545134964808019870010081049134899922871498204003772658851071447287660677879941057521384233516370351497798617681484844998301252531185380885726917322211781187) (((78105926513671875 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_d97b65794eec1671
  have hBridge46 : q11EdgeS002G002082F01AtanPositive.hi = N3.frac (411176397011715186619716286709748355866899559826378025900904285157808154700074355961537381722885899987646013050546710290091345619433957697446760928919551478855145063732286909) (((78105926513671875 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_d316603eb984ed95
  have hInt47 : (((78105926513671875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 78105926513671875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 78105926513671874)
  have hInt48 : (((78105926513671875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 78105926513671875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 78105926513671874)
  have hInt49 : (411176397011471359545134964808019870010081049134899922871498204003772658851071447287660677879941057521384233516370351497798617681484844998301252531185380885726917322211781187 : Int) * ((78105926513671875 * 2 ^ 520 : Nat) : Int) = (411176397011471359545134964808019870010081049134899922871498204003772658851071447287660677879941057521384233516370351497798617681484844998301252531185380885726917322211781187 : Int) * ((78105926513671875 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS002G002082F01AtanShifted.hi) = q11EdgeS002G002082F01AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((78105926513671875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 78105926513671875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 78105926513671874)
  have hInt52 : (((78105926513671875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 78105926513671875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 78105926513671874)
  have hInt53 : (411176397011715186619716286709748355866899559826378025900904285157808154700074355961537381722885899987646013050546710290091345619433957697446760928919551478855145063732286909 : Int) * ((78105926513671875 * 2 ^ 520 : Nat) : Int) = (411176397011715186619716286709748355866899559826378025900904285157808154700074355961537381722885899987646013050546710290091345619433957697446760928919551478855145063732286909 : Int) * ((78105926513671875 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS002G002082F01AtanShifted.lo) = q11EdgeS002G002082F01AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS002G002082F01AtanValue_exact : atanI q11EdgeS002G002082F01AtanArgument = q11EdgeS002G002082F01AtanValue := by
  refine q11AtanI082_exact q11EdgeS002G002082F01AtanArgument q11EdgeS002G002082F01AtanMagnitude q11EdgeS002G002082F01AtanPositive q11EdgeS002G002082F01AtanValue
    q11EdgeS002G002082F01AtanMagnitude_exact q11EdgeS002G002082F01AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G002082F01AtanArgument = N3.frac (41177041890208033351) (1527340690000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (1527340690000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1527340689999999999 rfl
  have hInt7 : (0 : Int) * 1527340690000000000 ≤ (41177041890208033351 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 41177041890208033351 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS002G002082F01AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS002G002082F01AtanPositive.lo = N3.frac (411176397011471359545134964808019870010081049134899922871498204003772658851071447287660677879941057521384233516370351497798617681484844998301252531185380885726917322211781187) (((78105926513671875 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_d97b65794eec1671
  have hBridge10 : q11EdgeS002G002082F01AtanPositive.hi = N3.frac (411176397011715186619716286709748355866899559826378025900904285157808154700074355961537381722885899987646013050546710290091345619433957697446760928919551478855145063732286909) (((78105926513671875 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_d316603eb984ed95
  have hInt11 : 0 < ((78105926513671875 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 78105926513671875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 78105926513671874)
  have hInt12 : (1686344379413 : Int) * ((78105926513671875 * 2 ^ 520 : Nat) : Int) ≤ (411176397011471359545134964808019870010081049134899922871498204003772658851071447287660677879941057521384233516370351497798617681484844998301252531185380885726917322211781187 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 63693789968929006467109754824841013299293768879514979846841501549525194136128841221542970187735218563636170512261134714928933482751893209793664264215522763646613522703450112 rfl
  have hInt13 : (411176397011471359545134964808019870010081049134899922871498204003772658851071447287660677879941057521384233516370351497798617681484844998301252531185380885726917322211781187 : Int) * 1099511627776 < ((1686344379413 : Int)+1) * ((78105926513671875 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 204396900817765012686970481345339357267249214691412026411840061497548163789414004823396850373756331907021448917786035100725959828356120481273942145354371636353386477296549887 rfl
  have hBridge14 : (rdn q11EdgeS002G002082F01AtanPositive.lo) = N3.frac (1686344379413) 1099511627776 := root129_rdn_cert (1686344379413 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((78105926513671875 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 78105926513671875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 78105926513671874)
  have hInt16 : ((1686344379415 : Int)-1) * ((78105926513671875 * 2 ^ 520 : Nat) : Int) < (411176397011715186619716286709748355866899559826378025900904285157808154700074355961537381722885899987646013050546710290091345619433957697446760928919551478855145063732286909 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 63693802851004385168356911072975401727899178631505057774884570722931058783430165858361543089623245449669830252600743041214867063994782190501596842334712336898041201645584383 rfl
  have hInt17 : (411176397011715186619716286709748355866899559826378025900904285157808154700074355961537381722885899987646013050546710290091345619433957697446760928919551478855145063732286909 : Int) * 1099511627776 ≤ (1686344379415 : Int) * ((78105926513671875 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 204396887935689633985723325097204968838643804939421948483796992324142299142112680186578277471868305020987789177446426774440026247113231500566009567235182063101958798354415616 rfl
  have hBridge18 : (rup q11EdgeS002G002082F01AtanPositive.hi) = N3.frac (1686344379415) 1099511627776 := root129_rup_cert (1686344379415 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS002G002082F01AtanValue.lo = N3.frac (1686344379413) (1099511627776) := rfl
  have hBridge20 : q11EdgeS002G002082F01AtanValue.hi = N3.frac (1686344379415) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1686344379413 : Int) * 1099511627776 = (1686344379413 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS002G002082F01AtanPositive.lo) = q11EdgeS002G002082F01AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1686344379415 : Int) * 1099511627776 = (1686344379415 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS002G002082F01AtanPositive.hi) = q11EdgeS002G002082F01AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS002G002082F01 : EV := ⟨⟨((1788834070047 : Rat) / 1099511627776), ((447208517513 : Rat) / 274877906944)⟩, ⟨((2992174217093 : Rat) / 2199023255552), ((2992174217095 : Rat) / 2199023255552)⟩, ⟨((1686344379413 : Rat) / 1099511627776), ((1686344379415 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS002G002082F01AtU_exact : edge q11EdgeS002G002082F01U q11EdgeS002G002082Y = q11EdgeS002G002082F01 := by
  refine q11Edge082_exact q11EdgeS002G002082F01U q11EdgeS002G002082Y q11EdgeS002G002082F01LogArgument q11EdgeS002G002082F01AtanArgument q11EdgeS002G002082F01LogValue q11EdgeS002G002082F01AtanValue q11EdgeS002G002082F01
    q11EdgeS002G002082F01LogArgument_exact q11EdgeS002G002082F01AtanArgument_exact q11EdgeS002G002082F01LogValue_exact q11EdgeS002G002082F01AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G002082F01U = N3.frac (782363795913952633669) (200802930740815405000) := rfl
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
  have hInt18 : (0 : Int) * 200802930740815405000 ≤ (782363795913952633669 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 782363795913952633669 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS002G002082F01U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (40160586148163081 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 40160586148163080 rfl
  have hInt22 : (0 : Int) * 40160586148163081 ≤ (5803894622000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5803894622000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS002G002082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS002G002082F01LogValue.lo = N3.frac (2992174217093) (1099511627776) := rfl
  have hBridge25 : q11EdgeS002G002082F01LogValue.hi = N3.frac (2992174217095) (1099511627776) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (2992174217093 : Int) * (2199023255552 : Int) = (2992174217093 : Int) * 2 * 1099511627776 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G002082F01LogValue.lo) = N3.frac (2992174217093) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (2992174217095 : Int) * (2199023255552 : Int) = (2992174217095 : Int) * 2 * 1099511627776 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G002082F01LogValue.hi) = N3.frac (2992174217095) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS002G002082F01AtanValue.lo = N3.frac (1686344379413) (1099511627776) := rfl
  have hBridge37 : q11EdgeS002G002082F01AtanValue.hi = N3.frac (1686344379415) (1099511627776) := rfl
  have hInt38 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((2992174217093 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (793150961541 : Int) * 2199023255552 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G002082F01LogValue.lo) - (1 : Rat)) = N3.frac (793150961541) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (200802930740815405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (441570314482050671026173378560000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (782363795913952633669 : Int) * (793150961541 : Int) * (441570314482050671026173378560000 : Int) = (620532597004018218292496680723929 : Int) * 200802930740815405000 * 2199023255552 := rfl
  have hBridge47 : (q11EdgeS002G002082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G002082F01LogValue.lo) - (1 : Rat))) = N3.frac (620532597004018218292496680723929) (441570314482050671026173378560000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (40160586148163081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (344976808189102086739197952 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (5803894622000000 : Int) * (1686344379413 : Int) * (344976808189102086739197952 : Int) = (76463789644648736069421875 : Int) * 40160586148163081 * 1099511627776 := rfl
  have hBridge52 : (q11EdgeS002G002082Y * q11EdgeS002G002082F01AtanValue.lo) = N3.frac (76463789644648736069421875) (344976808189102086739197952) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (441570314482050671026173378560000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (344976808189102086739197952 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (441570314482050671026173378560000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((620532597004018218292496680723929 : Int) * 344976808189102086739197952 + (76463789644648736069421875 : Int) * 441570314482050671026173378560000) * (441570314482050671026173378560000 : Int) = (718406247749168600461356680723929 : Int) * 441570314482050671026173378560000 * 344976808189102086739197952 := rfl
  have hBridge57 : ((q11EdgeS002G002082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G002082F01LogValue.lo) - (1 : Rat))) + (q11EdgeS002G002082Y * q11EdgeS002G002082F01AtanValue.lo)) = N3.frac (718406247749168600461356680723929) (441570314482050671026173378560000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((2992174217095 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (793150961543 : Int) * 2199023255552 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G002082F01LogValue.hi) - (1 : Rat)) = N3.frac (793150961543) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (200802930740815405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (441570314482050671026173378560000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (782363795913952633669 : Int) * (793150961543 : Int) * (441570314482050671026173378560000 : Int) = (620532597005582945884324585991267 : Int) * 200802930740815405000 * 2199023255552 := rfl
  have hBridge67 : (q11EdgeS002G002082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G002082F01LogValue.hi) - (1 : Rat))) = N3.frac (620532597005582945884324585991267) (441570314482050671026173378560000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (40160586148163081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (344976808189102086739197952 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (5803894622000000 : Int) * (1686344379415 : Int) * (344976808189102086739197952 : Int) = (76463789644739421922890625 : Int) * 40160586148163081 * 1099511627776 := rfl
  have hBridge72 : (q11EdgeS002G002082Y * q11EdgeS002G002082F01AtanValue.hi) = N3.frac (76463789644739421922890625) (344976808189102086739197952) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (441570314482050671026173378560000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (344976808189102086739197952 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (441570314482050671026173378560000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((620532597005582945884324585991267 : Int) * 344976808189102086739197952 + (76463789644739421922890625 : Int) * 441570314482050671026173378560000) * (441570314482050671026173378560000 : Int) = (718406247750849405945624585991267 : Int) * 441570314482050671026173378560000 * 344976808189102086739197952 := rfl
  have hBridge77 : ((q11EdgeS002G002082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G002082F01LogValue.hi) - (1 : Rat))) + (q11EdgeS002G002082Y * q11EdgeS002G002082F01AtanValue.hi)) = N3.frac (718406247750849405945624585991267) (441570314482050671026173378560000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (441570314482050671026173378560000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (1788834070047 : Int) * 441570314482050671026173378560000 ≤ (718406247749168600461356680723929 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 276255465296885774733808871931904 rfl
  have hInt80 : (718406247749168600461356680723929 : Int) * 1099511627776 < ((1788834070047 : Int)+1) * 441570314482050671026173378560000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 165314849185164896292364506628095 rfl
  have hBridge81 : (rdn ((q11EdgeS002G002082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G002082F01LogValue.lo) - (1 : Rat))) + (q11EdgeS002G002082Y * q11EdgeS002G002082F01AtanValue.lo))) = N3.frac (1788834070047) 1099511627776 := root129_rdn_cert (1788834070047 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (441570314482050671026173378560000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((1788834070052 : Int)-1) * 441570314482050671026173378560000 < (718406247750849405945624585991267 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 358039381350915570793684184072191 rfl
  have hInt84 : (718406247750849405945624585991267 : Int) * 1099511627776 ≤ (1788834070052 : Int) * 441570314482050671026173378560000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 83530933131135100232489194487808 rfl
  have hBridge85 : (rup ((q11EdgeS002G002082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G002082F01LogValue.hi) - (1 : Rat))) + (q11EdgeS002G002082Y * q11EdgeS002G002082F01AtanValue.hi))) = N3.frac (1788834070052) 1099511627776 := root129_rup_cert (1788834070052 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS002G002082F01.g.lo = N3.frac (1788834070047) (1099511627776) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (1788834070047 : Int) * 1099511627776 = (1788834070047 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS002G002082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G002082F01LogValue.lo) - (1 : Rat))) + (q11EdgeS002G002082Y * q11EdgeS002G002082F01AtanValue.lo))) = q11EdgeS002G002082F01.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS002G002082F01.g.hi = N3.frac (447208517513) (274877906944) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (1788834070052 : Int) * 274877906944 = (447208517513 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS002G002082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G002082F01LogValue.hi) - (1 : Rat))) + (q11EdgeS002G002082Y * q11EdgeS002G002082F01AtanValue.hi))) = q11EdgeS002G002082F01.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS002G002082F01.l.lo = N3.frac (2992174217093) (2199023255552) := rfl
  have hInt97 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (2992174217093 : Int) * 2199023255552 = (2992174217093 : Int) * 2199023255552 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G002082F01LogValue.lo) = q11EdgeS002G002082F01.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS002G002082F01.l.hi = N3.frac (2992174217095) (2199023255552) := rfl
  have hInt102 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (2992174217095 : Int) * 2199023255552 = (2992174217095 : Int) * 2199023255552 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G002082F01LogValue.hi) = q11EdgeS002G002082F01.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS002G002082F01.a.lo = N3.frac (1686344379413) (1099511627776) := rfl
  have hInt107 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (1686344379413 : Int) * 1099511627776 = (1686344379413 : Int) * 1099511627776 := rfl
  have hBridge110 : q11EdgeS002G002082F01AtanValue.lo = q11EdgeS002G002082F01.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS002G002082F01.a.hi = N3.frac (1686344379415) (1099511627776) := rfl
  have hInt112 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (1686344379415 : Int) * 1099511627776 = (1686344379415 : Int) * 1099511627776 := rfl
  have hBridge115 : q11EdgeS002G002082F01AtanValue.hi = q11EdgeS002G002082F01.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS002G002082F01_exact : edge (q11EdgeS002G002082X + frequencyEdge 1) q11EdgeS002G002082Y = q11EdgeS002G002082F01 := by
  rw [q11EdgeS002G002082F01U_exact]
  exact q11EdgeS002G002082F01AtU_exact

end Li2Lean.P0.Q11Data
end
