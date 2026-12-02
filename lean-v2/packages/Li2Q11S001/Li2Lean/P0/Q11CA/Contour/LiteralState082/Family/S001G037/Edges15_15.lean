/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S001G037.Coordinates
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
def q11EdgeS001G037082E2U : Rat := ((31155056129733318961 : Rat) / 78401692340371445000)
def q11EdgeS001G037082E2LogArgument : Rat := ((1083997077301669176773930180636562119521 : Rat) / 6146825361834258508822600571388025000000)
def q11EdgeS001G037082E2AtanArgument : Rat := ((31155056129733318961 : Rat) / 10647044418750000000)
theorem q11EdgeS001G037082E2U_exact : q11EdgeS001G037082X - 2 = q11EdgeS001G037082E2U := by
  have hBridge1 : q11EdgeS001G037082X = N3.frac (187958440810476208961) (78401692340371445000) := rfl
  have hBridge2 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt3 : (78401692340371445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (78401692340371445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((187958440810476208961 : Int) * 1 - (2 : Int) * 78401692340371445000) * (78401692340371445000 : Int) = (31155056129733318961 : Int) * 78401692340371445000 * 1 := rfl
  have hBridge7 : (q11EdgeS001G037082X - (2 : Rat)) = N3.frac (31155056129733318961) (78401692340371445000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS001G037082E2U = N3.frac (31155056129733318961) (78401692340371445000) := rfl
  have hInt9 : (78401692340371445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (78401692340371445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (31155056129733318961 : Int) * 78401692340371445000 = (31155056129733318961 : Int) * 78401692340371445000 := rfl
  have hBridge12 : (q11EdgeS001G037082X - (2 : Rat)) = q11EdgeS001G037082E2U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS001G037082E2LogArgument_exact : q11EdgeS001G037082E2U ^ 2 + q11EdgeS001G037082Y ^ 2 = q11EdgeS001G037082E2LogArgument := by
  have hBridge1 : q11EdgeS001G037082E2U = N3.frac (31155056129733318961) (78401692340371445000) := rfl
  have hInt2 : (78401692340371445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (78401692340371445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (6146825361834258508822600571388025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (31155056129733318961 : Int) * (31155056129733318961 : Int) * (6146825361834258508822600571388025000000 : Int) = (970637522446833651422367680636562119521 : Int) * 78401692340371445000 * 78401692340371445000 := rfl
  have hBridge6 : (q11EdgeS001G037082E2U * q11EdgeS001G037082E2U) = N3.frac (970637522446833651422367680636562119521) (6146825361834258508822600571388025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G037082E2U ^ 2) = (q11EdgeS001G037082E2U * q11EdgeS001G037082E2U) := pow_two q11EdgeS001G037082E2U
  have hBridge8 : (q11EdgeS001G037082E2U ^ 2) = N3.frac (970637522446833651422367680636562119521) (6146825361834258508822600571388025000000) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G037082Y = N3.frac (2129408883750000) (15680338468074289) := rfl
  have hInt10 : (15680338468074289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (15680338468074289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (245873014473370340352904022855521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2129408883750000 : Int) * (2129408883750000 : Int) * (245873014473370340352904022855521 : Int) = (4534382194193421014062500000000 : Int) * 15680338468074289 * 15680338468074289 := rfl
  have hBridge14 : (q11EdgeS001G037082Y * q11EdgeS001G037082Y) = N3.frac (4534382194193421014062500000000) (245873014473370340352904022855521) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS001G037082Y ^ 2) = (q11EdgeS001G037082Y * q11EdgeS001G037082Y) := pow_two q11EdgeS001G037082Y
  have hBridge16 : (q11EdgeS001G037082Y ^ 2) = N3.frac (4534382194193421014062500000000) (245873014473370340352904022855521) := hBridge15.trans hBridge14
  have hInt17 : (6146825361834258508822600571388025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (245873014473370340352904022855521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (6146825361834258508822600571388025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((970637522446833651422367680636562119521 : Int) * 245873014473370340352904022855521 + (4534382194193421014062500000000 : Int) * 6146825361834258508822600571388025000000) * (6146825361834258508822600571388025000000 : Int) = (1083997077301669176773930180636562119521 : Int) * 6146825361834258508822600571388025000000 * 245873014473370340352904022855521 := rfl
  have hBridge21 : ((q11EdgeS001G037082E2U ^ 2) + (q11EdgeS001G037082Y ^ 2)) = N3.frac (1083997077301669176773930180636562119521) (6146825361834258508822600571388025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS001G037082E2LogArgument = N3.frac (1083997077301669176773930180636562119521) (6146825361834258508822600571388025000000) := rfl
  have hInt23 : (6146825361834258508822600571388025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (6146825361834258508822600571388025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1083997077301669176773930180636562119521 : Int) * 6146825361834258508822600571388025000000 = (1083997077301669176773930180636562119521 : Int) * 6146825361834258508822600571388025000000 := rfl
  have hBridge26 : ((q11EdgeS001G037082E2U ^ 2) + (q11EdgeS001G037082Y ^ 2)) = q11EdgeS001G037082E2LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS001G037082E2AtanArgument_exact : q11EdgeS001G037082E2U / q11EdgeS001G037082Y = q11EdgeS001G037082E2AtanArgument := by
  have hBridge1 : q11EdgeS001G037082E2U = N3.frac (31155056129733318961) (78401692340371445000) := rfl
  have hBridge2 : q11EdgeS001G037082Y = N3.frac (2129408883750000) (15680338468074289) := rfl
  have hInt3 : (78401692340371445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (15680338468074289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (10647044418750000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (2129408883750000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (31155056129733318961 : Int) * 15680338468074289 * (10647044418750000000 : Int) = (31155056129733318961 : Int) * 78401692340371445000 * (2129408883750000 : Int) := rfl
  have hBridge8 : (q11EdgeS001G037082E2U / q11EdgeS001G037082Y) = N3.frac (31155056129733318961) (10647044418750000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS001G037082E2AtanArgument = N3.frac (31155056129733318961) (10647044418750000000) := rfl
  have hInt10 : (10647044418750000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (10647044418750000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (31155056129733318961 : Int) * 10647044418750000000 = (31155056129733318961 : Int) * 10647044418750000000 := rfl
  have hBridge13 : (q11EdgeS001G037082E2U / q11EdgeS001G037082Y) = q11EdgeS001G037082E2AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS001G037082E2LogK : Int := -2
def q11EdgeS001G037082E2LogDown : Rat := ((775598668131 : Rat) / 1099511627776)
def q11EdgeS001G037082E2LogUp : Rat := ((193899667033 : Rat) / 274877906944)
def q11EdgeS001G037082E2LogY : Rat := ((-323912959645 : Rat) / 1875110295907)
theorem q11EdgeS001G037082E2LogK_exact : logRed q11EdgeS001G037082E2LogArgument = q11EdgeS001G037082E2LogK := by
  have hBridge1 : q11EdgeS001G037082E2LogArgument = N3.frac (1083997077301669176773930180636562119521) (6146825361834258508822600571388025000000) := rfl
  have hInt2 : (6146825361834258508822600571388025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (1740083664073631396883498203199349462881 : Int) * 1083997077301669176773930180636562119521 + (-306865006744445103899143845146551862171 : Int) * 6146825361834258508822600571388025000000 = 1 := rfl
  have hBridge4 : q11EdgeS001G037082E2LogArgument.num = (1083997077301669176773930180636562119521 : Int) ∧ q11EdgeS001G037082E2LogArgument.den = (6146825361834258508822600571388025000000 : Nat) := N3.canonical hInt2 (1740083664073631396883498203199349462881) (-306865006744445103899143845146551862171) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 129 ≤ 1083997077301669176773930180636562119521 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (1083997077301669176773930180636562119521 : Nat) < 2 ^ (129 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 1083997077301669176773930180636562119521 = 129 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 132 ≤ 6146825361834258508822600571388025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (6146825361834258508822600571388025000000 : Nat) < 2 ^ (132 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 6146825361834258508822600571388025000000 = 132 := N3.log2 hInt8 hInt9
  have hInt11 : (-3 : Int) < 0 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt12 : ((2 : Int) ^ 3) = 8 := rfl
  have hBridge13 : ((2 : Rat) ^ 3) = 8 := by exact_mod_cast hInt12
  have hBridge14 : ((1 : Rat) / 8) = N3.frac (1) (8) := by simp only [N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge15 : pow2z (-3 : Int) = ((1 : Rat) / 8) := by rw [root129_pow2z_neg _ hInt11]; change 1 / (2 : Rat) ^ 3 = ((1 : Rat) / 8); rw [hBridge13]
  have hBridge16 : pow2z (-3 : Int) = ((1 : Rat) / 8) := hBridge15
  have hBridge17 : pow2z (-3 : Int) = N3.frac (1) (8) := hBridge16.trans hBridge14
  have hInt18 : (6146825361834258508822600571388025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (768353170229282313602825071423503125000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1083997077301669176773930180636562119521 : Int) * 8 * (768353170229282313602825071423503125000 : Int) = (1083997077301669176773930180636562119521 : Int) * 6146825361834258508822600571388025000000 * (1 : Int) := rfl
  have hBridge23 : (q11EdgeS001G037082E2LogArgument / pow2z (-3 : Int)) = N3.frac (1083997077301669176773930180636562119521) (768353170229282313602825071423503125000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge17).trans (N3.div hInt18 hInt21 hInt19 hInt20 hInt22)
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
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : 0 < (768353170229282313602825071423503125000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 768353170229282313602825071423503124999 rfl
  have hInt42 : (4 : Int) * 768353170229282313602825071423503125000 < (1083997077301669176773930180636562119521 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 178578550987878275910490256215673858562 rfl
  have hBridge43 : ((4 : Rat) / (3 : Rat)) < (q11EdgeS001G037082E2LogArgument / pow2z (-3 : Int)) := by simpa only [hBridge31, hBridge23] using N3.lt hInt40 hInt41 hInt42
  have hInt44 : (129 : Int) - 132 = -3 := rfl
  have he : (Nat.log2 q11EdgeS001G037082E2LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS001G037082E2LogArgument.den : Int) = -3 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 1083997077301669176773930180636562119521 : Int) - (Nat.log2 6146825361834258508822600571388025000000 : Int)) = -3
    rw [hBridge7, hBridge10]
    exact hInt44
  exact root129_logRed_upper q11EdgeS001G037082E2LogArgument (-3) he hBridge43
theorem q11EdgeS001G037082E2LogDown_exact : rdn (q11EdgeS001G037082E2LogArgument / pow2z q11EdgeS001G037082E2LogK) = q11EdgeS001G037082E2LogDown := by
  have hInt1 : (-2 : Int) < 0 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1 rfl
  have hInt2 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge3 : ((2 : Rat) ^ 2) = 4 := by exact_mod_cast hInt2
  have hBridge4 : ((1 : Rat) / 4) = N3.frac (1) (4) := by simp only [N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : pow2z (-2 : Int) = ((1 : Rat) / 4) := by rw [root129_pow2z_neg _ hInt1]; change 1 / (2 : Rat) ^ 2 = ((1 : Rat) / 4); rw [hBridge3]
  have hBridge6 : pow2z (-2 : Int) = ((1 : Rat) / 4) := hBridge5
  have hBridge7 : pow2z (-2 : Int) = N3.frac (1) (4) := hBridge6.trans hBridge4
  have hBridge8 : pow2z q11EdgeS001G037082E2LogK = pow2z (-2 : Int) := by simp only [q11EdgeS001G037082E2LogK]
  have hBridge9 : pow2z q11EdgeS001G037082E2LogK = N3.frac (1) (4) := hBridge8.trans hBridge7
  have hBridge10 : q11EdgeS001G037082E2LogArgument = N3.frac (1083997077301669176773930180636562119521) (6146825361834258508822600571388025000000) := rfl
  have hInt11 : (6146825361834258508822600571388025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1536706340458564627205650142847006250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1083997077301669176773930180636562119521 : Int) * 4 * (1536706340458564627205650142847006250000 : Int) = (1083997077301669176773930180636562119521 : Int) * 6146825361834258508822600571388025000000 * (1 : Int) := rfl
  have hBridge16 : (q11EdgeS001G037082E2LogArgument / pow2z q11EdgeS001G037082E2LogK) = N3.frac (1083997077301669176773930180636562119521) (1536706340458564627205650142847006250000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge9).trans (N3.div hInt11 hInt14 hInt12 hInt13 hInt15)
  have hInt17 : 0 < (1536706340458564627205650142847006250000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt18 : (775598668131 : Int) * 1536706340458564627205650142847006250000 ≤ (1083997077301669176773930180636562119521 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 259013703859086242592187894442556665296 rfl
  have hInt19 : (1083997077301669176773930180636562119521 : Int) * 1099511627776 < ((775598668131 : Int)+1) * 1536706340458564627205650142847006250000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1277692636599478384613462248404449584703 rfl
  have hBridge20 : (rdn (q11EdgeS001G037082E2LogArgument / pow2z q11EdgeS001G037082E2LogK)) = N3.frac (775598668131) 1099511627776 := root129_rdn_cert (775598668131 : Int) hInt17 hBridge16 hInt18 hInt19
  have hBridge21 : q11EdgeS001G037082E2LogDown = N3.frac (775598668131) (1099511627776) := rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (775598668131 : Int) * 1099511627776 = (775598668131 : Int) * 1099511627776 := rfl
  have hBridge25 : (rdn (q11EdgeS001G037082E2LogArgument / pow2z q11EdgeS001G037082E2LogK)) = q11EdgeS001G037082E2LogDown := by simpa only [hBridge20, hBridge21] using N3.eq hInt22 hInt23 hInt24
  exact hBridge25
theorem q11EdgeS001G037082E2LogUp_exact : rup (q11EdgeS001G037082E2LogArgument / pow2z q11EdgeS001G037082E2LogK) = q11EdgeS001G037082E2LogUp := by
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
  have hBridge15 : pow2z q11EdgeS001G037082E2LogK = pow2z (-2 : Int) := by simp only [q11EdgeS001G037082E2LogK]
  have hBridge16 : pow2z q11EdgeS001G037082E2LogK = N3.frac (1) (4) := hBridge15.trans hBridge14
  have hBridge17 : q11EdgeS001G037082E2LogArgument = N3.frac (1083997077301669176773930180636562119521) (6146825361834258508822600571388025000000) := rfl
  have hInt18 : (6146825361834258508822600571388025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1536706340458564627205650142847006250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1083997077301669176773930180636562119521 : Int) * 4 * (1536706340458564627205650142847006250000 : Int) = (1083997077301669176773930180636562119521 : Int) * 6146825361834258508822600571388025000000 * (1 : Int) := rfl
  have hBridge23 : (q11EdgeS001G037082E2LogArgument / pow2z q11EdgeS001G037082E2LogK) = N3.frac (1083997077301669176773930180636562119521) (1536706340458564627205650142847006250000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge17 hBridge16).trans (N3.div hInt18 hInt21 hInt19 hInt20 hInt22)
  have hInt24 : 0 < (1536706340458564627205650142847006250000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt25 : ((775598668132 : Int)-1) * 1536706340458564627205650142847006250000 < (1083997077301669176773930180636562119521 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 259013703859086242592187894442556665295 rfl
  have hInt26 : (1083997077301669176773930180636562119521 : Int) * 1099511627776 ≤ (775598668132 : Int) * 1536706340458564627205650142847006250000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1277692636599478384613462248404449584704 rfl
  have hBridge27 : (rup (q11EdgeS001G037082E2LogArgument / pow2z q11EdgeS001G037082E2LogK)) = N3.frac (775598668132) 1099511627776 := root129_rup_cert (775598668132 : Int) hInt24 hBridge23 hInt25 hInt26
  have hBridge28 : q11EdgeS001G037082E2LogUp = N3.frac (193899667033) (274877906944) := rfl
  have hInt29 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (775598668132 : Int) * 274877906944 = (193899667033 : Int) * 1099511627776 := rfl
  have hBridge32 : (rup (q11EdgeS001G037082E2LogArgument / pow2z q11EdgeS001G037082E2LogK)) = q11EdgeS001G037082E2LogUp := by simpa only [hBridge27, hBridge28] using N3.eq hInt29 hInt30 hInt31
  exact hBridge32
theorem q11EdgeS001G037082E2LogY_exact : logCoordinate q11EdgeS001G037082E2LogDown = q11EdgeS001G037082E2LogY := by
  have hBridge1 : q11EdgeS001G037082E2LogDown = N3.frac (775598668131) (1099511627776) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((775598668131 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-323912959645 : Int) * 1099511627776 * 1 := rfl
  have hBridge7 : (q11EdgeS001G037082E2LogDown - (1 : Rat)) = N3.frac (-323912959645) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((775598668131 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (1875110295907 : Int) * 1099511627776 * 1 := rfl
  have hBridge13 : (q11EdgeS001G037082E2LogDown + (1 : Rat)) = N3.frac (1875110295907) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1875110295907 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1875110295907 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-323912959645 : Int) * 1099511627776 * (1875110295907 : Int) = (-323912959645 : Int) * 1099511627776 * (1875110295907 : Int) := rfl
  have hBridge19 : ((q11EdgeS001G037082E2LogDown - (1 : Rat)) / (q11EdgeS001G037082E2LogDown + (1 : Rat))) = N3.frac (-323912959645) (1875110295907) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS001G037082E2LogDown = ((q11EdgeS001G037082E2LogDown - (1 : Rat)) / (q11EdgeS001G037082E2LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS001G037082E2LogDown = N3.frac (-323912959645) (1875110295907) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS001G037082E2LogY = N3.frac (-323912959645) (1875110295907) := rfl
  have hInt23 : (1875110295907 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1875110295907 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-323912959645 : Int) * 1875110295907 = (-323912959645 : Int) * 1875110295907 := rfl
  have hBridge26 : logCoordinate q11EdgeS001G037082E2LogDown = q11EdgeS001G037082E2LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS001G037082E2LogH0 : Rat := ((34196799391525732243386541290473488711576215613096906387235387281353663929176168703895178671360711155857153919309131221800212 : Rat) / 33853902108004639399950779538571070332363188124947200392780314842389411918348970231700009523285550852265552392299479608409687)
def q11EdgeS001G037082E2LogH1 : Rat := ((3268190745942074814788446582451729097051596247222093959110796096134369324679488130098792399194439381 : Rat) / 9628421570214498166177823135287528704300029783840419770384910282453890551205273734872082894212687263)
def q11EdgeS001G037082E2LogH2 : Rat := ((2798184808526142683622699087922577788970334583198753145529136521490730906912 : Rat) / 13692144208075158201688771906277378771175041405189145630181309769769595866435)
def q11EdgeS001G037082E2LogH3 : Rat := ((113908104531076410068292812281633676624927126744509 : Rat) / 778839238176604315124409392816539510403790427383663)
def q11EdgeS001G037082E2LogH4 : Rat := ((3601881935346787154292124 : Rat) / 31644347596347933908573841)
def q11EdgeS001G037082E2LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS001G037082E2LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS001G037082E2LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS001G037082E2LogP1 : Rat := ((104919605425983398526025 : Rat) / 3516038621816437100952649)
def q11EdgeS001G037082E2LogP2 : Rat := ((11008123602744045001278106260032238142602300625 : Rat) / 12362527590104830398800149092326023974663340117201)
def q11EdgeS001G037082E2LogP3 : Rat := ((1154967984880360021327782035993408032638687292630647776817398936265625 : Rat) / 43467124470079867306948482242150408797381083825997287714861300856411415449)
def q11EdgeS001G037082E2LogP4 : Rat := ((121178785253290533083592886337776597103054983288682355180798835536267271270513643542875390625 : Rat) / 152832088416103145494886081512500455623809996568895551910871591784982389701671011664636236416074401)
def q11EdgeS001G037082E2LogP5 : Rat := ((12714030334775218452822060092411885582387471774595406129319739595913853476292131542595457000422460058655871103515625 : Rat) / 537363525523883165078583802199540798926399811507098418933020870514117649497602702090476341639453188131199244322213962038249)
def q11EdgeS001G037082E2LogP6 : Rat := ((1333951046098599534829324609757696666780821691622785338549417015495339731478393546102775433323172349579073067064505324008175280820556640625 : Rat) / 1889390909697415985244433125780992202394131565534821574720376909527364236831457469553115125214262025321389960972993429528530024864959911359675871601)
theorem q11EdgeS001G037082E2LogH6_exact : hsum (q11EdgeS001G037082E2LogY ^ 2) 6 0 = q11EdgeS001G037082E2LogH6 := by
  have hBridge1 : q11EdgeS001G037082E2LogY = N3.frac (-323912959645) (1875110295907) := rfl
  have hInt2 : (1875110295907 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1875110295907 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3516038621816437100952649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-323912959645 : Int) * (-323912959645 : Int) * (3516038621816437100952649 : Int) = (104919605425983398526025 : Int) * 1875110295907 * 1875110295907 := rfl
  have hBridge6 : (q11EdgeS001G037082E2LogY * q11EdgeS001G037082E2LogY) = N3.frac (104919605425983398526025) (3516038621816437100952649) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G037082E2LogY ^ 2) = (q11EdgeS001G037082E2LogY * q11EdgeS001G037082E2LogY) := pow_two q11EdgeS001G037082E2LogY
  have hBridge8 : (q11EdgeS001G037082E2LogY ^ 2) = N3.frac (104919605425983398526025) (3516038621816437100952649) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G037082E2LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS001G037082E2LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS001G037082E2LogH5_exact : hsum (q11EdgeS001G037082E2LogY ^ 2) 5 1 = q11EdgeS001G037082E2LogH5 := by
  have hBridge1 : q11EdgeS001G037082E2LogY = N3.frac (-323912959645) (1875110295907) := rfl
  have hInt2 : (1875110295907 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1875110295907 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3516038621816437100952649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-323912959645 : Int) * (-323912959645 : Int) * (3516038621816437100952649 : Int) = (104919605425983398526025 : Int) * 1875110295907 * 1875110295907 := rfl
  have hBridge6 : (q11EdgeS001G037082E2LogY * q11EdgeS001G037082E2LogY) = N3.frac (104919605425983398526025) (3516038621816437100952649) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G037082E2LogY ^ 2) = (q11EdgeS001G037082E2LogY * q11EdgeS001G037082E2LogY) := pow_two q11EdgeS001G037082E2LogY
  have hBridge8 : (q11EdgeS001G037082E2LogY ^ 2) = N3.frac (104919605425983398526025) (3516038621816437100952649) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G037082E2LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G037082E2LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (3516038621816437100952649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (104919605425983398526025 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 3516038621816437100952649 * 1 := rfl
  have hBridge23 : ((q11EdgeS001G037082E2LogY ^ 2) * q11EdgeS001G037082E2LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS001G037082E2LogY ^ 2) * q11EdgeS001G037082E2LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS001G037082E2LogY ^ 2) * q11EdgeS001G037082E2LogH6)) = q11EdgeS001G037082E2LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G037082E2LogY ^ 2) 5 0 q11EdgeS001G037082E2LogH6 q11EdgeS001G037082E2LogH5 q11EdgeS001G037082E2LogH6_exact hBridge32
theorem q11EdgeS001G037082E2LogH4_exact : hsum (q11EdgeS001G037082E2LogY ^ 2) 4 2 = q11EdgeS001G037082E2LogH4 := by
  have hBridge1 : q11EdgeS001G037082E2LogY = N3.frac (-323912959645) (1875110295907) := rfl
  have hInt2 : (1875110295907 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1875110295907 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3516038621816437100952649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-323912959645 : Int) * (-323912959645 : Int) * (3516038621816437100952649 : Int) = (104919605425983398526025 : Int) * 1875110295907 * 1875110295907 := rfl
  have hBridge6 : (q11EdgeS001G037082E2LogY * q11EdgeS001G037082E2LogY) = N3.frac (104919605425983398526025) (3516038621816437100952649) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G037082E2LogY ^ 2) = (q11EdgeS001G037082E2LogY * q11EdgeS001G037082E2LogY) := pow_two q11EdgeS001G037082E2LogY
  have hBridge8 : (q11EdgeS001G037082E2LogY ^ 2) = N3.frac (104919605425983398526025) (3516038621816437100952649) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G037082E2LogH4 = N3.frac (3601881935346787154292124) (31644347596347933908573841) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G037082E2LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (3516038621816437100952649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (3516038621816437100952649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (104919605425983398526025 : Int) * (1 : Int) * (3516038621816437100952649 : Int) = (9538145947816672593275 : Int) * 3516038621816437100952649 * 11 := rfl
  have hBridge23 : ((q11EdgeS001G037082E2LogY ^ 2) * q11EdgeS001G037082E2LogH5) = N3.frac (9538145947816672593275) (3516038621816437100952649) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (3516038621816437100952649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (31644347596347933908573841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 3516038621816437100952649 + (9538145947816672593275 : Int) * 9) * (31644347596347933908573841 : Int) = (3601881935346787154292124 : Int) * 9 * 3516038621816437100952649 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS001G037082E2LogY ^ 2) * q11EdgeS001G037082E2LogH5)) = N3.frac (3601881935346787154292124) (31644347596347933908573841) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (31644347596347933908573841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (31644347596347933908573841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (3601881935346787154292124 : Int) * 31644347596347933908573841 = (3601881935346787154292124 : Int) * 31644347596347933908573841 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS001G037082E2LogY ^ 2) * q11EdgeS001G037082E2LogH5)) = q11EdgeS001G037082E2LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G037082E2LogY ^ 2) 4 1 q11EdgeS001G037082E2LogH5 q11EdgeS001G037082E2LogH4 q11EdgeS001G037082E2LogH5_exact hBridge32
theorem q11EdgeS001G037082E2LogH3_exact : hsum (q11EdgeS001G037082E2LogY ^ 2) 3 3 = q11EdgeS001G037082E2LogH3 := by
  have hBridge1 : q11EdgeS001G037082E2LogY = N3.frac (-323912959645) (1875110295907) := rfl
  have hInt2 : (1875110295907 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1875110295907 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3516038621816437100952649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-323912959645 : Int) * (-323912959645 : Int) * (3516038621816437100952649 : Int) = (104919605425983398526025 : Int) * 1875110295907 * 1875110295907 := rfl
  have hBridge6 : (q11EdgeS001G037082E2LogY * q11EdgeS001G037082E2LogY) = N3.frac (104919605425983398526025) (3516038621816437100952649) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G037082E2LogY ^ 2) = (q11EdgeS001G037082E2LogY * q11EdgeS001G037082E2LogY) := pow_two q11EdgeS001G037082E2LogY
  have hBridge8 : (q11EdgeS001G037082E2LogY ^ 2) = N3.frac (104919605425983398526025) (3516038621816437100952649) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G037082E2LogH3 = N3.frac (113908104531076410068292812281633676624927126744509) (778839238176604315124409392816539510403790427383663) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G037082E2LogH4 = N3.frac (3601881935346787154292124) (31644347596347933908573841) := rfl
  have hInt19 : (3516038621816437100952649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (31644347596347933908573841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (111262748310943473589201341830934215771970061054809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (104919605425983398526025 : Int) * (3601881935346787154292124 : Int) * (111262748310943473589201341830934215771970061054809 : Int) = (377908031447562354155924350099922978993866527100 : Int) * 3516038621816437100952649 * 31644347596347933908573841 := rfl
  have hBridge23 : ((q11EdgeS001G037082E2LogY ^ 2) * q11EdgeS001G037082E2LogH4) = N3.frac (377908031447562354155924350099922978993866527100) (111262748310943473589201341830934215771970061054809) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (111262748310943473589201341830934215771970061054809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (778839238176604315124409392816539510403790427383663 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 111262748310943473589201341830934215771970061054809 + (377908031447562354155924350099922978993866527100 : Int) * 7) * (778839238176604315124409392816539510403790427383663 : Int) = (113908104531076410068292812281633676624927126744509 : Int) * 7 * 111262748310943473589201341830934215771970061054809 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS001G037082E2LogY ^ 2) * q11EdgeS001G037082E2LogH4)) = N3.frac (113908104531076410068292812281633676624927126744509) (778839238176604315124409392816539510403790427383663) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (778839238176604315124409392816539510403790427383663 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (778839238176604315124409392816539510403790427383663 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (113908104531076410068292812281633676624927126744509 : Int) * 778839238176604315124409392816539510403790427383663 = (113908104531076410068292812281633676624927126744509 : Int) * 778839238176604315124409392816539510403790427383663 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS001G037082E2LogY ^ 2) * q11EdgeS001G037082E2LogH4)) = q11EdgeS001G037082E2LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G037082E2LogY ^ 2) 3 2 q11EdgeS001G037082E2LogH4 q11EdgeS001G037082E2LogH3 q11EdgeS001G037082E2LogH4_exact hBridge32
theorem q11EdgeS001G037082E2LogH2_exact : hsum (q11EdgeS001G037082E2LogY ^ 2) 2 4 = q11EdgeS001G037082E2LogH2 := by
  have hBridge1 : q11EdgeS001G037082E2LogY = N3.frac (-323912959645) (1875110295907) := rfl
  have hInt2 : (1875110295907 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1875110295907 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3516038621816437100952649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-323912959645 : Int) * (-323912959645 : Int) * (3516038621816437100952649 : Int) = (104919605425983398526025 : Int) * 1875110295907 * 1875110295907 := rfl
  have hBridge6 : (q11EdgeS001G037082E2LogY * q11EdgeS001G037082E2LogY) = N3.frac (104919605425983398526025) (3516038621816437100952649) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G037082E2LogY ^ 2) = (q11EdgeS001G037082E2LogY * q11EdgeS001G037082E2LogY) := pow_two q11EdgeS001G037082E2LogY
  have hBridge8 : (q11EdgeS001G037082E2LogY ^ 2) = N3.frac (104919605425983398526025) (3516038621816437100952649) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G037082E2LogH2 = N3.frac (2798184808526142683622699087922577788970334583198753145529136521490730906912) (13692144208075158201688771906277378771175041405189145630181309769769595866435) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G037082E2LogH3 = N3.frac (113908104531076410068292812281633676624927126744509) (778839238176604315124409392816539510403790427383663) := rfl
  have hInt19 : (3516038621816437100952649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (778839238176604315124409392816539510403790427383663 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (2738428841615031640337754381255475754235008281037829126036261953953919173287 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (104919605425983398526025 : Int) * (113908104531076410068292812281633676624927126744509 : Int) * (2738428841615031640337754381255475754235008281037829126036261953953919173287 : Int) = (11951193382222208656988941333420406947065260432184803898574913507362346725 : Int) * 3516038621816437100952649 * 778839238176604315124409392816539510403790427383663 := rfl
  have hBridge23 : ((q11EdgeS001G037082E2LogY ^ 2) * q11EdgeS001G037082E2LogH3) = N3.frac (11951193382222208656988941333420406947065260432184803898574913507362346725) (2738428841615031640337754381255475754235008281037829126036261953953919173287) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2738428841615031640337754381255475754235008281037829126036261953953919173287 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (13692144208075158201688771906277378771175041405189145630181309769769595866435 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 2738428841615031640337754381255475754235008281037829126036261953953919173287 + (11951193382222208656988941333420406947065260432184803898574913507362346725 : Int) * 5) * (13692144208075158201688771906277378771175041405189145630181309769769595866435 : Int) = (2798184808526142683622699087922577788970334583198753145529136521490730906912 : Int) * 5 * 2738428841615031640337754381255475754235008281037829126036261953953919173287 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS001G037082E2LogY ^ 2) * q11EdgeS001G037082E2LogH3)) = N3.frac (2798184808526142683622699087922577788970334583198753145529136521490730906912) (13692144208075158201688771906277378771175041405189145630181309769769595866435) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (13692144208075158201688771906277378771175041405189145630181309769769595866435 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (13692144208075158201688771906277378771175041405189145630181309769769595866435 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (2798184808526142683622699087922577788970334583198753145529136521490730906912 : Int) * 13692144208075158201688771906277378771175041405189145630181309769769595866435 = (2798184808526142683622699087922577788970334583198753145529136521490730906912 : Int) * 13692144208075158201688771906277378771175041405189145630181309769769595866435 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS001G037082E2LogY ^ 2) * q11EdgeS001G037082E2LogH3)) = q11EdgeS001G037082E2LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G037082E2LogY ^ 2) 2 3 q11EdgeS001G037082E2LogH3 q11EdgeS001G037082E2LogH2 q11EdgeS001G037082E2LogH3_exact hBridge32
theorem q11EdgeS001G037082E2LogH1_exact : hsum (q11EdgeS001G037082E2LogY ^ 2) 1 5 = q11EdgeS001G037082E2LogH1 := by
  have hBridge1 : q11EdgeS001G037082E2LogY = N3.frac (-323912959645) (1875110295907) := rfl
  have hInt2 : (1875110295907 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1875110295907 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3516038621816437100952649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-323912959645 : Int) * (-323912959645 : Int) * (3516038621816437100952649 : Int) = (104919605425983398526025 : Int) * 1875110295907 * 1875110295907 := rfl
  have hBridge6 : (q11EdgeS001G037082E2LogY * q11EdgeS001G037082E2LogY) = N3.frac (104919605425983398526025) (3516038621816437100952649) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G037082E2LogY ^ 2) = (q11EdgeS001G037082E2LogY * q11EdgeS001G037082E2LogY) := pow_two q11EdgeS001G037082E2LogY
  have hBridge8 : (q11EdgeS001G037082E2LogY ^ 2) = N3.frac (104919605425983398526025) (3516038621816437100952649) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G037082E2LogH1 = N3.frac (3268190745942074814788446582451729097051596247222093959110796096134369324679488130098792399194439381) (9628421570214498166177823135287528704300029783840419770384910282453890551205273734872082894212687263) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G037082E2LogH2 = N3.frac (2798184808526142683622699087922577788970334583198753145529136521490730906912) (13692144208075158201688771906277378771175041405189145630181309769769595866435) := rfl
  have hInt19 : (3516038621816437100952649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (13692144208075158201688771906277378771175041405189145630181309769769595866435 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (9628421570214498166177823135287528704300029783840419770384910282453890551205273734872082894212687263 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (104919605425983398526025 : Int) * (2798184808526142683622699087922577788970334583198753145529136521490730906912 : Int) * (9628421570214498166177823135287528704300029783840419770384910282453890551205273734872082894212687263 : Int) = (58716889203908759395838870689219528951586319275287368982492668649739140944396885141431434456876960 : Int) * 3516038621816437100952649 * 13692144208075158201688771906277378771175041405189145630181309769769595866435 := rfl
  have hBridge23 : ((q11EdgeS001G037082E2LogY ^ 2) * q11EdgeS001G037082E2LogH2) = N3.frac (58716889203908759395838870689219528951586319275287368982492668649739140944396885141431434456876960) (9628421570214498166177823135287528704300029783840419770384910282453890551205273734872082894212687263) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (9628421570214498166177823135287528704300029783840419770384910282453890551205273734872082894212687263 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (9628421570214498166177823135287528704300029783840419770384910282453890551205273734872082894212687263 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 9628421570214498166177823135287528704300029783840419770384910282453890551205273734872082894212687263 + (58716889203908759395838870689219528951586319275287368982492668649739140944396885141431434456876960 : Int) * 3) * (9628421570214498166177823135287528704300029783840419770384910282453890551205273734872082894212687263 : Int) = (3268190745942074814788446582451729097051596247222093959110796096134369324679488130098792399194439381 : Int) * 3 * 9628421570214498166177823135287528704300029783840419770384910282453890551205273734872082894212687263 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS001G037082E2LogY ^ 2) * q11EdgeS001G037082E2LogH2)) = N3.frac (3268190745942074814788446582451729097051596247222093959110796096134369324679488130098792399194439381) (9628421570214498166177823135287528704300029783840419770384910282453890551205273734872082894212687263) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (9628421570214498166177823135287528704300029783840419770384910282453890551205273734872082894212687263 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (9628421570214498166177823135287528704300029783840419770384910282453890551205273734872082894212687263 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (3268190745942074814788446582451729097051596247222093959110796096134369324679488130098792399194439381 : Int) * 9628421570214498166177823135287528704300029783840419770384910282453890551205273734872082894212687263 = (3268190745942074814788446582451729097051596247222093959110796096134369324679488130098792399194439381 : Int) * 9628421570214498166177823135287528704300029783840419770384910282453890551205273734872082894212687263 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS001G037082E2LogY ^ 2) * q11EdgeS001G037082E2LogH2)) = q11EdgeS001G037082E2LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G037082E2LogY ^ 2) 1 4 q11EdgeS001G037082E2LogH2 q11EdgeS001G037082E2LogH1 q11EdgeS001G037082E2LogH2_exact hBridge32
theorem q11EdgeS001G037082E2LogH0_exact : hsum (q11EdgeS001G037082E2LogY ^ 2) 0 6 = q11EdgeS001G037082E2LogH0 := by
  have hBridge1 : q11EdgeS001G037082E2LogY = N3.frac (-323912959645) (1875110295907) := rfl
  have hInt2 : (1875110295907 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1875110295907 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3516038621816437100952649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-323912959645 : Int) * (-323912959645 : Int) * (3516038621816437100952649 : Int) = (104919605425983398526025 : Int) * 1875110295907 * 1875110295907 := rfl
  have hBridge6 : (q11EdgeS001G037082E2LogY * q11EdgeS001G037082E2LogY) = N3.frac (104919605425983398526025) (3516038621816437100952649) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G037082E2LogY ^ 2) = (q11EdgeS001G037082E2LogY * q11EdgeS001G037082E2LogY) := pow_two q11EdgeS001G037082E2LogY
  have hBridge8 : (q11EdgeS001G037082E2LogY ^ 2) = N3.frac (104919605425983398526025) (3516038621816437100952649) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G037082E2LogH0 = N3.frac (34196799391525732243386541290473488711576215613096906387235387281353663929176168703895178671360711155857153919309131221800212) (33853902108004639399950779538571070332363188124947200392780314842389411918348970231700009523285550852265552392299479608409687) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G037082E2LogH1 = N3.frac (3268190745942074814788446582451729097051596247222093959110796096134369324679488130098792399194439381) (9628421570214498166177823135287528704300029783840419770384910282453890551205273734872082894212687263) := rfl
  have hInt19 : (3516038621816437100952649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (9628421570214498166177823135287528704300029783840419770384910282453890551205273734872082894212687263 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (33853902108004639399950779538571070332363188124947200392780314842389411918348970231700009523285550852265552392299479608409687 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (104919605425983398526025 : Int) * (3268190745942074814788446582451729097051596247222093959110796096134369324679488130098792399194439381 : Int) * (33853902108004639399950779538571070332363188124947200392780314842389411918348970231700009523285550852265552392299479608409687 : Int) = (342897283521092843435761751902418379213027488149705994455072438964252010827198472195169148075160303591601527009651613390525 : Int) * 3516038621816437100952649 * 9628421570214498166177823135287528704300029783840419770384910282453890551205273734872082894212687263 := rfl
  have hBridge23 : ((q11EdgeS001G037082E2LogY ^ 2) * q11EdgeS001G037082E2LogH1) = N3.frac (342897283521092843435761751902418379213027488149705994455072438964252010827198472195169148075160303591601527009651613390525) (33853902108004639399950779538571070332363188124947200392780314842389411918348970231700009523285550852265552392299479608409687) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (33853902108004639399950779538571070332363188124947200392780314842389411918348970231700009523285550852265552392299479608409687 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (33853902108004639399950779538571070332363188124947200392780314842389411918348970231700009523285550852265552392299479608409687 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 33853902108004639399950779538571070332363188124947200392780314842389411918348970231700009523285550852265552392299479608409687 + (342897283521092843435761751902418379213027488149705994455072438964252010827198472195169148075160303591601527009651613390525 : Int) * 1) * (33853902108004639399950779538571070332363188124947200392780314842389411918348970231700009523285550852265552392299479608409687 : Int) = (34196799391525732243386541290473488711576215613096906387235387281353663929176168703895178671360711155857153919309131221800212 : Int) * 1 * 33853902108004639399950779538571070332363188124947200392780314842389411918348970231700009523285550852265552392299479608409687 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS001G037082E2LogY ^ 2) * q11EdgeS001G037082E2LogH1)) = N3.frac (34196799391525732243386541290473488711576215613096906387235387281353663929176168703895178671360711155857153919309131221800212) (33853902108004639399950779538571070332363188124947200392780314842389411918348970231700009523285550852265552392299479608409687) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (33853902108004639399950779538571070332363188124947200392780314842389411918348970231700009523285550852265552392299479608409687 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (33853902108004639399950779538571070332363188124947200392780314842389411918348970231700009523285550852265552392299479608409687 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (34196799391525732243386541290473488711576215613096906387235387281353663929176168703895178671360711155857153919309131221800212 : Int) * 33853902108004639399950779538571070332363188124947200392780314842389411918348970231700009523285550852265552392299479608409687 = (34196799391525732243386541290473488711576215613096906387235387281353663929176168703895178671360711155857153919309131221800212 : Int) * 33853902108004639399950779538571070332363188124947200392780314842389411918348970231700009523285550852265552392299479608409687 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS001G037082E2LogY ^ 2) * q11EdgeS001G037082E2LogH1)) = q11EdgeS001G037082E2LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G037082E2LogY ^ 2) 0 5 q11EdgeS001G037082E2LogH1 q11EdgeS001G037082E2LogH0 q11EdgeS001G037082E2LogH1_exact hBridge32
theorem q11EdgeS001G037082E2LogP0_exact : (q11EdgeS001G037082E2LogY ^ 2) ^ (0 : Nat) = q11EdgeS001G037082E2LogP0 := by
  have hBridge1 : q11EdgeS001G037082E2LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS001G037082E2LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS001G037082E2LogP1_exact : (q11EdgeS001G037082E2LogY ^ 2) ^ (1 : Nat) = q11EdgeS001G037082E2LogP1 := by
  have hBridge1 : q11EdgeS001G037082E2LogP1 = N3.frac (104919605425983398526025) (3516038621816437100952649) := rfl
  have hBridge2 : q11EdgeS001G037082E2LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS001G037082E2LogY = N3.frac (-323912959645) (1875110295907) := rfl
  have hInt4 : (1875110295907 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1875110295907 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3516038621816437100952649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-323912959645 : Int) * (-323912959645 : Int) * (3516038621816437100952649 : Int) = (104919605425983398526025 : Int) * 1875110295907 * 1875110295907 := rfl
  have hBridge8 : (q11EdgeS001G037082E2LogY * q11EdgeS001G037082E2LogY) = N3.frac (104919605425983398526025) (3516038621816437100952649) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G037082E2LogY ^ 2) = (q11EdgeS001G037082E2LogY * q11EdgeS001G037082E2LogY) := pow_two q11EdgeS001G037082E2LogY
  have hBridge10 : (q11EdgeS001G037082E2LogY ^ 2) = N3.frac (104919605425983398526025) (3516038621816437100952649) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3516038621816437100952649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (3516038621816437100952649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (104919605425983398526025 : Int) * (3516038621816437100952649 : Int) = (104919605425983398526025 : Int) * 1 * 3516038621816437100952649 := rfl
  have hBridge15 : (q11EdgeS001G037082E2LogP0 * (q11EdgeS001G037082E2LogY ^ 2)) = N3.frac (104919605425983398526025) (3516038621816437100952649) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (3516038621816437100952649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (3516038621816437100952649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (104919605425983398526025 : Int) * 3516038621816437100952649 = (104919605425983398526025 : Int) * 3516038621816437100952649 := rfl
  have hBridge19 : (q11EdgeS001G037082E2LogP0 * (q11EdgeS001G037082E2LogY ^ 2)) = q11EdgeS001G037082E2LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G037082E2LogY ^ 2) 0 q11EdgeS001G037082E2LogP0 q11EdgeS001G037082E2LogP1 q11EdgeS001G037082E2LogP0_exact hBridge19
theorem q11EdgeS001G037082E2LogP2_exact : (q11EdgeS001G037082E2LogY ^ 2) ^ (2 : Nat) = q11EdgeS001G037082E2LogP2 := by
  have hBridge1 : q11EdgeS001G037082E2LogP2 = N3.frac (11008123602744045001278106260032238142602300625) (12362527590104830398800149092326023974663340117201) := rfl
  have hBridge2 : q11EdgeS001G037082E2LogP1 = N3.frac (104919605425983398526025) (3516038621816437100952649) := rfl
  have hBridge3 : q11EdgeS001G037082E2LogY = N3.frac (-323912959645) (1875110295907) := rfl
  have hInt4 : (1875110295907 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1875110295907 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3516038621816437100952649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-323912959645 : Int) * (-323912959645 : Int) * (3516038621816437100952649 : Int) = (104919605425983398526025 : Int) * 1875110295907 * 1875110295907 := rfl
  have hBridge8 : (q11EdgeS001G037082E2LogY * q11EdgeS001G037082E2LogY) = N3.frac (104919605425983398526025) (3516038621816437100952649) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G037082E2LogY ^ 2) = (q11EdgeS001G037082E2LogY * q11EdgeS001G037082E2LogY) := pow_two q11EdgeS001G037082E2LogY
  have hBridge10 : (q11EdgeS001G037082E2LogY ^ 2) = N3.frac (104919605425983398526025) (3516038621816437100952649) := hBridge9.trans hBridge8
  have hInt11 : (3516038621816437100952649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3516038621816437100952649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (12362527590104830398800149092326023974663340117201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (104919605425983398526025 : Int) * (104919605425983398526025 : Int) * (12362527590104830398800149092326023974663340117201 : Int) = (11008123602744045001278106260032238142602300625 : Int) * 3516038621816437100952649 * 3516038621816437100952649 := rfl
  have hBridge15 : (q11EdgeS001G037082E2LogP1 * (q11EdgeS001G037082E2LogY ^ 2)) = N3.frac (11008123602744045001278106260032238142602300625) (12362527590104830398800149092326023974663340117201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (12362527590104830398800149092326023974663340117201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (12362527590104830398800149092326023974663340117201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (11008123602744045001278106260032238142602300625 : Int) * 12362527590104830398800149092326023974663340117201 = (11008123602744045001278106260032238142602300625 : Int) * 12362527590104830398800149092326023974663340117201 := rfl
  have hBridge19 : (q11EdgeS001G037082E2LogP1 * (q11EdgeS001G037082E2LogY ^ 2)) = q11EdgeS001G037082E2LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G037082E2LogY ^ 2) 1 q11EdgeS001G037082E2LogP1 q11EdgeS001G037082E2LogP2 q11EdgeS001G037082E2LogP1_exact hBridge19
theorem q11EdgeS001G037082E2LogP3_exact : (q11EdgeS001G037082E2LogY ^ 2) ^ (3 : Nat) = q11EdgeS001G037082E2LogP3 := by
  have hBridge1 : q11EdgeS001G037082E2LogP3 = N3.frac (1154967984880360021327782035993408032638687292630647776817398936265625) (43467124470079867306948482242150408797381083825997287714861300856411415449) := rfl
  have hBridge2 : q11EdgeS001G037082E2LogP2 = N3.frac (11008123602744045001278106260032238142602300625) (12362527590104830398800149092326023974663340117201) := rfl
  have hBridge3 : q11EdgeS001G037082E2LogY = N3.frac (-323912959645) (1875110295907) := rfl
  have hInt4 : (1875110295907 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1875110295907 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3516038621816437100952649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-323912959645 : Int) * (-323912959645 : Int) * (3516038621816437100952649 : Int) = (104919605425983398526025 : Int) * 1875110295907 * 1875110295907 := rfl
  have hBridge8 : (q11EdgeS001G037082E2LogY * q11EdgeS001G037082E2LogY) = N3.frac (104919605425983398526025) (3516038621816437100952649) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G037082E2LogY ^ 2) = (q11EdgeS001G037082E2LogY * q11EdgeS001G037082E2LogY) := pow_two q11EdgeS001G037082E2LogY
  have hBridge10 : (q11EdgeS001G037082E2LogY ^ 2) = N3.frac (104919605425983398526025) (3516038621816437100952649) := hBridge9.trans hBridge8
  have hInt11 : (12362527590104830398800149092326023974663340117201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3516038621816437100952649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (43467124470079867306948482242150408797381083825997287714861300856411415449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11008123602744045001278106260032238142602300625 : Int) * (104919605425983398526025 : Int) * (43467124470079867306948482242150408797381083825997287714861300856411415449 : Int) = (1154967984880360021327782035993408032638687292630647776817398936265625 : Int) * 12362527590104830398800149092326023974663340117201 * 3516038621816437100952649 := rfl
  have hBridge15 : (q11EdgeS001G037082E2LogP2 * (q11EdgeS001G037082E2LogY ^ 2)) = N3.frac (1154967984880360021327782035993408032638687292630647776817398936265625) (43467124470079867306948482242150408797381083825997287714861300856411415449) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (43467124470079867306948482242150408797381083825997287714861300856411415449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (43467124470079867306948482242150408797381083825997287714861300856411415449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1154967984880360021327782035993408032638687292630647776817398936265625 : Int) * 43467124470079867306948482242150408797381083825997287714861300856411415449 = (1154967984880360021327782035993408032638687292630647776817398936265625 : Int) * 43467124470079867306948482242150408797381083825997287714861300856411415449 := rfl
  have hBridge19 : (q11EdgeS001G037082E2LogP2 * (q11EdgeS001G037082E2LogY ^ 2)) = q11EdgeS001G037082E2LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G037082E2LogY ^ 2) 2 q11EdgeS001G037082E2LogP2 q11EdgeS001G037082E2LogP3 q11EdgeS001G037082E2LogP2_exact hBridge19
theorem q11EdgeS001G037082E2LogP4_exact : (q11EdgeS001G037082E2LogY ^ 2) ^ (4 : Nat) = q11EdgeS001G037082E2LogP4 := by
  have hBridge1 : q11EdgeS001G037082E2LogP4 = N3.frac (121178785253290533083592886337776597103054983288682355180798835536267271270513643542875390625) (152832088416103145494886081512500455623809996568895551910871591784982389701671011664636236416074401) := rfl
  have hBridge2 : q11EdgeS001G037082E2LogP3 = N3.frac (1154967984880360021327782035993408032638687292630647776817398936265625) (43467124470079867306948482242150408797381083825997287714861300856411415449) := rfl
  have hBridge3 : q11EdgeS001G037082E2LogY = N3.frac (-323912959645) (1875110295907) := rfl
  have hInt4 : (1875110295907 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1875110295907 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3516038621816437100952649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-323912959645 : Int) * (-323912959645 : Int) * (3516038621816437100952649 : Int) = (104919605425983398526025 : Int) * 1875110295907 * 1875110295907 := rfl
  have hBridge8 : (q11EdgeS001G037082E2LogY * q11EdgeS001G037082E2LogY) = N3.frac (104919605425983398526025) (3516038621816437100952649) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G037082E2LogY ^ 2) = (q11EdgeS001G037082E2LogY * q11EdgeS001G037082E2LogY) := pow_two q11EdgeS001G037082E2LogY
  have hBridge10 : (q11EdgeS001G037082E2LogY ^ 2) = N3.frac (104919605425983398526025) (3516038621816437100952649) := hBridge9.trans hBridge8
  have hInt11 : (43467124470079867306948482242150408797381083825997287714861300856411415449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3516038621816437100952649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (152832088416103145494886081512500455623809996568895551910871591784982389701671011664636236416074401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1154967984880360021327782035993408032638687292630647776817398936265625 : Int) * (104919605425983398526025 : Int) * (152832088416103145494886081512500455623809996568895551910871591784982389701671011664636236416074401 : Int) = (121178785253290533083592886337776597103054983288682355180798835536267271270513643542875390625 : Int) * 43467124470079867306948482242150408797381083825997287714861300856411415449 * 3516038621816437100952649 := rfl
  have hBridge15 : (q11EdgeS001G037082E2LogP3 * (q11EdgeS001G037082E2LogY ^ 2)) = N3.frac (121178785253290533083592886337776597103054983288682355180798835536267271270513643542875390625) (152832088416103145494886081512500455623809996568895551910871591784982389701671011664636236416074401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (152832088416103145494886081512500455623809996568895551910871591784982389701671011664636236416074401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (152832088416103145494886081512500455623809996568895551910871591784982389701671011664636236416074401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (121178785253290533083592886337776597103054983288682355180798835536267271270513643542875390625 : Int) * 152832088416103145494886081512500455623809996568895551910871591784982389701671011664636236416074401 = (121178785253290533083592886337776597103054983288682355180798835536267271270513643542875390625 : Int) * 152832088416103145494886081512500455623809996568895551910871591784982389701671011664636236416074401 := rfl
  have hBridge19 : (q11EdgeS001G037082E2LogP3 * (q11EdgeS001G037082E2LogY ^ 2)) = q11EdgeS001G037082E2LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G037082E2LogY ^ 2) 3 q11EdgeS001G037082E2LogP3 q11EdgeS001G037082E2LogP4 q11EdgeS001G037082E2LogP3_exact hBridge19
theorem q11EdgeS001G037082E2LogP5_exact : (q11EdgeS001G037082E2LogY ^ 2) ^ (5 : Nat) = q11EdgeS001G037082E2LogP5 := by
  have hBridge1 : q11EdgeS001G037082E2LogP5 = N3.frac (12714030334775218452822060092411885582387471774595406129319739595913853476292131542595457000422460058655871103515625) (537363525523883165078583802199540798926399811507098418933020870514117649497602702090476341639453188131199244322213962038249) := rfl
  have hBridge2 : q11EdgeS001G037082E2LogP4 = N3.frac (121178785253290533083592886337776597103054983288682355180798835536267271270513643542875390625) (152832088416103145494886081512500455623809996568895551910871591784982389701671011664636236416074401) := rfl
  have hBridge3 : q11EdgeS001G037082E2LogY = N3.frac (-323912959645) (1875110295907) := rfl
  have hInt4 : (1875110295907 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1875110295907 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3516038621816437100952649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-323912959645 : Int) * (-323912959645 : Int) * (3516038621816437100952649 : Int) = (104919605425983398526025 : Int) * 1875110295907 * 1875110295907 := rfl
  have hBridge8 : (q11EdgeS001G037082E2LogY * q11EdgeS001G037082E2LogY) = N3.frac (104919605425983398526025) (3516038621816437100952649) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G037082E2LogY ^ 2) = (q11EdgeS001G037082E2LogY * q11EdgeS001G037082E2LogY) := pow_two q11EdgeS001G037082E2LogY
  have hBridge10 : (q11EdgeS001G037082E2LogY ^ 2) = N3.frac (104919605425983398526025) (3516038621816437100952649) := hBridge9.trans hBridge8
  have hInt11 : (152832088416103145494886081512500455623809996568895551910871591784982389701671011664636236416074401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3516038621816437100952649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (537363525523883165078583802199540798926399811507098418933020870514117649497602702090476341639453188131199244322213962038249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (121178785253290533083592886337776597103054983288682355180798835536267271270513643542875390625 : Int) * (104919605425983398526025 : Int) * (537363525523883165078583802199540798926399811507098418933020870514117649497602702090476341639453188131199244322213962038249 : Int) = (12714030334775218452822060092411885582387471774595406129319739595913853476292131542595457000422460058655871103515625 : Int) * 152832088416103145494886081512500455623809996568895551910871591784982389701671011664636236416074401 * 3516038621816437100952649 := rfl
  have hBridge15 : (q11EdgeS001G037082E2LogP4 * (q11EdgeS001G037082E2LogY ^ 2)) = N3.frac (12714030334775218452822060092411885582387471774595406129319739595913853476292131542595457000422460058655871103515625) (537363525523883165078583802199540798926399811507098418933020870514117649497602702090476341639453188131199244322213962038249) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (537363525523883165078583802199540798926399811507098418933020870514117649497602702090476341639453188131199244322213962038249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (537363525523883165078583802199540798926399811507098418933020870514117649497602702090476341639453188131199244322213962038249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (12714030334775218452822060092411885582387471774595406129319739595913853476292131542595457000422460058655871103515625 : Int) * 537363525523883165078583802199540798926399811507098418933020870514117649497602702090476341639453188131199244322213962038249 = (12714030334775218452822060092411885582387471774595406129319739595913853476292131542595457000422460058655871103515625 : Int) * 537363525523883165078583802199540798926399811507098418933020870514117649497602702090476341639453188131199244322213962038249 := rfl
  have hBridge19 : (q11EdgeS001G037082E2LogP4 * (q11EdgeS001G037082E2LogY ^ 2)) = q11EdgeS001G037082E2LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G037082E2LogY ^ 2) 4 q11EdgeS001G037082E2LogP4 q11EdgeS001G037082E2LogP5 q11EdgeS001G037082E2LogP4_exact hBridge19
theorem q11EdgeS001G037082E2LogP6_exact : (q11EdgeS001G037082E2LogY ^ 2) ^ (6 : Nat) = q11EdgeS001G037082E2LogP6 := by
  have hBridge1 : q11EdgeS001G037082E2LogP6 = N3.frac (1333951046098599534829324609757696666780821691622785338549417015495339731478393546102775433323172349579073067064505324008175280820556640625) (1889390909697415985244433125780992202394131565534821574720376909527364236831457469553115125214262025321389960972993429528530024864959911359675871601) := rfl
  have hBridge2 : q11EdgeS001G037082E2LogP5 = N3.frac (12714030334775218452822060092411885582387471774595406129319739595913853476292131542595457000422460058655871103515625) (537363525523883165078583802199540798926399811507098418933020870514117649497602702090476341639453188131199244322213962038249) := rfl
  have hBridge3 : q11EdgeS001G037082E2LogY = N3.frac (-323912959645) (1875110295907) := rfl
  have hInt4 : (1875110295907 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1875110295907 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3516038621816437100952649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-323912959645 : Int) * (-323912959645 : Int) * (3516038621816437100952649 : Int) = (104919605425983398526025 : Int) * 1875110295907 * 1875110295907 := rfl
  have hBridge8 : (q11EdgeS001G037082E2LogY * q11EdgeS001G037082E2LogY) = N3.frac (104919605425983398526025) (3516038621816437100952649) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G037082E2LogY ^ 2) = (q11EdgeS001G037082E2LogY * q11EdgeS001G037082E2LogY) := pow_two q11EdgeS001G037082E2LogY
  have hBridge10 : (q11EdgeS001G037082E2LogY ^ 2) = N3.frac (104919605425983398526025) (3516038621816437100952649) := hBridge9.trans hBridge8
  have hInt11 : (537363525523883165078583802199540798926399811507098418933020870514117649497602702090476341639453188131199244322213962038249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3516038621816437100952649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1889390909697415985244433125780992202394131565534821574720376909527364236831457469553115125214262025321389960972993429528530024864959911359675871601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (12714030334775218452822060092411885582387471774595406129319739595913853476292131542595457000422460058655871103515625 : Int) * (104919605425983398526025 : Int) * (1889390909697415985244433125780992202394131565534821574720376909527364236831457469553115125214262025321389960972993429528530024864959911359675871601 : Int) = (1333951046098599534829324609757696666780821691622785338549417015495339731478393546102775433323172349579073067064505324008175280820556640625 : Int) * 537363525523883165078583802199540798926399811507098418933020870514117649497602702090476341639453188131199244322213962038249 * 3516038621816437100952649 := rfl
  have hBridge15 : (q11EdgeS001G037082E2LogP5 * (q11EdgeS001G037082E2LogY ^ 2)) = N3.frac (1333951046098599534829324609757696666780821691622785338549417015495339731478393546102775433323172349579073067064505324008175280820556640625) (1889390909697415985244433125780992202394131565534821574720376909527364236831457469553115125214262025321389960972993429528530024864959911359675871601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1889390909697415985244433125780992202394131565534821574720376909527364236831457469553115125214262025321389960972993429528530024864959911359675871601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1889390909697415985244433125780992202394131565534821574720376909527364236831457469553115125214262025321389960972993429528530024864959911359675871601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1333951046098599534829324609757696666780821691622785338549417015495339731478393546102775433323172349579073067064505324008175280820556640625 : Int) * 1889390909697415985244433125780992202394131565534821574720376909527364236831457469553115125214262025321389960972993429528530024864959911359675871601 = (1333951046098599534829324609757696666780821691622785338549417015495339731478393546102775433323172349579073067064505324008175280820556640625 : Int) * 1889390909697415985244433125780992202394131565534821574720376909527364236831457469553115125214262025321389960972993429528530024864959911359675871601 := rfl
  have hBridge19 : (q11EdgeS001G037082E2LogP5 * (q11EdgeS001G037082E2LogY ^ 2)) = q11EdgeS001G037082E2LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G037082E2LogY ^ 2) 5 q11EdgeS001G037082E2LogP5 q11EdgeS001G037082E2LogP6 q11EdgeS001G037082E2LogP5_exact hBridge19
def q11EdgeS001G037082E2LogPositive : QI := ⟨((-238495141487 : Rat) / 137438953472), ((-1907961131341 : Rat) / 1099511627776)⟩
theorem q11EdgeS001G037082E2LogPositive_exact : logPos q11EdgeS001G037082E2LogArgument q11EdgeS001G037082E2LogK = q11EdgeS001G037082E2LogPositive := by
  refine q11LogPos082_exact q11EdgeS001G037082E2LogArgument q11EdgeS001G037082E2LogK q11EdgeS001G037082E2LogDown q11EdgeS001G037082E2LogUp q11EdgeS001G037082E2LogY q11EdgeS001G037082E2LogH0 q11EdgeS001G037082E2LogP6 q11EdgeS001G037082E2LogPositive
    q11EdgeS001G037082E2LogDown_exact q11EdgeS001G037082E2LogUp_exact q11EdgeS001G037082E2LogY_exact q11EdgeS001G037082E2LogH0_exact q11EdgeS001G037082E2LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G037082E2LogDown = N3.frac (775598668131) (1099511627776) := rfl
  have hBridge5 : q11EdgeS001G037082E2LogUp = N3.frac (193899667033) (274877906944) := rfl
  have hBridge6 : q11EdgeS001G037082E2LogY = N3.frac (-323912959645) (1875110295907) := rfl
  have hBridge7 : q11EdgeS001G037082E2LogH0 = N3.frac (34196799391525732243386541290473488711576215613096906387235387281353663929176168703895178671360711155857153919309131221800212) (33853902108004639399950779538571070332363188124947200392780314842389411918348970231700009523285550852265552392299479608409687) := rfl
  have hBridge8 : q11EdgeS001G037082E2LogP6 = N3.frac (1333951046098599534829324609757696666780821691622785338549417015495339731478393546102775433323172349579073067064505324008175280820556640625) (1889390909697415985244433125780992202394131565534821574720376909527364236831457469553115125214262025321389960972993429528530024864959911359675871601) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt11 : (0 : Int) * 1099511627776 < (775598668131 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 775598668130 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS001G037082E2LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1875110295907 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1875110295906 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-323912959645 : Int) * 1 < (0 : Int) * 1875110295907 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 323912959644 rfl
  have hBridge16 : q11EdgeS001G037082E2LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS001G037082E2LogY) = N3.frac (323912959645) (1875110295907) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-323912959645) (1875110295907))
  have hInt18 : (1875110295907 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (33853902108004639399950779538571070332363188124947200392780314842389411918348970231700009523285550852265552392299479608409687 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (63479800399347190458570537141805320610867246523563653417257522790557434249139050094051739208862687265449155987667488956687200676255251109 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-323912959645 : Int) * (34196799391525732243386541290473488711576215613096906387235387281353663929176168703895178671360711155857153919309131221800212 : Int) * (63479800399347190458570537141805320610867246523563653417257522790557434249139050094051739208862687265449155987667488956687200676255251109 : Int) = (-11076786501295435063131140067157265371975149772226877172082918743581055605264132471480510963286526749865659602849732207726981613808444740 : Int) * 1875110295907 * 33853902108004639399950779538571070332363188124947200392780314842389411918348970231700009523285550852265552392299479608409687 := rfl
  have hBridge22 : (q11EdgeS001G037082E2LogY * q11EdgeS001G037082E2LogH0) = N3.frac (-11076786501295435063131140067157265371975149772226877172082918743581055605264132471480510963286526749865659602849732207726981613808444740) (63479800399347190458570537141805320610867246523563653417257522790557434249139050094051739208862687265449155987667488956687200676255251109) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (63479800399347190458570537141805320610867246523563653417257522790557434249139050094051739208862687265449155987667488956687200676255251109 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (63479800399347190458570537141805320610867246523563653417257522790557434249139050094051739208862687265449155987667488956687200676255251109 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-11076786501295435063131140067157265371975149772226877172082918743581055605264132471480510963286526749865659602849732207726981613808444740 : Int) * (63479800399347190458570537141805320610867246523563653417257522790557434249139050094051739208862687265449155987667488956687200676255251109 : Int) = (-22153573002590870126262280134314530743950299544453754344165837487162111210528264942961021926573053499731319205699464415453963227616889480 : Int) * 1 * 63479800399347190458570537141805320610867246523563653417257522790557434249139050094051739208862687265449155987667488956687200676255251109 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS001G037082E2LogY * q11EdgeS001G037082E2LogH0)) = N3.frac (-22153573002590870126262280134314530743950299544453754344165837487162111210528264942961021926573053499731319205699464415453963227616889480) (63479800399347190458570537141805320610867246523563653417257522790557434249139050094051739208862687265449155987667488956687200676255251109) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (1875110295907 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1889390909697415985244433125780992202394131565534821574720376909527364236831457469553115125214262025321389960972993429528530024864959911359675871601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (3542816347766717603924960944207669239107319673690288445686373657606426121638803443819827145494152223077024656496608891278808686423269047105334314305359247837107 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (323912959645 : Int) * (1333951046098599534829324609757696666780821691622785338549417015495339731478393546102775433323172349579073067064505324008175280820556640625 : Int) * (3542816347766717603924960944207669239107319673690288445686373657606426121638803443819827145494152223077024656496608891278808686423269047105334314305359247837107 : Int) = (432084031363341205816186794283050173655127308658551901928054976578418318127926024888216745956506113512586127108571491627347729386515505621202392578125 : Int) * 1875110295907 * 1889390909697415985244433125780992202394131565534821574720376909527364236831457469553115125214262025321389960972993429528530024864959911359675871601 := rfl
  have hBridge32 : ((-q11EdgeS001G037082E2LogY) * q11EdgeS001G037082E2LogP6) = N3.frac (432084031363341205816186794283050173655127308658551901928054976578418318127926024888216745956506113512586127108571491627347729386515505621202392578125) (3542816347766717603924960944207669239107319673690288445686373657606426121638803443819827145494152223077024656496608891278808686423269047105334314305359247837107) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (1875110295907 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1875110295907 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (3516038621816437100952649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-323912959645 : Int) * (-323912959645 : Int) * (3516038621816437100952649 : Int) = (104919605425983398526025 : Int) * 1875110295907 * 1875110295907 := rfl
  have hBridge37 : (q11EdgeS001G037082E2LogY * q11EdgeS001G037082E2LogY) = N3.frac (104919605425983398526025) (3516038621816437100952649) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS001G037082E2LogY ^ 2) = (q11EdgeS001G037082E2LogY * q11EdgeS001G037082E2LogY) := pow_two q11EdgeS001G037082E2LogY
  have hBridge39 : (q11EdgeS001G037082E2LogY ^ 2) = N3.frac (104919605425983398526025) (3516038621816437100952649) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (3516038621816437100952649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (3516038621816437100952649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 3516038621816437100952649 - (104919605425983398526025 : Int) * 1) * (3516038621816437100952649 : Int) = (3411119016390453702426624 : Int) * 1 * 3516038621816437100952649 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS001G037082E2LogY ^ 2)) = N3.frac (3411119016390453702426624) (3516038621816437100952649) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (3542816347766717603924960944207669239107319673690288445686373657606426121638803443819827145494152223077024656496608891278808686423269047105334314305359247837107 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (3516038621816437100952649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (3437097687283865372295744677542308846715072763515610177682590562701679678473245867511002910385951684523783689069643615955887757505518042801325005361196440748032 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (3411119016390453702426624 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (432084031363341205816186794283050173655127308658551901928054976578418318127926024888216745956506113512586127108571491627347729386515505621202392578125 : Int) * 3516038621816437100952649 * (3437097687283865372295744677542308846715072763515610177682590562701679678473245867511002910385951684523783689069643615955887757505518042801325005361196440748032 : Int) = (432084031363341205816186794283050173655127308658551901928054976578418318127926024888216745956506113512586127108571491627347729386515505621202392578125 : Int) * 3542816347766717603924960944207669239107319673690288445686373657606426121638803443819827145494152223077024656496608891278808686423269047105334314305359247837107 * (3411119016390453702426624 : Int) := rfl
  have hBridge50 : (((-q11EdgeS001G037082E2LogY) * q11EdgeS001G037082E2LogP6) / ((1 : Rat) - (q11EdgeS001G037082E2LogY ^ 2))) = N3.frac (432084031363341205816186794283050173655127308658551901928054976578418318127926024888216745956506113512586127108571491627347729386515505621202392578125) (3437097687283865372295744677542308846715072763515610177682590562701679678473245867511002910385951684523783689069643615955887757505518042801325005361196440748032) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (3437097687283865372295744677542308846715072763515610177682590562701679678473245867511002910385951684523783689069643615955887757505518042801325005361196440748032 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (1718548843641932686147872338771154423357536381757805088841295281350839839236622933755501455192975842261891844534821807977943878752759021400662502680598220374016 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (432084031363341205816186794283050173655127308658551901928054976578418318127926024888216745956506113512586127108571491627347729386515505621202392578125 : Int) * (1718548843641932686147872338771154423357536381757805088841295281350839839236622933755501455192975842261891844534821807977943878752759021400662502680598220374016 : Int) = (432084031363341205816186794283050173655127308658551901928054976578418318127926024888216745956506113512586127108571491627347729386515505621202392578125 : Int) * 1 * 3437097687283865372295744677542308846715072763515610177682590562701679678473245867511002910385951684523783689069643615955887757505518042801325005361196440748032 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS001G037082E2LogY) * q11EdgeS001G037082E2LogP6) / ((1 : Rat) - (q11EdgeS001G037082E2LogY ^ 2)))) = N3.frac (432084031363341205816186794283050173655127308658551901928054976578418318127926024888216745956506113512586127108571491627347729386515505621202392578125) (1718548843641932686147872338771154423357536381757805088841295281350839839236622933755501455192975842261891844534821807977943878752759021400662502680598220374016) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (-2 : Rat) = N3.frac (-2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (-2 : Int)
  have hBridge61 : (q11EdgeS001G037082E2LogK : Rat) = (-2 : Rat) := by simp only [q11EdgeS001G037082E2LogK, Int.cast_ofNat, Int.cast_neg]
  have hBridge62 : (q11EdgeS001G037082E2LogK : Rat) = N3.frac (-2) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (-2 : Int) * 1 < (0 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1 rfl
  have hBridge66 : (q11EdgeS001G037082E2LogK : Rat) < (0 : Rat) := by simpa only [hBridge62, hBridge1] using N3.lt hInt63 hInt64 hInt65
  have hInt67 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((193899667033 : Int) * 1099511627776 - (775598668131 : Int) * 274877906944) * (1099511627776 : Int) = (1 : Int) * 274877906944 * 1099511627776 := rfl
  have hBridge71 : (q11EdgeS001G037082E2LogUp - q11EdgeS001G037082E2LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (775598668131 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (775598668131 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 1099511627776 * (775598668131 : Int) = (1 : Int) * 1099511627776 * (775598668131 : Int) := rfl
  have hBridge77 : ((q11EdgeS001G037082E2LogUp - q11EdgeS001G037082E2LogDown) / q11EdgeS001G037082E2LogDown) = N3.frac (1) (775598668131) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (63479800399347190458570537141805320610867246523563653417257522790557434249139050094051739208862687265449155987667488956687200676255251109 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (1718548843641932686147872338771154423357536381757805088841295281350839839236622933755501455192975842261891844534821807977943878752759021400662502680598220374016 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (5155646530925798058443617016313463270072609145273415266523885844052519517709868801266504365578927526785675533604465423933831636258277064201987508041794661122048 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-22153573002590870126262280134314530743950299544453754344165837487162111210528264942961021926573053499731319205699464415453963227616889480 : Int) * 1718548843641932686147872338771154423357536381757805088841295281350839839236622933755501455192975842261891844534821807977943878752759021400662502680598220374016 - (432084031363341205816186794283050173655127308658551901928054976578418318127926024888216745956506113512586127108571491627347729386515505621202392578125 : Int) * 63479800399347190458570537141805320610867246523563653417257522790557434249139050094051739208862687265449155987667488956687200676255251109) * (5155646530925798058443617016313463270072609145273415266523885844052519517709868801266504365578927526785675533604465423933831636258277064201987508041794661122048 : Int) = (-1799249385823201593054778177699440669133821437545675966481004073745010293236635287736873507908046877442810668255470538803066092585193243577924288844790101960935 : Int) * 63479800399347190458570537141805320610867246523563653417257522790557434249139050094051739208862687265449155987667488956687200676255251109 * 1718548843641932686147872338771154423357536381757805088841295281350839839236622933755501455192975842261891844534821807977943878752759021400662502680598220374016 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS001G037082E2LogY * q11EdgeS001G037082E2LogH0)) - ((2 : Rat) * (((-q11EdgeS001G037082E2LogY) * q11EdgeS001G037082E2LogP6) / ((1 : Rat) - (q11EdgeS001G037082E2LogY ^ 2))))) = N3.frac (-1799249385823201593054778177699440669133821437545675966481004073745010293236635287736873507908046877442810668255470538803066092585193243577924288844790101960935) (5155646530925798058443617016313463270072609145273415266523885844052519517709868801266504365578927526785675533604465423933831636258277064201987508041794661122048) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (-2 : Int) * (693147180559945309418 : Int) * (250000000000000000000 : Int) = (-346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS001G037082E2LogK : Rat) * L2.hi) = N3.frac (-346573590279972654709) (250000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (5155646530925798058443617016313463270072609145273415266523885844052519517709868801266504365578927526785675533604465423933831636258277064201987508041794661122048 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (2458403840506457356664474971920711169277481625210483201276724741007098921637472534783603842534507525818670050432427131621280496720446140385621789952180224000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-1799249385823201593054778177699440669133821437545675966481004073745010293236635287736873507908046877442810668255470538803066092585193243577924288844790101960935 : Int) * 250000000000000000000 + (-346573590279972654709 : Int) * 5155646530925798058443617016313463270072609145273415266523885844052519517709868801266504365578927526785675533604465423933831636258277064201987508041794661122048) * (2458403840506457356664474971920711169277481625210483201276724741007098921637472534783603842534507525818670050432427131621280496720446140385621789952180224000000000000000000000 : Int) = (-4266020345484238245006696426907735990484285628796864825608426032965422647904940984747725772943595560646639973952549250643804168883246439764220156187960518758110219786306021139 : Int) * 5155646530925798058443617016313463270072609145273415266523885844052519517709868801266504365578927526785675533604465423933831636258277064201987508041794661122048 * 250000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS001G037082E2LogY * q11EdgeS001G037082E2LogH0)) - ((2 : Rat) * (((-q11EdgeS001G037082E2LogY) * q11EdgeS001G037082E2LogP6) / ((1 : Rat) - (q11EdgeS001G037082E2LogY ^ 2))))) + ((q11EdgeS001G037082E2LogK : Rat) * L2.hi)) = N3.frac (-4266020345484238245006696426907735990484285628796864825608426032965422647904940984747725772943595560646639973952549250643804168883246439764220156187960518758110219786306021139) (2458403840506457356664474971920711169277481625210483201276724741007098921637472534783603842534507525818670050432427131621280496720446140385621789952180224000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (63479800399347190458570537141805320610867246523563653417257522790557434249139050094051739208862687265449155987667488956687200676255251109 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (1718548843641932686147872338771154423357536381757805088841295281350839839236622933755501455192975842261891844534821807977943878752759021400662502680598220374016 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (736520932989399722634802430901923324296087020753345038074840834864645645387124114466643480796989646683667933372066489133404519465468152028855358291684951588864 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-22153573002590870126262280134314530743950299544453754344165837487162111210528264942961021926573053499731319205699464415453963227616889480 : Int) * 1718548843641932686147872338771154423357536381757805088841295281350839839236622933755501455192975842261891844534821807977943878752759021400662502680598220374016 + (432084031363341205816186794283050173655127308658551901928054976578418318127926024888216745956506113512586127108571491627347729386515505621202392578125 : Int) * 63479800399347190458570537141805320610867246523563653417257522790557434249139050094051739208862687265449155987667488956687200676255251109) * (736520932989399722634802430901923324296087020753345038074840834864645645387124114466643480796989646683667933372066489133404519465468152028855358291684951588864 : Int) = (-257035626175813914982104420400331414776502913659273159218527523168097204823732196995616765511249485957681998168564825164519591831586695322690179302510820927455 : Int) * 63479800399347190458570537141805320610867246523563653417257522790557434249139050094051739208862687265449155987667488956687200676255251109 * 1718548843641932686147872338771154423357536381757805088841295281350839839236622933755501455192975842261891844534821807977943878752759021400662502680598220374016 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS001G037082E2LogY * q11EdgeS001G037082E2LogH0)) + ((2 : Rat) * (((-q11EdgeS001G037082E2LogY) * q11EdgeS001G037082E2LogP6) / ((1 : Rat) - (q11EdgeS001G037082E2LogY ^ 2))))) = N3.frac (-257035626175813914982104420400331414776502913659273159218527523168097204823732196995616765511249485957681998168564825164519591831586695322690179302510820927455) (736520932989399722634802430901923324296087020753345038074840834864645645387124114466643480796989646683667933372066489133404519465468152028855358291684951588864) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (736520932989399722634802430901923324296087020753345038074840834864645645387124114466643480796989646683667933372066489133404519465468152028855358291684951588864 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (775598668131 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (5155646530925798058443617016313463270072609145273415266523885844052519517709868801266504365578927526785675533604465423933831636258277064201987508041794661122048 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-257035626175813914982104420400331414776502913659273159218527523168097204823732196995616765511249485957681998168564825164519591831586695322690179302510820927455 : Int) * 775598668131 + (1 : Int) * 736520932989399722634802430901923324296087020753345038074840834864645645387124114466643480796989646683667933372066489133404519465468152028855358291684951588864) * (5155646530925798058443617016313463270072609145273415266523885844052519517709868801266504365578927526785675533604465423933831636258277064201987508041794661122048 : Int) = (-1799249383224050092620637437637665123703815535176421427967772038394855831498198976830870790074415236592088229492248668751278512557849567451591809485297249425177 : Int) * 736520932989399722634802430901923324296087020753345038074840834864645645387124114466643480796989646683667933372066489133404519465468152028855358291684951588864 * 775598668131 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS001G037082E2LogY * q11EdgeS001G037082E2LogH0)) + ((2 : Rat) * (((-q11EdgeS001G037082E2LogY) * q11EdgeS001G037082E2LogP6) / ((1 : Rat) - (q11EdgeS001G037082E2LogY ^ 2))))) + ((q11EdgeS001G037082E2LogUp - q11EdgeS001G037082E2LogDown) / q11EdgeS001G037082E2LogDown)) = N3.frac (-1799249383224050092620637437637665123703815535176421427967772038394855831498198976830870790074415236592088229492248668751278512557849567451591809485297249425177) (5155646530925798058443617016313463270072609145273415266523885844052519517709868801266504365578927526785675533604465423933831636258277064201987508041794661122048) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (-2 : Int) * (693147180559945309417 : Int) * (500000000000000000000 : Int) = (-693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS001G037082E2LogK : Rat) * L2.lo) = N3.frac (-693147180559945309417) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (5155646530925798058443617016313463270072609145273415266523885844052519517709868801266504365578927526785675533604465423933831636258277064201987508041794661122048 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (2458403840506457356664474971920711169277481625210483201276724741007098921637472534783603842534507525818670050432427131621280496720446140385621789952180224000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-1799249383224050092620637437637665123703815535176421427967772038394855831498198976830870790074415236592088229492248668751278512557849567451591809485297249425177 : Int) * 500000000000000000000 + (-693147180559945309417 : Int) * 5155646530925798058443617016313463270072609145273415266523885844052519517709868801266504365578927526785675533604465423933831636258277064201987508041794661122048) * (2458403840506457356664474971920711169277481625210483201276724741007098921637472534783603842534507525818670050432427131621280496720446140385621789952180224000000000000000000000 : Int) = (-4266020344244866229795375534037964442429164618778572653627865132448578235925511700368668958335473985074981149272993488779447683948176112494570582560484109482978052439311816941 : Int) * 5155646530925798058443617016313463270072609145273415266523885844052519517709868801266504365578927526785675533604465423933831636258277064201987508041794661122048 * 500000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS001G037082E2LogY * q11EdgeS001G037082E2LogH0)) + ((2 : Rat) * (((-q11EdgeS001G037082E2LogY) * q11EdgeS001G037082E2LogP6) / ((1 : Rat) - (q11EdgeS001G037082E2LogY ^ 2))))) + ((q11EdgeS001G037082E2LogUp - q11EdgeS001G037082E2LogDown) / q11EdgeS001G037082E2LogDown)) + ((q11EdgeS001G037082E2LogK : Rat) * L2.lo)) = N3.frac (-4266020344244866229795375534037964442429164618778572653627865132448578235925511700368668958335473985074981149272993488779447683948176112494570582560484109482978052439311816941) (2458403840506457356664474971920711169277481625210483201276724741007098921637472534783603842534507525818670050432427131621280496720446140385621789952180224000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (2458403840506457356664474971920711169277481625210483201276724741007098921637472534783603842534507525818670050432427131621280496720446140385621789952180224000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (-1907961131896 : Int) * 2458403840506457356664474971920711169277481625210483201276724741007098921637472534783603842534507525818670050432427131621280496720446140385621789952180224000000000000000000000 ≤ (-4266020345484238245006696426907735990484285628796864825608426032965422647904940984747725772943595560646639973952549250643804168883246439764220156187960518758110219786306021139 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1265148399901554148795094635716963873970633102874452084425813576895324981148665500913394479125708566811407150500772425858432815741030707469910902675674945137543823388244443136 rfl
  have hInt115 : (-4266020345484238245006696426907735990484285628796864825608426032965422647904940984747725772943595560646639973952549250643804168883246439764220156187960518758110219786306021139 : Int) * 1099511627776 < ((-1907961131896 : Int)+1) * 2458403840506457356664474971920711169277481625210483201276724741007098921637472534783603842534507525818670050432427131621280496720446140385621789952180224000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1193255440604903207869380336203747295306848522336031116850911164111773940488807033870209363408798959007262899931654705762847680979415432915710887276505278862456176611755556863 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS001G037082E2LogY * q11EdgeS001G037082E2LogH0)) - ((2 : Rat) * (((-q11EdgeS001G037082E2LogY) * q11EdgeS001G037082E2LogP6) / ((1 : Rat) - (q11EdgeS001G037082E2LogY ^ 2))))) + ((q11EdgeS001G037082E2LogK : Rat) * L2.hi))) = N3.frac (-1907961131896) 1099511627776 := root129_rdn_cert (-1907961131896 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (2458403840506457356664474971920711169277481625210483201276724741007098921637472534783603842534507525818670050432427131621280496720446140385621789952180224000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((-1907961131341 : Int)-1) * 2458403840506457356664474971920711169277481625210483201276724741007098921637472534783603842534507525818670050432427131621280496720446140385621789952180224000000000000000000000 < (-4266020344244866229795375534037964442429164618778572653627865132448578235925511700368668958335473985074981149272993488779447683948176112494570582560484109482978052439311816941 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2013362624345046098996186978980484792115442286171812133896306181394369089088448864158074821508931319201556526974564773369834837903313314086387070307984406369976701968957046783 rfl
  have hInt119 : (-4266020344244866229795375534037964442429164618778572653627865132448578235925511700368668958335473985074981149272993488779447683948176112494570582560484109482978052439311816941 : Int) * 1099511627776 ≤ (-1907961131341 : Int) * 2458403840506457356664474971920711169277481625210483201276724741007098921637472534783603842534507525818670050432427131621280496720446140385621789952180224000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 445041216161411257668287992940226377162039339038671067380418559612729832549023670625529021025576206617113523457862358251445658817132826299234719644195817630023298031042953216 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS001G037082E2LogY * q11EdgeS001G037082E2LogH0)) + ((2 : Rat) * (((-q11EdgeS001G037082E2LogY) * q11EdgeS001G037082E2LogP6) / ((1 : Rat) - (q11EdgeS001G037082E2LogY ^ 2))))) + ((q11EdgeS001G037082E2LogUp - q11EdgeS001G037082E2LogDown) / q11EdgeS001G037082E2LogDown)) + ((q11EdgeS001G037082E2LogK : Rat) * L2.lo))) = N3.frac (-1907961131341) 1099511627776 := root129_rup_cert (-1907961131341 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS001G037082E2LogPositive.lo = N3.frac (-238495141487) (137438953472) := rfl
  have hBridge122 : q11EdgeS001G037082E2LogPositive.hi = N3.frac (-1907961131341) (1099511627776) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (-1907961131896 : Int) * 137438953472 = (-238495141487 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS001G037082E2LogY * q11EdgeS001G037082E2LogH0)) - ((2 : Rat) * (((-q11EdgeS001G037082E2LogY) * q11EdgeS001G037082E2LogP6) / ((1 : Rat) - (q11EdgeS001G037082E2LogY ^ 2))))) + ((q11EdgeS001G037082E2LogK : Rat) * L2.hi))) = q11EdgeS001G037082E2LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (-1907961131341 : Int) * 1099511627776 = (-1907961131341 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS001G037082E2LogY * q11EdgeS001G037082E2LogH0)) + ((2 : Rat) * (((-q11EdgeS001G037082E2LogY) * q11EdgeS001G037082E2LogP6) / ((1 : Rat) - (q11EdgeS001G037082E2LogY ^ 2))))) + ((q11EdgeS001G037082E2LogUp - q11EdgeS001G037082E2LogDown) / q11EdgeS001G037082E2LogDown)) + ((q11EdgeS001G037082E2LogK : Rat) * L2.lo))) = q11EdgeS001G037082E2LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_neg (not_le_of_gt hBridge66), abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS001G037082E2LogValue : QI := ⟨((-238495141487 : Rat) / 137438953472), ((-1907961131341 : Rat) / 1099511627776)⟩
theorem q11EdgeS001G037082E2LogValue_exact : logI q11EdgeS001G037082E2LogArgument = q11EdgeS001G037082E2LogValue := by
  refine q11LogI082_exact q11EdgeS001G037082E2LogArgument q11EdgeS001G037082E2LogK q11EdgeS001G037082E2LogPositive q11EdgeS001G037082E2LogValue q11EdgeS001G037082E2LogK_exact q11EdgeS001G037082E2LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G037082E2LogArgument = N3.frac (1083997077301669176773930180636562119521) (6146825361834258508822600571388025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (6146825361834258508822600571388025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6146825361834258508822600571388024999999 rfl
  have hInt7 : (0 : Int) * 6146825361834258508822600571388025000000 < (1083997077301669176773930180636562119521 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1083997077301669176773930180636562119520 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS001G037082E2LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS001G037082E2LogPositive.lo = N3.frac (-238495141487) (137438953472) := rfl
  have hBridge10 : q11EdgeS001G037082E2LogPositive.hi = N3.frac (-1907961131341) (1099511627776) := rfl
  have hBridge11 : q11EdgeS001G037082E2LogValue.lo = N3.frac (-238495141487) (137438953472) := rfl
  have hBridge12 : q11EdgeS001G037082E2LogValue.hi = N3.frac (-1907961131341) (1099511627776) := rfl
  have hInt13 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (-238495141487 : Int) * 137438953472 = (-238495141487 : Int) * 137438953472 := rfl
  have hBridge16 : q11EdgeS001G037082E2LogPositive.lo = q11EdgeS001G037082E2LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (-1907961131341 : Int) * 1099511627776 = (-1907961131341 : Int) * 1099511627776 := rfl
  have hBridge20 : q11EdgeS001G037082E2LogPositive.hi = q11EdgeS001G037082E2LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS001G037082E2AtanMagnitude : Rat := ((31155056129733318961 : Rat) / 10647044418750000000)
def q11EdgeS001G037082E2AtanReduced : Rat := ((10647044418750000000 : Rat) / 31155056129733318961)
def q11EdgeS001G037082E2AtanRatio : Rat := ((11433121545266681039 : Rat) / 135267268937683275844)
def q11EdgeS001G037082E2AtanDown : Rat := ((92933421215 : Rat) / 1099511627776)
def q11EdgeS001G037082E2AtanUp : Rat := ((2904169413 : Rat) / 34359738368)
def q11EdgeS001G037082E2AtanIndex : Nat := 1
theorem q11EdgeS001G037082E2AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS001G037082E2AtanArgument = q11EdgeS001G037082E2AtanMagnitude := by
  have hBridge1 : q11EdgeS001G037082E2AtanArgument = N3.frac (31155056129733318961) (10647044418750000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (10647044418750000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 10647044418749999999 rfl
  have hInt5 : (0 : Int) * 10647044418750000000 ≤ (31155056129733318961 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 31155056129733318961 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS001G037082E2AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS001G037082E2AtanMagnitude = N3.frac (31155056129733318961) (10647044418750000000) := rfl
  have hInt8 : (10647044418750000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (10647044418750000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (31155056129733318961 : Int) * 10647044418750000000 = (31155056129733318961 : Int) * 10647044418750000000 := rfl
  have hBridge11 : q11EdgeS001G037082E2AtanArgument = q11EdgeS001G037082E2AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS001G037082E2AtanReduced_exact : q11AtanPArg082 q11EdgeS001G037082E2AtanMagnitude = q11EdgeS001G037082E2AtanReduced := by
  have hBridge1 : q11EdgeS001G037082E2AtanMagnitude = N3.frac (31155056129733318961) (10647044418750000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (10647044418750000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 10647044418749999999 rfl
  have hInt5 : (1 : Int) * 10647044418750000000 < (31155056129733318961 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 20508011710983318960 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS001G037082E2AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (10647044418750000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (31155056129733318961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (31155056129733318961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 10647044418750000000 * (31155056129733318961 : Int) = (10647044418750000000 : Int) * 1 * (31155056129733318961 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS001G037082E2AtanMagnitude) = N3.frac (10647044418750000000) (31155056129733318961) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS001G037082E2AtanReduced = N3.frac (10647044418750000000) (31155056129733318961) := rfl
  have hInt14 : (31155056129733318961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (31155056129733318961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (10647044418750000000 : Int) * 31155056129733318961 = (10647044418750000000 : Int) * 31155056129733318961 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS001G037082E2AtanMagnitude) = q11EdgeS001G037082E2AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS001G037082E2AtanIndex_exact : atIdx q11EdgeS001G037082E2AtanReduced = q11EdgeS001G037082E2AtanIndex := by
  have hBridge1 : q11EdgeS001G037082E2AtanReduced = N3.frac (10647044418750000000) (31155056129733318961) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt11 : 0 < (31155056129733318961 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 31155056129733318960 rfl
  have hInt12 : (1 : Int) * 31155056129733318961 ≤ (10647044418750000000 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 54021299220266681039 rfl
  have hBridge13 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS001G037082E2AtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt10 hInt11 hInt12
  have hBridge14 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge15 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3 : Int) * 1 * (8 : Int) = (3 : Int) * 1 * (8 : Int) := rfl
  have hBridge21 : ((3 : Rat) / (8 : Rat)) = N3.frac (3) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge14 hBridge15).trans (N3.div hInt16 hInt19 hInt17 hInt18 hInt20)
  have hInt22 : 0 < (31155056129733318961 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 31155056129733318960 rfl
  have hInt23 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt24 : (10647044418750000000 : Int) * 8 < (3 : Int) * 31155056129733318961 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 8288813039199956882 rfl
  have hBridge25 : q11EdgeS001G037082E2AtanReduced < ((3 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge21] using N3.lt hInt22 hInt23 hInt24
  simp only [atIdx, if_neg (not_lt_of_ge hBridge13), if_pos hBridge25, q11EdgeS001G037082E2AtanIndex]
theorem q11EdgeS001G037082E2AtanRatio_exact : (q11EdgeS001G037082E2AtanReduced - (q11EdgeS001G037082E2AtanIndex : Rat) / 4) / (1 + q11EdgeS001G037082E2AtanReduced * ((q11EdgeS001G037082E2AtanIndex : Rat) / 4)) = q11EdgeS001G037082E2AtanRatio := by
  have hBridge1 : q11EdgeS001G037082E2AtanReduced = N3.frac (10647044418750000000) (31155056129733318961) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (q11EdgeS001G037082E2AtanIndex : Rat) = (1 : Rat) := by simp only [q11EdgeS001G037082E2AtanIndex, Nat.cast_one]
  have hBridge4 : (q11EdgeS001G037082E2AtanIndex : Rat) = N3.frac (1) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) * 1 * (4 : Int) = (1 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS001G037082E2AtanIndex : Rat) / (4 : Rat)) = N3.frac (1) (4) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (31155056129733318961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (124620224518933275844 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((10647044418750000000 : Int) * 4 - (1 : Int) * 31155056129733318961) * (124620224518933275844 : Int) = (11433121545266681039 : Int) * 31155056129733318961 * 4 := rfl
  have hBridge16 : (q11EdgeS001G037082E2AtanReduced - ((q11EdgeS001G037082E2AtanIndex : Rat) / (4 : Rat))) = N3.frac (11433121545266681039) (124620224518933275844) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (31155056129733318961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (31155056129733318961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (10647044418750000000 : Int) * (1 : Int) * (31155056129733318961 : Int) = (2661761104687500000 : Int) * 31155056129733318961 * 4 := rfl
  have hBridge22 : (q11EdgeS001G037082E2AtanReduced * ((q11EdgeS001G037082E2AtanIndex : Rat) / (4 : Rat))) = N3.frac (2661761104687500000) (31155056129733318961) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (31155056129733318961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (31155056129733318961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 31155056129733318961 + (2661761104687500000 : Int) * 1) * (31155056129733318961 : Int) = (33816817234420818961 : Int) * 1 * 31155056129733318961 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS001G037082E2AtanReduced * ((q11EdgeS001G037082E2AtanIndex : Rat) / (4 : Rat)))) = N3.frac (33816817234420818961) (31155056129733318961) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (124620224518933275844 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (31155056129733318961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (135267268937683275844 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (33816817234420818961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (11433121545266681039 : Int) * 31155056129733318961 * (135267268937683275844 : Int) = (11433121545266681039 : Int) * 124620224518933275844 * (33816817234420818961 : Int) := rfl
  have hBridge33 : ((q11EdgeS001G037082E2AtanReduced - ((q11EdgeS001G037082E2AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS001G037082E2AtanReduced * ((q11EdgeS001G037082E2AtanIndex : Rat) / (4 : Rat))))) = N3.frac (11433121545266681039) (135267268937683275844) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS001G037082E2AtanRatio = N3.frac (11433121545266681039) (135267268937683275844) := rfl
  have hInt35 : (135267268937683275844 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (135267268937683275844 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (11433121545266681039 : Int) * 135267268937683275844 = (11433121545266681039 : Int) * 135267268937683275844 := rfl
  have hBridge38 : ((q11EdgeS001G037082E2AtanReduced - ((q11EdgeS001G037082E2AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS001G037082E2AtanReduced * ((q11EdgeS001G037082E2AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS001G037082E2AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS001G037082E2AtanDown_exact : rdn q11EdgeS001G037082E2AtanRatio = q11EdgeS001G037082E2AtanDown := by
  have hBridge1 : q11EdgeS001G037082E2AtanRatio = N3.frac (11433121545266681039) (135267268937683275844) := rfl
  have hInt2 : 0 < (135267268937683275844 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (92933421215 : Int) * 135267268937683275844 ≤ (11433121545266681039 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 8619476936398308804 rfl
  have hInt4 : (11433121545266681039 : Int) * 1099511627776 < ((92933421215 : Int)+1) * 135267268937683275844 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 126647792001284967039 rfl
  have hBridge5 : (rdn q11EdgeS001G037082E2AtanRatio) = N3.frac (92933421215) 1099511627776 := root129_rdn_cert (92933421215 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS001G037082E2AtanDown = N3.frac (92933421215) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (92933421215 : Int) * 1099511627776 = (92933421215 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS001G037082E2AtanRatio) = q11EdgeS001G037082E2AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS001G037082E2AtanUp_exact : rup q11EdgeS001G037082E2AtanRatio = q11EdgeS001G037082E2AtanUp := by
  have hBridge1 : q11EdgeS001G037082E2AtanRatio = N3.frac (11433121545266681039) (135267268937683275844) := rfl
  have hInt2 : 0 < (135267268937683275844 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((92933421216 : Int)-1) * 135267268937683275844 < (11433121545266681039 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 8619476936398308803 rfl
  have hInt4 : (11433121545266681039 : Int) * 1099511627776 ≤ (92933421216 : Int) * 135267268937683275844 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 126647792001284967040 rfl
  have hBridge5 : (rup q11EdgeS001G037082E2AtanRatio) = N3.frac (92933421216) 1099511627776 := root129_rup_cert (92933421216 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS001G037082E2AtanUp = N3.frac (2904169413) (34359738368) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (92933421216 : Int) * 34359738368 = (2904169413 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS001G037082E2AtanRatio) = q11EdgeS001G037082E2AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS001G037082E2AtanH0 : Rat := ((1785255918075089236800483412721233289287598530527805827340954074985893652680690240362249989883183994077367049156524545502593 : Rat) / (693 * 2 ^ 400))
def q11EdgeS001G037082E2AtanH1 : Rat := ((491308759276683801496600444834149948858279248233641937537603859411088117640316515629750293731710271 : Rat) / (693 * 2 ^ 320))
def q11EdgeS001G037082E2AtanH2 : Rat := ((1218211424907072256931843852841383613219770317921372496497394079311352485893 : Rat) / (3465 * 2 ^ 240))
def q11EdgeS001G037082E2AtanH3 : Rat := ((143889401735794575341920356868676045355247417092799 : Rat) / (693 * 2 ^ 160))
def q11EdgeS001G037082E2AtanH4 : Rat := ((13220454428752399413081911 : Rat) / (99 * 2 ^ 80))
def q11EdgeS001G037082E2AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS001G037082E2AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS001G037082E2AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS001G037082E2AtanP1 : Rat := ((8636620778724612076225 : Rat) / (1 * 2 ^ 80))
def q11EdgeS001G037082E2AtanP2 : Rat := ((74591218475497724711554172267111105210250625 : Rat) / (1 * 2 ^ 160))
def q11EdgeS001G037082E2AtanP3 : Rat := ((644216067395870830823215806468225895306427299691640370533853890625 : Rat) / (1 * 2 ^ 240))
def q11EdgeS001G037082E2AtanP4 : Rat := ((5563849873659433111025134970636232695657321643953553985272881295356578585586575312890625 : Rat) / (1 * 2 ^ 320))
def q11EdgeS001G037082E2AtanP5 : Rat := ((48052861428551367711137427332787741168190549460810862793700287566140387119883165525787285313367254787587890625 : Rat) / (1 * 2 ^ 400))
def q11EdgeS001G037082E2AtanP6 : Rat := ((415014341491001188502622632967050443312796881281586255303400744659279885888227062233191551696707942431927048910629039035449462890625 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS001G037082E2AtanH6_exact : hsum (-q11EdgeS001G037082E2AtanDown ^ 2) 6 0 = q11EdgeS001G037082E2AtanH6 := by
  have hBridge1 : q11EdgeS001G037082E2AtanDown = N3.frac (92933421215) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (92933421215 : Int) * (92933421215 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (8636620778724612076225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G037082E2AtanDown * q11EdgeS001G037082E2AtanDown) = N3.frac (8636620778724612076225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G037082E2AtanDown ^ 2) = (q11EdgeS001G037082E2AtanDown * q11EdgeS001G037082E2AtanDown) := pow_two q11EdgeS001G037082E2AtanDown
  have hBridge8 : (q11EdgeS001G037082E2AtanDown ^ 2) = N3.frac (8636620778724612076225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G037082E2AtanDown ^ 2)) = N3.frac (-8636620778724612076225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (8636620778724612076225) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G037082E2AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS001G037082E2AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS001G037082E2AtanH5_exact : hsum (-q11EdgeS001G037082E2AtanDown ^ 2) 5 1 = q11EdgeS001G037082E2AtanH5 := by
  have hBridge1 : q11EdgeS001G037082E2AtanDown = N3.frac (92933421215) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (92933421215 : Int) * (92933421215 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (8636620778724612076225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G037082E2AtanDown * q11EdgeS001G037082E2AtanDown) = N3.frac (8636620778724612076225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G037082E2AtanDown ^ 2) = (q11EdgeS001G037082E2AtanDown * q11EdgeS001G037082E2AtanDown) := pow_two q11EdgeS001G037082E2AtanDown
  have hBridge8 : (q11EdgeS001G037082E2AtanDown ^ 2) = N3.frac (8636620778724612076225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G037082E2AtanDown ^ 2)) = N3.frac (-8636620778724612076225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (8636620778724612076225) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G037082E2AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G037082E2AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-8636620778724612076225 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS001G037082E2AtanDown ^ 2)) * q11EdgeS001G037082E2AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS001G037082E2AtanDown ^ 2)) * q11EdgeS001G037082E2AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS001G037082E2AtanDown ^ 2)) * q11EdgeS001G037082E2AtanH6)) = q11EdgeS001G037082E2AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G037082E2AtanDown ^ 2) 5 0 q11EdgeS001G037082E2AtanH6 q11EdgeS001G037082E2AtanH5 q11EdgeS001G037082E2AtanH6_exact hBridge33
private theorem root158SharedFracBridge_e3365735f7665e28 : q11EdgeS001G037082E2AtanH4 = N3.frac (13220454428752399413081911) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS001G037082E2AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G037082E2AtanH4_exact : hsum (-q11EdgeS001G037082E2AtanDown ^ 2) 4 2 = q11EdgeS001G037082E2AtanH4 := by
  have hBridge1 : q11EdgeS001G037082E2AtanDown = N3.frac (92933421215) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (92933421215 : Int) * (92933421215 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (8636620778724612076225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G037082E2AtanDown * q11EdgeS001G037082E2AtanDown) = N3.frac (8636620778724612076225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G037082E2AtanDown ^ 2) = (q11EdgeS001G037082E2AtanDown * q11EdgeS001G037082E2AtanDown) := pow_two q11EdgeS001G037082E2AtanDown
  have hBridge8 : (q11EdgeS001G037082E2AtanDown ^ 2) = N3.frac (8636620778724612076225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G037082E2AtanDown ^ 2)) = N3.frac (-8636620778724612076225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (8636620778724612076225) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G037082E2AtanH4 = N3.frac (13220454428752399413081911) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_e3365735f7665e28
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G037082E2AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-8636620778724612076225 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-8636620778724612076225 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS001G037082E2AtanDown ^ 2)) * q11EdgeS001G037082E2AtanH5) = N3.frac (-8636620778724612076225) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-8636620778724612076225 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13220454428752399413081911 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS001G037082E2AtanDown ^ 2)) * q11EdgeS001G037082E2AtanH5)) = N3.frac (13220454428752399413081911) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (13220454428752399413081911 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13220454428752399413081911 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS001G037082E2AtanDown ^ 2)) * q11EdgeS001G037082E2AtanH5)) = q11EdgeS001G037082E2AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G037082E2AtanDown ^ 2) 4 1 q11EdgeS001G037082E2AtanH5 q11EdgeS001G037082E2AtanH4 q11EdgeS001G037082E2AtanH5_exact hBridge33
private theorem root158SharedFracBridge_60b15a53bd4137a8 : q11EdgeS001G037082E2AtanH3 = N3.frac (143889401735794575341920356868676045355247417092799) (((693 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS001G037082E2AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G037082E2AtanH3_exact : hsum (-q11EdgeS001G037082E2AtanDown ^ 2) 3 3 = q11EdgeS001G037082E2AtanH3 := by
  have hBridge1 : q11EdgeS001G037082E2AtanDown = N3.frac (92933421215) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (92933421215 : Int) * (92933421215 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (8636620778724612076225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G037082E2AtanDown * q11EdgeS001G037082E2AtanDown) = N3.frac (8636620778724612076225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G037082E2AtanDown ^ 2) = (q11EdgeS001G037082E2AtanDown * q11EdgeS001G037082E2AtanDown) := pow_two q11EdgeS001G037082E2AtanDown
  have hBridge8 : (q11EdgeS001G037082E2AtanDown ^ 2) = N3.frac (8636620778724612076225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G037082E2AtanDown ^ 2)) = N3.frac (-8636620778724612076225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (8636620778724612076225) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G037082E2AtanH3 = N3.frac (143889401735794575341920356868676045355247417092799) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_60b15a53bd4137a8
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G037082E2AtanH4 = N3.frac (13220454428752399413081911) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_e3365735f7665e28
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-8636620778724612076225 : Int) * (13220454428752399413081911 : Int) * (((99 * 2 ^ 160 : Nat) : Int) : Int) = (-114180051423544794320634510033710512955700665975 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G037082E2AtanDown ^ 2)) * q11EdgeS001G037082E2AtanH4) = N3.frac (-114180051423544794320634510033710512955700665975) (((99 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 160 : Nat) : Int) + (-114180051423544794320634510033710512955700665975 : Int) * 7) * (((693 * 2 ^ 160 : Nat) : Int) : Int) = (143889401735794575341920356868676045355247417092799 : Int) * 7 * ((99 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS001G037082E2AtanDown ^ 2)) * q11EdgeS001G037082E2AtanH4)) = N3.frac (143889401735794575341920356868676045355247417092799) (((693 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (143889401735794575341920356868676045355247417092799 : Int) * ((693 * 2 ^ 160 : Nat) : Int) = (143889401735794575341920356868676045355247417092799 : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS001G037082E2AtanDown ^ 2)) * q11EdgeS001G037082E2AtanH4)) = q11EdgeS001G037082E2AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G037082E2AtanDown ^ 2) 3 2 q11EdgeS001G037082E2AtanH4 q11EdgeS001G037082E2AtanH3 q11EdgeS001G037082E2AtanH4_exact hBridge33
private theorem root158SharedFracBridge_4416df86cb678762 : q11EdgeS001G037082E2AtanH2 = N3.frac (1218211424907072256931843852841383613219770317921372496497394079311352485893) (((3465 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS001G037082E2AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G037082E2AtanH2_exact : hsum (-q11EdgeS001G037082E2AtanDown ^ 2) 2 4 = q11EdgeS001G037082E2AtanH2 := by
  have hBridge1 : q11EdgeS001G037082E2AtanDown = N3.frac (92933421215) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (92933421215 : Int) * (92933421215 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (8636620778724612076225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G037082E2AtanDown * q11EdgeS001G037082E2AtanDown) = N3.frac (8636620778724612076225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G037082E2AtanDown ^ 2) = (q11EdgeS001G037082E2AtanDown * q11EdgeS001G037082E2AtanDown) := pow_two q11EdgeS001G037082E2AtanDown
  have hBridge8 : (q11EdgeS001G037082E2AtanDown ^ 2) = N3.frac (8636620778724612076225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G037082E2AtanDown ^ 2)) = N3.frac (-8636620778724612076225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (8636620778724612076225) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G037082E2AtanH2 = N3.frac (1218211424907072256931843852841383613219770317921372496497394079311352485893) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_4416df86cb678762
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G037082E2AtanH3 = N3.frac (143889401735794575341920356868676045355247417092799) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_60b15a53bd4137a8
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-8636620778724612076225 : Int) * (143889401735794575341920356868676045355247417092799 : Int) * (((693 * 2 ^ 240 : Nat) : Int) : Int) = (-1242718196869616693876263034691783649735204522686288296175803636886603775 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G037082E2AtanDown ^ 2)) * q11EdgeS001G037082E2AtanH3) = N3.frac (-1242718196869616693876263034691783649735204522686288296175803636886603775) (((693 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 240 : Nat) : Int) + (-1242718196869616693876263034691783649735204522686288296175803636886603775 : Int) * 5) * (((3465 * 2 ^ 240 : Nat) : Int) : Int) = (1218211424907072256931843852841383613219770317921372496497394079311352485893 : Int) * 5 * ((693 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS001G037082E2AtanDown ^ 2)) * q11EdgeS001G037082E2AtanH3)) = N3.frac (1218211424907072256931843852841383613219770317921372496497394079311352485893) (((3465 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (1218211424907072256931843852841383613219770317921372496497394079311352485893 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) = (1218211424907072256931843852841383613219770317921372496497394079311352485893 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS001G037082E2AtanDown ^ 2)) * q11EdgeS001G037082E2AtanH3)) = q11EdgeS001G037082E2AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G037082E2AtanDown ^ 2) 2 3 q11EdgeS001G037082E2AtanH3 q11EdgeS001G037082E2AtanH2 q11EdgeS001G037082E2AtanH3_exact hBridge33
private theorem root158SharedFracBridge_b1748fca0c94fb65 : q11EdgeS001G037082E2AtanH1 = N3.frac (491308759276683801496600444834149948858279248233641937537603859411088117640316515629750293731710271) (((693 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS001G037082E2AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G037082E2AtanH1_exact : hsum (-q11EdgeS001G037082E2AtanDown ^ 2) 1 5 = q11EdgeS001G037082E2AtanH1 := by
  have hBridge1 : q11EdgeS001G037082E2AtanDown = N3.frac (92933421215) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (92933421215 : Int) * (92933421215 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (8636620778724612076225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G037082E2AtanDown * q11EdgeS001G037082E2AtanDown) = N3.frac (8636620778724612076225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G037082E2AtanDown ^ 2) = (q11EdgeS001G037082E2AtanDown * q11EdgeS001G037082E2AtanDown) := pow_two q11EdgeS001G037082E2AtanDown
  have hBridge8 : (q11EdgeS001G037082E2AtanDown ^ 2) = N3.frac (8636620778724612076225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G037082E2AtanDown ^ 2)) = N3.frac (-8636620778724612076225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (8636620778724612076225) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G037082E2AtanH1 = N3.frac (491308759276683801496600444834149948858279248233641937537603859411088117640316515629750293731710271) (((693 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_b1748fca0c94fb65
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G037082E2AtanH2 = N3.frac (1218211424907072256931843852841383613219770317921372496497394079311352485893) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_4416df86cb678762
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((693 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-8636620778724612076225 : Int) * (1218211424907072256931843852841383613219770317921372496497394079311352485893 : Int) * (((693 * 2 ^ 320 : Nat) : Int) : Int) = (-2104246021046427536649569291016589614945496430744852320162751995844639015011451425553948350638785 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G037082E2AtanDown ^ 2)) * q11EdgeS001G037082E2AtanH2) = N3.frac (-2104246021046427536649569291016589614945496430744852320162751995844639015011451425553948350638785) (((693 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((693 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 320 : Nat) : Int) + (-2104246021046427536649569291016589614945496430744852320162751995844639015011451425553948350638785 : Int) * 3) * (((693 * 2 ^ 320 : Nat) : Int) : Int) = (491308759276683801496600444834149948858279248233641937537603859411088117640316515629750293731710271 : Int) * 3 * ((693 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS001G037082E2AtanDown ^ 2)) * q11EdgeS001G037082E2AtanH2)) = N3.frac (491308759276683801496600444834149948858279248233641937537603859411088117640316515629750293731710271) (((693 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (491308759276683801496600444834149948858279248233641937537603859411088117640316515629750293731710271 : Int) * ((693 * 2 ^ 320 : Nat) : Int) = (491308759276683801496600444834149948858279248233641937537603859411088117640316515629750293731710271 : Int) * ((693 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS001G037082E2AtanDown ^ 2)) * q11EdgeS001G037082E2AtanH2)) = q11EdgeS001G037082E2AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G037082E2AtanDown ^ 2) 1 4 q11EdgeS001G037082E2AtanH2 q11EdgeS001G037082E2AtanH1 q11EdgeS001G037082E2AtanH2_exact hBridge33
private theorem root158SharedFracBridge_ee76b4b3cf2658ea : q11EdgeS001G037082E2AtanH0 = N3.frac (1785255918075089236800483412721233289287598530527805827340954074985893652680690240362249989883183994077367049156524545502593) (((693 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS001G037082E2AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G037082E2AtanH0_exact : hsum (-q11EdgeS001G037082E2AtanDown ^ 2) 0 6 = q11EdgeS001G037082E2AtanH0 := by
  have hBridge1 : q11EdgeS001G037082E2AtanDown = N3.frac (92933421215) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (92933421215 : Int) * (92933421215 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (8636620778724612076225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G037082E2AtanDown * q11EdgeS001G037082E2AtanDown) = N3.frac (8636620778724612076225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G037082E2AtanDown ^ 2) = (q11EdgeS001G037082E2AtanDown * q11EdgeS001G037082E2AtanDown) := pow_two q11EdgeS001G037082E2AtanDown
  have hBridge8 : (q11EdgeS001G037082E2AtanDown ^ 2) = N3.frac (8636620778724612076225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G037082E2AtanDown ^ 2)) = N3.frac (-8636620778724612076225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (8636620778724612076225) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G037082E2AtanH0 = N3.frac (1785255918075089236800483412721233289287598530527805827340954074985893652680690240362249989883183994077367049156524545502593) (((693 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_ee76b4b3cf2658ea
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G037082E2AtanH1 = N3.frac (491308759276683801496600444834149948858279248233641937537603859411088117640316515629750293731710271) (((693 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_b1748fca0c94fb65
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-8636620778724612076225 : Int) * (491308759276683801496600444834149948858279248233641937537603859411088117640316515629750293731710271 : Int) * (((693 * 2 ^ 400 : Nat) : Int) : Int) = (-4243247439138415831068573476853939622887583902846067050692859096775149376980707516094239939951523107713849020589467406975 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((693 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G037082E2AtanDown ^ 2)) * q11EdgeS001G037082E2AtanH1) = N3.frac (-4243247439138415831068573476853939622887583902846067050692859096775149376980707516094239939951523107713849020589467406975) (((693 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((693 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 400 : Nat) : Int) + (-4243247439138415831068573476853939622887583902846067050692859096775149376980707516094239939951523107713849020589467406975 : Int) * 1) * (((693 * 2 ^ 400 : Nat) : Int) : Int) = (1785255918075089236800483412721233289287598530527805827340954074985893652680690240362249989883183994077367049156524545502593 : Int) * 1 * ((693 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS001G037082E2AtanDown ^ 2)) * q11EdgeS001G037082E2AtanH1)) = N3.frac (1785255918075089236800483412721233289287598530527805827340954074985893652680690240362249989883183994077367049156524545502593) (((693 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (1785255918075089236800483412721233289287598530527805827340954074985893652680690240362249989883183994077367049156524545502593 : Int) * ((693 * 2 ^ 400 : Nat) : Int) = (1785255918075089236800483412721233289287598530527805827340954074985893652680690240362249989883183994077367049156524545502593 : Int) * ((693 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS001G037082E2AtanDown ^ 2)) * q11EdgeS001G037082E2AtanH1)) = q11EdgeS001G037082E2AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G037082E2AtanDown ^ 2) 0 5 q11EdgeS001G037082E2AtanH1 q11EdgeS001G037082E2AtanH0 q11EdgeS001G037082E2AtanH1_exact hBridge33
theorem q11EdgeS001G037082E2AtanP0_exact : (q11EdgeS001G037082E2AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS001G037082E2AtanP0 := by
  have hBridge1 : q11EdgeS001G037082E2AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS001G037082E2AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_0216595bba7b5e63 : q11EdgeS001G037082E2AtanP1 = N3.frac (8636620778724612076225) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS001G037082E2AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G037082E2AtanP1_exact : (q11EdgeS001G037082E2AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS001G037082E2AtanP1 := by
  have hBridge1 : q11EdgeS001G037082E2AtanP1 = N3.frac (8636620778724612076225) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_0216595bba7b5e63
  have hBridge2 : q11EdgeS001G037082E2AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS001G037082E2AtanDown = N3.frac (92933421215) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (92933421215 : Int) * (92933421215 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (8636620778724612076225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G037082E2AtanDown * q11EdgeS001G037082E2AtanDown) = N3.frac (8636620778724612076225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G037082E2AtanDown ^ 2) = (q11EdgeS001G037082E2AtanDown * q11EdgeS001G037082E2AtanDown) := pow_two q11EdgeS001G037082E2AtanDown
  have hBridge10 : (q11EdgeS001G037082E2AtanDown ^ 2) = N3.frac (8636620778724612076225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (8636620778724612076225 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (8636620778724612076225 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G037082E2AtanP0 * (q11EdgeS001G037082E2AtanDown ^ 2)) = N3.frac (8636620778724612076225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (8636620778724612076225 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (8636620778724612076225 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G037082E2AtanP0 * (q11EdgeS001G037082E2AtanDown ^ 2)) = q11EdgeS001G037082E2AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G037082E2AtanDown ^ 2) 0 q11EdgeS001G037082E2AtanP0 q11EdgeS001G037082E2AtanP1 q11EdgeS001G037082E2AtanP0_exact hBridge19
private theorem root158SharedFracBridge_0e77b77328a0bd0b : q11EdgeS001G037082E2AtanP2 = N3.frac (74591218475497724711554172267111105210250625) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS001G037082E2AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G037082E2AtanP2_exact : (q11EdgeS001G037082E2AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS001G037082E2AtanP2 := by
  have hBridge1 : q11EdgeS001G037082E2AtanP2 = N3.frac (74591218475497724711554172267111105210250625) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_0e77b77328a0bd0b
  have hBridge2 : q11EdgeS001G037082E2AtanP1 = N3.frac (8636620778724612076225) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_0216595bba7b5e63
  have hBridge3 : q11EdgeS001G037082E2AtanDown = N3.frac (92933421215) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (92933421215 : Int) * (92933421215 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (8636620778724612076225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G037082E2AtanDown * q11EdgeS001G037082E2AtanDown) = N3.frac (8636620778724612076225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G037082E2AtanDown ^ 2) = (q11EdgeS001G037082E2AtanDown * q11EdgeS001G037082E2AtanDown) := pow_two q11EdgeS001G037082E2AtanDown
  have hBridge10 : (q11EdgeS001G037082E2AtanDown ^ 2) = N3.frac (8636620778724612076225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (8636620778724612076225 : Int) * (8636620778724612076225 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (74591218475497724711554172267111105210250625 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G037082E2AtanP1 * (q11EdgeS001G037082E2AtanDown ^ 2)) = N3.frac (74591218475497724711554172267111105210250625) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (74591218475497724711554172267111105210250625 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (74591218475497724711554172267111105210250625 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G037082E2AtanP1 * (q11EdgeS001G037082E2AtanDown ^ 2)) = q11EdgeS001G037082E2AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G037082E2AtanDown ^ 2) 1 q11EdgeS001G037082E2AtanP1 q11EdgeS001G037082E2AtanP2 q11EdgeS001G037082E2AtanP1_exact hBridge19
private theorem root158SharedFracBridge_7d0ad1f875fc1594 : q11EdgeS001G037082E2AtanP3 = N3.frac (644216067395870830823215806468225895306427299691640370533853890625) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS001G037082E2AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G037082E2AtanP3_exact : (q11EdgeS001G037082E2AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS001G037082E2AtanP3 := by
  have hBridge1 : q11EdgeS001G037082E2AtanP3 = N3.frac (644216067395870830823215806468225895306427299691640370533853890625) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_7d0ad1f875fc1594
  have hBridge2 : q11EdgeS001G037082E2AtanP2 = N3.frac (74591218475497724711554172267111105210250625) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_0e77b77328a0bd0b
  have hBridge3 : q11EdgeS001G037082E2AtanDown = N3.frac (92933421215) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (92933421215 : Int) * (92933421215 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (8636620778724612076225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G037082E2AtanDown * q11EdgeS001G037082E2AtanDown) = N3.frac (8636620778724612076225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G037082E2AtanDown ^ 2) = (q11EdgeS001G037082E2AtanDown * q11EdgeS001G037082E2AtanDown) := pow_two q11EdgeS001G037082E2AtanDown
  have hBridge10 : (q11EdgeS001G037082E2AtanDown ^ 2) = N3.frac (8636620778724612076225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (74591218475497724711554172267111105210250625 : Int) * (8636620778724612076225 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (644216067395870830823215806468225895306427299691640370533853890625 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G037082E2AtanP2 * (q11EdgeS001G037082E2AtanDown ^ 2)) = N3.frac (644216067395870830823215806468225895306427299691640370533853890625) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (644216067395870830823215806468225895306427299691640370533853890625 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (644216067395870830823215806468225895306427299691640370533853890625 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G037082E2AtanP2 * (q11EdgeS001G037082E2AtanDown ^ 2)) = q11EdgeS001G037082E2AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G037082E2AtanDown ^ 2) 2 q11EdgeS001G037082E2AtanP2 q11EdgeS001G037082E2AtanP3 q11EdgeS001G037082E2AtanP2_exact hBridge19
private theorem root158SharedFracBridge_c6c7d3c4a26d9f4f : q11EdgeS001G037082E2AtanP4 = N3.frac (5563849873659433111025134970636232695657321643953553985272881295356578585586575312890625) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS001G037082E2AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G037082E2AtanP4_exact : (q11EdgeS001G037082E2AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS001G037082E2AtanP4 := by
  have hBridge1 : q11EdgeS001G037082E2AtanP4 = N3.frac (5563849873659433111025134970636232695657321643953553985272881295356578585586575312890625) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_c6c7d3c4a26d9f4f
  have hBridge2 : q11EdgeS001G037082E2AtanP3 = N3.frac (644216067395870830823215806468225895306427299691640370533853890625) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_7d0ad1f875fc1594
  have hBridge3 : q11EdgeS001G037082E2AtanDown = N3.frac (92933421215) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (92933421215 : Int) * (92933421215 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (8636620778724612076225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G037082E2AtanDown * q11EdgeS001G037082E2AtanDown) = N3.frac (8636620778724612076225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G037082E2AtanDown ^ 2) = (q11EdgeS001G037082E2AtanDown * q11EdgeS001G037082E2AtanDown) := pow_two q11EdgeS001G037082E2AtanDown
  have hBridge10 : (q11EdgeS001G037082E2AtanDown ^ 2) = N3.frac (8636620778724612076225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (644216067395870830823215806468225895306427299691640370533853890625 : Int) * (8636620778724612076225 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (5563849873659433111025134970636232695657321643953553985272881295356578585586575312890625 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G037082E2AtanP3 * (q11EdgeS001G037082E2AtanDown ^ 2)) = N3.frac (5563849873659433111025134970636232695657321643953553985272881295356578585586575312890625) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (5563849873659433111025134970636232695657321643953553985272881295356578585586575312890625 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (5563849873659433111025134970636232695657321643953553985272881295356578585586575312890625 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G037082E2AtanP3 * (q11EdgeS001G037082E2AtanDown ^ 2)) = q11EdgeS001G037082E2AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G037082E2AtanDown ^ 2) 3 q11EdgeS001G037082E2AtanP3 q11EdgeS001G037082E2AtanP4 q11EdgeS001G037082E2AtanP3_exact hBridge19
private theorem root158SharedFracBridge_e0d656ceb58fa5e0 : q11EdgeS001G037082E2AtanP5 = N3.frac (48052861428551367711137427332787741168190549460810862793700287566140387119883165525787285313367254787587890625) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS001G037082E2AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G037082E2AtanP5_exact : (q11EdgeS001G037082E2AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS001G037082E2AtanP5 := by
  have hBridge1 : q11EdgeS001G037082E2AtanP5 = N3.frac (48052861428551367711137427332787741168190549460810862793700287566140387119883165525787285313367254787587890625) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_e0d656ceb58fa5e0
  have hBridge2 : q11EdgeS001G037082E2AtanP4 = N3.frac (5563849873659433111025134970636232695657321643953553985272881295356578585586575312890625) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_c6c7d3c4a26d9f4f
  have hBridge3 : q11EdgeS001G037082E2AtanDown = N3.frac (92933421215) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (92933421215 : Int) * (92933421215 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (8636620778724612076225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G037082E2AtanDown * q11EdgeS001G037082E2AtanDown) = N3.frac (8636620778724612076225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G037082E2AtanDown ^ 2) = (q11EdgeS001G037082E2AtanDown * q11EdgeS001G037082E2AtanDown) := pow_two q11EdgeS001G037082E2AtanDown
  have hBridge10 : (q11EdgeS001G037082E2AtanDown ^ 2) = N3.frac (8636620778724612076225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (5563849873659433111025134970636232695657321643953553985272881295356578585586575312890625 : Int) * (8636620778724612076225 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (48052861428551367711137427332787741168190549460810862793700287566140387119883165525787285313367254787587890625 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G037082E2AtanP4 * (q11EdgeS001G037082E2AtanDown ^ 2)) = N3.frac (48052861428551367711137427332787741168190549460810862793700287566140387119883165525787285313367254787587890625) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (48052861428551367711137427332787741168190549460810862793700287566140387119883165525787285313367254787587890625 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (48052861428551367711137427332787741168190549460810862793700287566140387119883165525787285313367254787587890625 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G037082E2AtanP4 * (q11EdgeS001G037082E2AtanDown ^ 2)) = q11EdgeS001G037082E2AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G037082E2AtanDown ^ 2) 4 q11EdgeS001G037082E2AtanP4 q11EdgeS001G037082E2AtanP5 q11EdgeS001G037082E2AtanP4_exact hBridge19
private theorem root158SharedFracBridge_5a0a4833ea4f875e : q11EdgeS001G037082E2AtanP6 = N3.frac (415014341491001188502622632967050443312796881281586255303400744659279885888227062233191551696707942431927048910629039035449462890625) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS001G037082E2AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G037082E2AtanP6_exact : (q11EdgeS001G037082E2AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS001G037082E2AtanP6 := by
  have hBridge1 : q11EdgeS001G037082E2AtanP6 = N3.frac (415014341491001188502622632967050443312796881281586255303400744659279885888227062233191551696707942431927048910629039035449462890625) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_5a0a4833ea4f875e
  have hBridge2 : q11EdgeS001G037082E2AtanP5 = N3.frac (48052861428551367711137427332787741168190549460810862793700287566140387119883165525787285313367254787587890625) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_e0d656ceb58fa5e0
  have hBridge3 : q11EdgeS001G037082E2AtanDown = N3.frac (92933421215) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (92933421215 : Int) * (92933421215 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (8636620778724612076225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G037082E2AtanDown * q11EdgeS001G037082E2AtanDown) = N3.frac (8636620778724612076225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G037082E2AtanDown ^ 2) = (q11EdgeS001G037082E2AtanDown * q11EdgeS001G037082E2AtanDown) := pow_two q11EdgeS001G037082E2AtanDown
  have hBridge10 : (q11EdgeS001G037082E2AtanDown ^ 2) = N3.frac (8636620778724612076225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (48052861428551367711137427332787741168190549460810862793700287566140387119883165525787285313367254787587890625 : Int) * (8636620778724612076225 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (415014341491001188502622632967050443312796881281586255303400744659279885888227062233191551696707942431927048910629039035449462890625 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G037082E2AtanP5 * (q11EdgeS001G037082E2AtanDown ^ 2)) = N3.frac (415014341491001188502622632967050443312796881281586255303400744659279885888227062233191551696707942431927048910629039035449462890625) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (415014341491001188502622632967050443312796881281586255303400744659279885888227062233191551696707942431927048910629039035449462890625 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (415014341491001188502622632967050443312796881281586255303400744659279885888227062233191551696707942431927048910629039035449462890625 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G037082E2AtanP5 * (q11EdgeS001G037082E2AtanDown ^ 2)) = q11EdgeS001G037082E2AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G037082E2AtanDown ^ 2) 5 q11EdgeS001G037082E2AtanP5 q11EdgeS001G037082E2AtanP6 q11EdgeS001G037082E2AtanP5_exact hBridge19
def q11EdgeS001G037082E2AtanSeries : QI := ⟨((2607446535874026501589140113910434165872301445108698086977408363697652375383087301607824965685745048401725154110624762668610767374783143162548196990382893425685 : Rat) / (9009 * 2 ^ 520)), ((2607446535902203790500751643926463262579682543229460660961416170481962147572421432212593479405026819867936420194303650566673700506438388829163705863642320215019 : Rat) / (9009 * 2 ^ 520))⟩
def q11EdgeS001G037082E2AtanShifted : QI := ⟨((4855534842745253395811585038227813886341055982378862332327874868502316324671484738975273743410933469742427247955456030872565962482113806548392513088933225115595316095747034649 : Rat) / (4295825958251953125 * 2 ^ 520)), ((4855534842758689374211556281197396329401765479077092525217273514572463271875392158136388947391623116863753411193217495937498497463355555699942777859035189128428663140155191783 : Rat) / (4295825958251953125 * 2 ^ 520))⟩
def q11EdgeS001G037082E2AtanPositive : QI := ⟨((18305838135701807555761412346668002127527667334854834032670508812100153882309309494472217000308264234622923414804635598472730717996376539707160994119579755015056256591990820377 : Rat) / (4295825958251953125 * 2 ^ 520)), ((18305838135715243534235108529603925425855748896499863827465706778652305756234354343471277377718478164406608028696807239917094098320881260558016354550236422792933195399030698471 : Rat) / (4295825958251953125 * 2 ^ 520))⟩
def q11EdgeS001G037082E2AtanValue : QI := ⟨((1365038879351 : Rat) / 1099511627776), ((682519439677 : Rat) / 549755813888)⟩
private theorem root158SharedFracBridge_6c4cf929b1c6aca5 : q11EdgeS001G037082E2AtanSeries.lo = N3.frac (2607446535874026501589140113910434165872301445108698086977408363697652375383087301607824965685745048401725154110624762668610767374783143162548196990382893425685) (((9009 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G037082E2AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_3d391c4d53b286b8 : q11EdgeS001G037082E2AtanSeries.hi = N3.frac (2607446535902203790500751643926463262579682543229460660961416170481962147572421432212593479405026819867936420194303650566673700506438388829163705863642320215019) (((9009 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G037082E2AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G037082E2AtanSeries_exact : atser q11EdgeS001G037082E2AtanRatio = q11EdgeS001G037082E2AtanSeries := by
  refine q11Atser082_exact q11EdgeS001G037082E2AtanRatio q11EdgeS001G037082E2AtanDown q11EdgeS001G037082E2AtanUp q11EdgeS001G037082E2AtanH0 q11EdgeS001G037082E2AtanP6 q11EdgeS001G037082E2AtanSeries
    q11EdgeS001G037082E2AtanDown_exact q11EdgeS001G037082E2AtanUp_exact q11EdgeS001G037082E2AtanH0_exact q11EdgeS001G037082E2AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G037082E2AtanDown = N3.frac (92933421215) (1099511627776) := rfl
  have hBridge5 : q11EdgeS001G037082E2AtanUp = N3.frac (2904169413) (34359738368) := rfl
  have hBridge6 : q11EdgeS001G037082E2AtanH0 = N3.frac (1785255918075089236800483412721233289287598530527805827340954074985893652680690240362249989883183994077367049156524545502593) (((693 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_ee76b4b3cf2658ea
  have hBridge7 : q11EdgeS001G037082E2AtanP6 = N3.frac (415014341491001188502622632967050443312796881281586255303400744659279885888227062233191551696707942431927048910629039035449462890625) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_5a0a4833ea4f875e
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt10 : (0 : Int) * 1099511627776 ≤ (92933421215 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 92933421215 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS001G037082E2AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((693 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt14 : (((693 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt15 : (92933421215 : Int) * (1785255918075089236800483412721233289287598530527805827340954074985893652680690240362249989883183994077367049156524545502593 : Int) * (((693 * 2 ^ 440 : Nat) : Int) : Int) = (165909940211043800042292203910043062647644341513355615222008448470634750007769500004524572494943426766938017277424906052678909143710495 : Int) * 1099511627776 * ((693 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS001G037082E2AtanDown * q11EdgeS001G037082E2AtanH0) = N3.frac (165909940211043800042292203910043062647644341513355615222008448470634750007769500004524572494943426766938017277424906052678909143710495) (((693 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (92933421215 : Int) * (415014341491001188502622632967050443312796881281586255303400744659279885888227062233191551696707942431927048910629039035449462890625 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (38568702608049064583179844281719244064540632567880004487465469025365519293827739984079209027609607142862247900563395375292102251659964599609375 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS001G037082E2AtanDown * q11EdgeS001G037082E2AtanP6) = N3.frac (38568702608049064583179844281719244064540632567880004487465469025365519293827739984079209027609607142862247900563395375292102251659964599609375) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (38568702608049064583179844281719244064540632567880004487465469025365519293827739984079209027609607142862247900563395375292102251659964599609375 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (38568702608049064583179844281719244064540632567880004487465469025365519293827739984079209027609607142862247900563395375292102251659964599609375 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS001G037082E2AtanDown * q11EdgeS001G037082E2AtanP6) / (13 : Rat)) = N3.frac (38568702608049064583179844281719244064540632567880004487465469025365519293827739984079209027609607142862247900563395375292102251659964599609375) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((693 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt30 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt32 : ((165909940211043800042292203910043062647644341513355615222008448470634750007769500004524572494943426766938017277424906052678909143710495 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (38568702608049064583179844281719244064540632567880004487465469025365519293827739984079209027609607142862247900563395375292102251659964599609375 : Int) * ((693 * 2 ^ 440 : Nat) : Int)) * (((9009 * 2 ^ 520 : Nat) : Int) : Int) = (2607446535874026501589140113910434165872301445108698086977408363697652375383087301607824965685745048401725154110624762668610767374783143162548196990382893425685 : Int) * ((693 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS001G037082E2AtanDown * q11EdgeS001G037082E2AtanH0) - ((q11EdgeS001G037082E2AtanDown * q11EdgeS001G037082E2AtanP6) / (13 : Rat))) = N3.frac (2607446535874026501589140113910434165872301445108698086977408363697652375383087301607824965685745048401725154110624762668610767374783143162548196990382893425685) (((9009 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((693 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt35 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt37 : ((165909940211043800042292203910043062647644341513355615222008448470634750007769500004524572494943426766938017277424906052678909143710495 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (38568702608049064583179844281719244064540632567880004487465469025365519293827739984079209027609607142862247900563395375292102251659964599609375 : Int) * ((693 * 2 ^ 440 : Nat) : Int)) * (((9009 * 2 ^ 520 : Nat) : Int) : Int) = (2607446535874079957810954869913946453136475907980971540294147445383872002523156458217566210933362982185437421026124769744200948240773298016268997701317952019435 : Int) * ((693 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS001G037082E2AtanDown * q11EdgeS001G037082E2AtanH0) + ((q11EdgeS001G037082E2AtanDown * q11EdgeS001G037082E2AtanP6) / (13 : Rat))) = N3.frac (2607446535874079957810954869913946453136475907980971540294147445383872002523156458217566210933362982185437421026124769744200948240773298016268997701317952019435) (((9009 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((2904169413 : Int) * 1099511627776 - (92933421215 : Int) * 34359738368) * (1099511627776 : Int) = (1 : Int) * 34359738368 * 1099511627776 := rfl
  have hBridge43 : (q11EdgeS001G037082E2AtanUp - q11EdgeS001G037082E2AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt47 : ((2607446535874079957810954869913946453136475907980971540294147445383872002523156458217566210933362982185437421026124769744200948240773298016268997701317952019435 : Int) * 1099511627776 + (1 : Int) * ((9009 * 2 ^ 520 : Nat) : Int)) * (((9009 * 2 ^ 520 : Nat) : Int) : Int) = (2607446535902203790500751643926463262579682543229460660961416170481962147572421432212593479405026819867936420194303650566673700506438388829163705863642320215019 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS001G037082E2AtanDown * q11EdgeS001G037082E2AtanH0) + ((q11EdgeS001G037082E2AtanDown * q11EdgeS001G037082E2AtanP6) / (13 : Rat))) + (q11EdgeS001G037082E2AtanUp - q11EdgeS001G037082E2AtanDown)) = N3.frac (2607446535902203790500751643926463262579682543229460660961416170481962147572421432212593479405026819867936420194303650566673700506438388829163705863642320215019) (((9009 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS001G037082E2AtanSeries.lo = N3.frac (2607446535874026501589140113910434165872301445108698086977408363697652375383087301607824965685745048401725154110624762668610767374783143162548196990382893425685) (((9009 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_6c4cf929b1c6aca5
  have hBridge52 : q11EdgeS001G037082E2AtanSeries.hi = N3.frac (2607446535902203790500751643926463262579682543229460660961416170481962147572421432212593479405026819867936420194303650566673700506438388829163705863642320215019) (((9009 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_3d391c4d53b286b8
  have hInt53 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt54 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt55 : (2607446535874026501589140113910434165872301445108698086977408363697652375383087301607824965685745048401725154110624762668610767374783143162548196990382893425685 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) = (2607446535874026501589140113910434165872301445108698086977408363697652375383087301607824965685745048401725154110624762668610767374783143162548196990382893425685 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS001G037082E2AtanDown * q11EdgeS001G037082E2AtanH0) - ((q11EdgeS001G037082E2AtanDown * q11EdgeS001G037082E2AtanP6) / (13 : Rat))) = q11EdgeS001G037082E2AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt58 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt59 : (2607446535902203790500751643926463262579682543229460660961416170481962147572421432212593479405026819867936420194303650566673700506438388829163705863642320215019 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) = (2607446535902203790500751643926463262579682543229460660961416170481962147572421432212593479405026819867936420194303650566673700506438388829163705863642320215019 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS001G037082E2AtanDown * q11EdgeS001G037082E2AtanH0) + ((q11EdgeS001G037082E2AtanDown * q11EdgeS001G037082E2AtanP6) / (13 : Rat))) + (q11EdgeS001G037082E2AtanUp - q11EdgeS001G037082E2AtanDown)) = q11EdgeS001G037082E2AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_4b4dedf8df47f3ab : q11EdgeS001G037082E2AtanShifted.lo = N3.frac (4855534842745253395811585038227813886341055982378862332327874868502316324671484738975273743410933469742427247955456030872565962482113806548392513088933225115595316095747034649) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G037082E2AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_f26de1536b0bd14c : q11EdgeS001G037082E2AtanShifted.hi = N3.frac (4855534842758689374211556281197396329401765479077092525217273514572463271875392158136388947391623116863753411193217495937498497463355555699942777859035189128428663140155191783) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G037082E2AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G037082E2AtanShifted_exact : atanS q11EdgeS001G037082E2AtanReduced = q11EdgeS001G037082E2AtanShifted := by
  refine q11AtanS082_exact q11EdgeS001G037082E2AtanReduced q11EdgeS001G037082E2AtanRatio q11EdgeS001G037082E2AtanIndex q11EdgeS001G037082E2AtanSeries q11EdgeS001G037082E2AtanShifted
    q11EdgeS001G037082E2AtanIndex_exact q11EdgeS001G037082E2AtanRatio_exact q11EdgeS001G037082E2AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt4 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge5 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt4
  have hBridge6 : (atTab 1).lo = N3.frac (244978663126864154172) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : (atTab 1).hi = N3.frac (244978663126864154174) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS001G037082E2AtanSeries.lo = N3.frac (2607446535874026501589140113910434165872301445108698086977408363697652375383087301607824965685745048401725154110624762668610767374783143162548196990382893425685) (((9009 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_6c4cf929b1c6aca5
  have hBridge9 : q11EdgeS001G037082E2AtanSeries.hi = N3.frac (2607446535902203790500751643926463262579682543229460660961416170481962147572421432212593479405026819867936420194303650566673700506438388829163705863642320215019) (((9009 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_3d391c4d53b286b8
  have hInt10 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt12 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt13 : ((244978663126864154172 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) + (2607446535874026501589140113910434165872301445108698086977408363697652375383087301607824965685745048401725154110624762668610767374783143162548196990382893425685 : Int) * 1000000000000000000000) * (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) = (4855534842745253395811585038227813886341055982378862332327874868502316324671484738975273743410933469742427247955456030872565962482113806548392513088933225115595316095747034649 : Int) * 1000000000000000000000 * ((9009 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge14 : ((atTab 1).lo + q11EdgeS001G037082E2AtanSeries.lo) = N3.frac (4855534842745253395811585038227813886341055982378862332327874868502316324671484738975273743410933469742427247955456030872565962482113806548392513088933225115595316095747034649) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge6 hBridge8).trans (N3.add hInt10 hInt11 hInt12 hInt13)
  have hInt15 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt17 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt18 : ((244978663126864154174 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) + (2607446535902203790500751643926463262579682543229460660961416170481962147572421432212593479405026819867936420194303650566673700506438388829163705863642320215019 : Int) * 1000000000000000000000) * (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) = (4855534842758689374211556281197396329401765479077092525217273514572463271875392158136388947391623116863753411193217495937498497463355555699942777859035189128428663140155191783 : Int) * 1000000000000000000000 * ((9009 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge19 : ((atTab 1).hi + q11EdgeS001G037082E2AtanSeries.hi) = N3.frac (4855534842758689374211556281197396329401765479077092525217273514572463271875392158136388947391623116863753411193217495937498497463355555699942777859035189128428663140155191783) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge7 hBridge9).trans (N3.add hInt15 hInt16 hInt17 hInt18)
  have hBridge20 : q11EdgeS001G037082E2AtanShifted.lo = N3.frac (4855534842745253395811585038227813886341055982378862332327874868502316324671484738975273743410933469742427247955456030872565962482113806548392513088933225115595316095747034649) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_4b4dedf8df47f3ab
  have hBridge21 : q11EdgeS001G037082E2AtanShifted.hi = N3.frac (4855534842758689374211556281197396329401765479077092525217273514572463271875392158136388947391623116863753411193217495937498497463355555699942777859035189128428663140155191783) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_f26de1536b0bd14c
  have hInt22 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt23 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt24 : (4855534842745253395811585038227813886341055982378862332327874868502316324671484738975273743410933469742427247955456030872565962482113806548392513088933225115595316095747034649 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) = (4855534842745253395811585038227813886341055982378862332327874868502316324671484738975273743410933469742427247955456030872565962482113806548392513088933225115595316095747034649 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((atTab 1).lo + q11EdgeS001G037082E2AtanSeries.lo) = q11EdgeS001G037082E2AtanShifted.lo := by simpa only [hBridge14, hBridge20] using N3.eq hInt22 hInt23 hInt24
  have hInt26 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt27 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt28 : (4855534842758689374211556281197396329401765479077092525217273514572463271875392158136388947391623116863753411193217495937498497463355555699942777859035189128428663140155191783 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) = (4855534842758689374211556281197396329401765479077092525217273514572463271875392158136388947391623116863753411193217495937498497463355555699942777859035189128428663140155191783 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge29 : ((atTab 1).hi + q11EdgeS001G037082E2AtanSeries.hi) = q11EdgeS001G037082E2AtanShifted.hi := by simpa only [hBridge19, hBridge21] using N3.eq hInt26 hInt27 hInt28
  simp only [q11QIFields082, q11EdgeS001G037082E2AtanIndex, add]
  exact ⟨hBridge25, hBridge29⟩
private theorem root158SharedFracBridge_85aea24c7f27ccbf : q11EdgeS001G037082E2AtanPositive.lo = N3.frac (18305838135701807555761412346668002127527667334854834032670508812100153882309309494472217000308264234622923414804635598472730717996376539707160994119579755015056256591990820377) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G037082E2AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_51d7022acdd47d1b : q11EdgeS001G037082E2AtanPositive.hi = N3.frac (18305838135715243534235108529603925425855748896499863827465706778652305756234354343471277377718478164406608028696807239917094098320881260558016354550236422792933195399030698471) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G037082E2AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G037082E2AtanPositive_exact : atanP q11EdgeS001G037082E2AtanMagnitude = q11EdgeS001G037082E2AtanPositive := by
  refine q11AtanP082_exact q11EdgeS001G037082E2AtanMagnitude q11EdgeS001G037082E2AtanReduced q11EdgeS001G037082E2AtanShifted q11EdgeS001G037082E2AtanPositive
    q11EdgeS001G037082E2AtanReduced_exact q11EdgeS001G037082E2AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G037082E2AtanMagnitude = N3.frac (31155056129733318961) (10647044418750000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (10647044418750000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 10647044418749999999 rfl
  have hInt7 : (1 : Int) * 10647044418750000000 < (31155056129733318961 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 20508011710983318960 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS001G037082E2AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS001G037082E2AtanShifted.lo = N3.frac (4855534842745253395811585038227813886341055982378862332327874868502316324671484738975273743410933469742427247955456030872565962482113806548392513088933225115595316095747034649) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_4b4dedf8df47f3ab
  have hBridge24 : q11EdgeS001G037082E2AtanShifted.hi = N3.frac (4855534842758689374211556281197396329401765479077092525217273514572463271875392158136388947391623116863753411193217495937498497463355555699942777859035189128428663140155191783) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_f26de1536b0bd14c
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt32 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt33 : ((157079632679489661923 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) - (4855534842758689374211556281197396329401765479077092525217273514572463271875392158136388947391623116863753411193217495937498497463355555699942777859035189128428663140155191783 : Int) * 100000000000000000000) * (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) = (18305838135701807555761412346668002127527667334854834032670508812100153882309309494472217000308264234622923414804635598472730717996376539707160994119579755015056256591990820377 : Int) * 100000000000000000000 * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS001G037082E2AtanShifted.hi) = N3.frac (18305838135701807555761412346668002127527667334854834032670508812100153882309309494472217000308264234622923414804635598472730717996376539707160994119579755015056256591990820377) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt42 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt43 : ((314159265358979323847 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) - (4855534842745253395811585038227813886341055982378862332327874868502316324671484738975273743410933469742427247955456030872565962482113806548392513088933225115595316095747034649 : Int) * 200000000000000000000) * (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) = (18305838135715243534235108529603925425855748896499863827465706778652305756234354343471277377718478164406608028696807239917094098320881260558016354550236422792933195399030698471 : Int) * 200000000000000000000 * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS001G037082E2AtanShifted.lo) = N3.frac (18305838135715243534235108529603925425855748896499863827465706778652305756234354343471277377718478164406608028696807239917094098320881260558016354550236422792933195399030698471) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS001G037082E2AtanPositive.lo = N3.frac (18305838135701807555761412346668002127527667334854834032670508812100153882309309494472217000308264234622923414804635598472730717996376539707160994119579755015056256591990820377) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_85aea24c7f27ccbf
  have hBridge46 : q11EdgeS001G037082E2AtanPositive.hi = N3.frac (18305838135715243534235108529603925425855748896499863827465706778652305756234354343471277377718478164406608028696807239917094098320881260558016354550236422792933195399030698471) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_51d7022acdd47d1b
  have hInt47 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt48 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt49 : (18305838135701807555761412346668002127527667334854834032670508812100153882309309494472217000308264234622923414804635598472730717996376539707160994119579755015056256591990820377 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) = (18305838135701807555761412346668002127527667334854834032670508812100153882309309494472217000308264234622923414804635598472730717996376539707160994119579755015056256591990820377 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS001G037082E2AtanShifted.hi) = q11EdgeS001G037082E2AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt52 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt53 : (18305838135715243534235108529603925425855748896499863827465706778652305756234354343471277377718478164406608028696807239917094098320881260558016354550236422792933195399030698471 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) = (18305838135715243534235108529603925425855748896499863827465706778652305756234354343471277377718478164406608028696807239917094098320881260558016354550236422792933195399030698471 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS001G037082E2AtanShifted.lo) = q11EdgeS001G037082E2AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS001G037082E2AtanValue_exact : atanI q11EdgeS001G037082E2AtanArgument = q11EdgeS001G037082E2AtanValue := by
  refine q11AtanI082_exact q11EdgeS001G037082E2AtanArgument q11EdgeS001G037082E2AtanMagnitude q11EdgeS001G037082E2AtanPositive q11EdgeS001G037082E2AtanValue
    q11EdgeS001G037082E2AtanMagnitude_exact q11EdgeS001G037082E2AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G037082E2AtanArgument = N3.frac (31155056129733318961) (10647044418750000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (10647044418750000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 10647044418749999999 rfl
  have hInt7 : (0 : Int) * 10647044418750000000 ≤ (31155056129733318961 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 31155056129733318961 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS001G037082E2AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS001G037082E2AtanPositive.lo = N3.frac (18305838135701807555761412346668002127527667334854834032670508812100153882309309494472217000308264234622923414804635598472730717996376539707160994119579755015056256591990820377) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_85aea24c7f27ccbf
  have hBridge10 : q11EdgeS001G037082E2AtanPositive.hi = N3.frac (18305838135715243534235108529603925425855748896499863827465706778652305756234354343471277377718478164406608028696807239917094098320881260558016354550236422792933195399030698471) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_51d7022acdd47d1b
  have hInt11 : 0 < ((4295825958251953125 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt12 : (1365038879351 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) ≤ (18305838135701807555761412346668002127527667334854834032670508812100153882309309494472217000308264234622923414804635598472730717996376539707160994119579755015056256591990820377 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 14737058928636574425255425198730990091800961307411086252578505314561175692131349624299552221666962461572582684576906106424001949861901542765664877072224681672957197164899991552 rfl
  have hInt13 : (18305838135701807555761412346668002127527667334854834032670508812100153882309309494472217000308264234622923414804635598472730717996376539707160994119579755015056256591990820377 : Int) * 1099511627776 < ((1365038879351 : Int)+1) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 7929064631596628218987790628930289358902788989899091648980653027858993773506908172137909215072814313586384075688233437017182249039210243053475454119510327042802835100008447 rfl
  have hBridge14 : (rdn q11EdgeS001G037082E2AtanPositive.lo) = N3.frac (1365038879351) 1099511627776 := root129_rdn_cert (1365038879351 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((4295825958251953125 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt16 : ((1365038879354 : Int)-1) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) < (18305838135715243534235108529603925425855748896499863827465706778652305756234354343471277377718478164406608028696807239917094098320881260558016354550236422792933195399030698471 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 20097504477218417461499670202966465100031089896484316045242674277898457082636420165389184751729297387948975349521467343920409360485105794721333061058086813317128443444330495 rfl
  have hInt17 : (18305838135715243534235108529603925425855748896499863827465706778652305756234354343471277377718478164406608028696807239917094098320881260558016354550236422792933195399030698471 : Int) * 1099511627776 ≤ (1365038879354 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 14724890488790952636012913319156953916059833006504501028182243293311136228822220112306300946130305978498220093303072872517098722750455647213997019465286105186682871556555669504 rfl
  have hBridge18 : (rup q11EdgeS001G037082E2AtanPositive.hi) = N3.frac (1365038879354) 1099511627776 := root129_rup_cert (1365038879354 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS001G037082E2AtanValue.lo = N3.frac (1365038879351) (1099511627776) := rfl
  have hBridge20 : q11EdgeS001G037082E2AtanValue.hi = N3.frac (682519439677) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1365038879351 : Int) * 1099511627776 = (1365038879351 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS001G037082E2AtanPositive.lo) = q11EdgeS001G037082E2AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1365038879354 : Int) * 549755813888 = (682519439677 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS001G037082E2AtanPositive.hi) = q11EdgeS001G037082E2AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS001G037082E2 : EV := ⟨⟨((-630637343401 : Rat) / 1099511627776), ((-315318671645 : Rat) / 549755813888)⟩, ⟨((-238495141487 : Rat) / 274877906944), ((-1907961131341 : Rat) / 2199023255552)⟩, ⟨((1365038879351 : Rat) / 1099511627776), ((682519439677 : Rat) / 549755813888)⟩⟩
theorem q11EdgeS001G037082E2AtU_exact : edge q11EdgeS001G037082E2U q11EdgeS001G037082Y = q11EdgeS001G037082E2 := by
  refine q11Edge082_exact q11EdgeS001G037082E2U q11EdgeS001G037082Y q11EdgeS001G037082E2LogArgument q11EdgeS001G037082E2AtanArgument q11EdgeS001G037082E2LogValue q11EdgeS001G037082E2AtanValue q11EdgeS001G037082E2
    q11EdgeS001G037082E2LogArgument_exact q11EdgeS001G037082E2AtanArgument_exact q11EdgeS001G037082E2LogValue_exact q11EdgeS001G037082E2AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G037082E2U = N3.frac (31155056129733318961) (78401692340371445000) := rfl
  have hBridge5 : q11EdgeS001G037082Y = N3.frac (2129408883750000) (15680338468074289) := rfl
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
  have hInt17 : 0 < (78401692340371445000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 78401692340371444999 rfl
  have hInt18 : (0 : Int) * 78401692340371445000 ≤ (31155056129733318961 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 31155056129733318961 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS001G037082E2U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (15680338468074289 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 15680338468074288 rfl
  have hInt22 : (0 : Int) * 15680338468074289 ≤ (2129408883750000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2129408883750000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS001G037082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS001G037082E2LogValue.lo = N3.frac (-238495141487) (137438953472) := rfl
  have hBridge25 : q11EdgeS001G037082E2LogValue.hi = N3.frac (-1907961131341) (1099511627776) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (-238495141487 : Int) * (274877906944 : Int) = (-238495141487 : Int) * 2 * 137438953472 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G037082E2LogValue.lo) = N3.frac (-238495141487) (274877906944) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (-1907961131341 : Int) * (2199023255552 : Int) = (-1907961131341 : Int) * 2 * 1099511627776 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G037082E2LogValue.hi) = N3.frac (-1907961131341) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS001G037082E2AtanValue.lo = N3.frac (1365038879351) (1099511627776) := rfl
  have hBridge37 : q11EdgeS001G037082E2AtanValue.hi = N3.frac (682519439677) (549755813888) := rfl
  have hInt38 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((-238495141487 : Int) * 1 - (1 : Int) * 274877906944) * (274877906944 : Int) = (-513373048431 : Int) * 274877906944 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G037082E2LogValue.lo) - (1 : Rat)) = N3.frac (-513373048431) (274877906944) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (78401692340371445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (21550893091388739633104814080000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (31155056129733318961 : Int) * (-513373048431 : Int) * (21550893091388739633104814080000 : Int) = (-15994166139360106574079823600191 : Int) * 78401692340371445000 * 274877906944 := rfl
  have hBridge47 : (q11EdgeS001G037082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G037082E2LogValue.lo) - (1 : Rat))) = N3.frac (-15994166139360106574079823600191) (21550893091388739633104814080000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (15680338468074289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (1077544654569436981655240704 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (2129408883750000 : Int) * (1365038879351 : Int) * (1077544654569436981655240704 : Int) = (181670369772135239652890625 : Int) * 15680338468074289 * 1099511627776 := rfl
  have hBridge52 : (q11EdgeS001G037082Y * q11EdgeS001G037082E2AtanValue.lo) = N3.frac (181670369772135239652890625) (1077544654569436981655240704) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (21550893091388739633104814080000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (1077544654569436981655240704 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (21550893091388739633104814080000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-15994166139360106574079823600191 : Int) * 1077544654569436981655240704 + (181670369772135239652890625 : Int) * 21550893091388739633104814080000) * (21550893091388739633104814080000 : Int) = (-12360758743917401781022011100191 : Int) * 21550893091388739633104814080000 * 1077544654569436981655240704 := rfl
  have hBridge57 : ((q11EdgeS001G037082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G037082E2LogValue.lo) - (1 : Rat))) + (q11EdgeS001G037082Y * q11EdgeS001G037082E2AtanValue.lo)) = N3.frac (-12360758743917401781022011100191) (21550893091388739633104814080000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((-1907961131341 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-4106984386893 : Int) * 2199023255552 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G037082E2LogValue.hi) - (1 : Rat)) = N3.frac (-4106984386893) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (78401692340371445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (172407144731109917064838512640000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (31155056129733318961 : Int) * (-4106984386893 : Int) * (172407144731109917064838512640000 : Int) = (-127953329097589796440636596778173 : Int) * 78401692340371445000 * 2199023255552 := rfl
  have hBridge67 : (q11EdgeS001G037082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G037082E2LogValue.hi) - (1 : Rat))) = N3.frac (-127953329097589796440636596778173) (172407144731109917064838512640000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (15680338468074289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (538772327284718490827620352 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (2129408883750000 : Int) * (682519439677 : Int) * (538772327284718490827620352 : Int) = (90835184886267251909296875 : Int) * 15680338468074289 * 549755813888 := rfl
  have hBridge72 : (q11EdgeS001G037082Y * q11EdgeS001G037082E2AtanValue.hi) = N3.frac (90835184886267251909296875) (538772327284718490827620352) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (172407144731109917064838512640000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (538772327284718490827620352 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (172407144731109917064838512640000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-127953329097589796440636596778173 : Int) * 538772327284718490827620352 + (90835184886267251909296875 : Int) * 172407144731109917064838512640000) * (172407144731109917064838512640000 : Int) = (-98886069933984275829661596778173 : Int) * 172407144731109917064838512640000 * 538772327284718490827620352 := rfl
  have hBridge77 : ((q11EdgeS001G037082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G037082E2LogValue.hi) - (1 : Rat))) + (q11EdgeS001G037082Y * q11EdgeS001G037082E2AtanValue.hi)) = N3.frac (-98886069933984275829661596778173) (172407144731109917064838512640000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (21550893091388739633104814080000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-630637343401 : Int) * 21550893091388739633104814080000 ≤ (-12360758743917401781022011100191 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1311500842786455139072851574784 rfl
  have hInt80 : (-12360758743917401781022011100191 : Int) * 1099511627776 < ((-630637343401 : Int)+1) * 21550893091388739633104814080000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 20239392248602284494031962505215 rfl
  have hBridge81 : (rdn ((q11EdgeS001G037082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G037082E2LogValue.lo) - (1 : Rat))) + (q11EdgeS001G037082Y * q11EdgeS001G037082E2AtanValue.lo))) = N3.frac (-630637343401) 1099511627776 := root129_rdn_cert (-630637343401 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (172407144731109917064838512640000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-630637343290 : Int)-1) * 172407144731109917064838512640000 < (-98886069933984275829661596778173 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 127662676813309024425170280906751 rfl
  have hInt84 : (-98886069933984275829661596778173 : Int) * 1099511627776 ≤ (-630637343290 : Int) * 172407144731109917064838512640000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 44744467917800892639668231733248 rfl
  have hBridge85 : (rup ((q11EdgeS001G037082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G037082E2LogValue.hi) - (1 : Rat))) + (q11EdgeS001G037082Y * q11EdgeS001G037082E2AtanValue.hi))) = N3.frac (-630637343290) 1099511627776 := root129_rup_cert (-630637343290 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS001G037082E2.g.lo = N3.frac (-630637343401) (1099511627776) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-630637343401 : Int) * 1099511627776 = (-630637343401 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS001G037082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G037082E2LogValue.lo) - (1 : Rat))) + (q11EdgeS001G037082Y * q11EdgeS001G037082E2AtanValue.lo))) = q11EdgeS001G037082E2.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS001G037082E2.g.hi = N3.frac (-315318671645) (549755813888) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-630637343290 : Int) * 549755813888 = (-315318671645 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS001G037082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G037082E2LogValue.hi) - (1 : Rat))) + (q11EdgeS001G037082Y * q11EdgeS001G037082E2AtanValue.hi))) = q11EdgeS001G037082E2.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS001G037082E2.l.lo = N3.frac (-238495141487) (274877906944) := rfl
  have hInt97 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (-238495141487 : Int) * 274877906944 = (-238495141487 : Int) * 274877906944 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G037082E2LogValue.lo) = q11EdgeS001G037082E2.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS001G037082E2.l.hi = N3.frac (-1907961131341) (2199023255552) := rfl
  have hInt102 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (-1907961131341 : Int) * 2199023255552 = (-1907961131341 : Int) * 2199023255552 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G037082E2LogValue.hi) = q11EdgeS001G037082E2.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS001G037082E2.a.lo = N3.frac (1365038879351) (1099511627776) := rfl
  have hInt107 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (1365038879351 : Int) * 1099511627776 = (1365038879351 : Int) * 1099511627776 := rfl
  have hBridge110 : q11EdgeS001G037082E2AtanValue.lo = q11EdgeS001G037082E2.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS001G037082E2.a.hi = N3.frac (682519439677) (549755813888) := rfl
  have hInt112 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (682519439677 : Int) * 549755813888 = (682519439677 : Int) * 549755813888 := rfl
  have hBridge115 : q11EdgeS001G037082E2AtanValue.hi = q11EdgeS001G037082E2.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS001G037082E2_exact : edge (q11EdgeS001G037082X - 2) q11EdgeS001G037082Y = q11EdgeS001G037082E2 := by
  rw [q11EdgeS001G037082E2U_exact]
  exact q11EdgeS001G037082E2AtU_exact

end Li2Lean.P0.Q11Data
end
