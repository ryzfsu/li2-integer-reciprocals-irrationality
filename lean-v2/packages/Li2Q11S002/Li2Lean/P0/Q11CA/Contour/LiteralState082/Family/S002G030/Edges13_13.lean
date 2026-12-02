/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S002G030.Coordinates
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
def q11EdgeS002G030082F04U : Rat := ((2168060855776530389581 : Rat) / 314755472843930845000)
def q11EdgeS002G030082F04LogArgument : Rat := ((4704184100956979351422587599452819633355561 : Rat) / 99071007685206487618886951142414025000000)
def q11EdgeS002G030082F04AtanArgument : Rat := ((2168060855776530389581 : Rat) / 60796600287500000000)
theorem q11EdgeS002G030082F04U_exact : q11EdgeS002G030082X + frequencyEdge 4 = q11EdgeS002G030082F04U := by
  have hBridge1 : q11EdgeS002G030082X = N3.frac (751661227978841587081) (314755472843930845000) := rfl
  have hBridge2 : frequencyEdge 4 = N3.frac (9) (2) := by simp only [frequencyEdge, frequencyEdge2Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (314755472843930845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (314755472843930845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((751661227978841587081 : Int) * 2 + (9 : Int) * 314755472843930845000) * (314755472843930845000 : Int) = (2168060855776530389581 : Int) * 314755472843930845000 * 2 := rfl
  have hBridge7 : (q11EdgeS002G030082X + frequencyEdge 4) = N3.frac (2168060855776530389581) (314755472843930845000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge2).trans (N3.add hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS002G030082F04U = N3.frac (2168060855776530389581) (314755472843930845000) := rfl
  have hInt9 : (314755472843930845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (314755472843930845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (2168060855776530389581 : Int) * 314755472843930845000 = (2168060855776530389581 : Int) * 314755472843930845000 := rfl
  have hBridge12 : (q11EdgeS002G030082X + frequencyEdge 4) = q11EdgeS002G030082F04U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS002G030082F04LogArgument_exact : q11EdgeS002G030082F04U ^ 2 + q11EdgeS002G030082Y ^ 2 = q11EdgeS002G030082F04LogArgument := by
  have hBridge1 : q11EdgeS002G030082F04U = N3.frac (2168060855776530389581) (314755472843930845000) := rfl
  have hInt2 : (314755472843930845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (314755472843930845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (99071007685206487618886951142414025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2168060855776530389581 : Int) * (2168060855776530389581 : Int) * (99071007685206487618886951142414025000000 : Int) = (4700487874350461306339931349452819633355561 : Int) * 314755472843930845000 * 314755472843930845000 := rfl
  have hBridge6 : (q11EdgeS002G030082F04U * q11EdgeS002G030082F04U) = N3.frac (4700487874350461306339931349452819633355561) (99071007685206487618886951142414025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G030082F04U ^ 2) = (q11EdgeS002G030082F04U * q11EdgeS002G030082F04U) := pow_two q11EdgeS002G030082F04U
  have hBridge8 : (q11EdgeS002G030082F04U ^ 2) = N3.frac (4700487874350461306339931349452819633355561) (99071007685206487618886951142414025000000) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G030082Y = N3.frac (12159320057500000) (62951094568786169) := rfl
  have hInt10 : (62951094568786169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (62951094568786169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3962840307408259504755478045696561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (12159320057500000 : Int) * (12159320057500000 : Int) * (3962840307408259504755478045696561 : Int) = (147849064260721803306250000000000 : Int) * 62951094568786169 * 62951094568786169 := rfl
  have hBridge14 : (q11EdgeS002G030082Y * q11EdgeS002G030082Y) = N3.frac (147849064260721803306250000000000) (3962840307408259504755478045696561) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS002G030082Y ^ 2) = (q11EdgeS002G030082Y * q11EdgeS002G030082Y) := pow_two q11EdgeS002G030082Y
  have hBridge16 : (q11EdgeS002G030082Y ^ 2) = N3.frac (147849064260721803306250000000000) (3962840307408259504755478045696561) := hBridge15.trans hBridge14
  have hInt17 : (99071007685206487618886951142414025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (3962840307408259504755478045696561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (99071007685206487618886951142414025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((4700487874350461306339931349452819633355561 : Int) * 3962840307408259504755478045696561 + (147849064260721803306250000000000 : Int) * 99071007685206487618886951142414025000000) * (99071007685206487618886951142414025000000 : Int) = (4704184100956979351422587599452819633355561 : Int) * 99071007685206487618886951142414025000000 * 3962840307408259504755478045696561 := rfl
  have hBridge21 : ((q11EdgeS002G030082F04U ^ 2) + (q11EdgeS002G030082Y ^ 2)) = N3.frac (4704184100956979351422587599452819633355561) (99071007685206487618886951142414025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS002G030082F04LogArgument = N3.frac (4704184100956979351422587599452819633355561) (99071007685206487618886951142414025000000) := rfl
  have hInt23 : (99071007685206487618886951142414025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (99071007685206487618886951142414025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (4704184100956979351422587599452819633355561 : Int) * 99071007685206487618886951142414025000000 = (4704184100956979351422587599452819633355561 : Int) * 99071007685206487618886951142414025000000 := rfl
  have hBridge26 : ((q11EdgeS002G030082F04U ^ 2) + (q11EdgeS002G030082Y ^ 2)) = q11EdgeS002G030082F04LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS002G030082F04AtanArgument_exact : q11EdgeS002G030082F04U / q11EdgeS002G030082Y = q11EdgeS002G030082F04AtanArgument := by
  have hBridge1 : q11EdgeS002G030082F04U = N3.frac (2168060855776530389581) (314755472843930845000) := rfl
  have hBridge2 : q11EdgeS002G030082Y = N3.frac (12159320057500000) (62951094568786169) := rfl
  have hInt3 : (314755472843930845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (62951094568786169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (60796600287500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (12159320057500000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (2168060855776530389581 : Int) * 62951094568786169 * (60796600287500000000 : Int) = (2168060855776530389581 : Int) * 314755472843930845000 * (12159320057500000 : Int) := rfl
  have hBridge8 : (q11EdgeS002G030082F04U / q11EdgeS002G030082Y) = N3.frac (2168060855776530389581) (60796600287500000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS002G030082F04AtanArgument = N3.frac (2168060855776530389581) (60796600287500000000) := rfl
  have hInt10 : (60796600287500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (60796600287500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (2168060855776530389581 : Int) * 60796600287500000000 = (2168060855776530389581 : Int) * 60796600287500000000 := rfl
  have hBridge13 : (q11EdgeS002G030082F04U / q11EdgeS002G030082Y) = q11EdgeS002G030082F04AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS002G030082F04LogK : Int := 6
def q11EdgeS002G030082F04LogDown : Rat := ((815750938243 : Rat) / 1099511627776)
def q11EdgeS002G030082F04LogUp : Rat := ((203937734561 : Rat) / 274877906944)
def q11EdgeS002G030082F04LogY : Rat := ((-283760689533 : Rat) / 1915262566019)
theorem q11EdgeS002G030082F04LogK_exact : logRed q11EdgeS002G030082F04LogArgument = q11EdgeS002G030082F04LogK := by
  have hBridge1 : q11EdgeS002G030082F04LogArgument = N3.frac (4704184100956979351422587599452819633355561) (99071007685206487618886951142414025000000) := rfl
  have hInt2 : (99071007685206487618886951142414025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (-2106231247732175585507051720619576697959 : Int) * 4704184100956979351422587599452819633355561 + (100010081455949313407517693614644973698534 : Int) * 99071007685206487618886951142414025000000 = 1 := rfl
  have hBridge4 : q11EdgeS002G030082F04LogArgument.num = (4704184100956979351422587599452819633355561 : Int) ∧ q11EdgeS002G030082F04LogArgument.den = (99071007685206487618886951142414025000000 : Nat) := N3.canonical hInt2 (-2106231247732175585507051720619576697959) (100010081455949313407517693614644973698534) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 141 ≤ 4704184100956979351422587599452819633355561 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (4704184100956979351422587599452819633355561 : Nat) < 2 ^ (141 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 4704184100956979351422587599452819633355561 = 141 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 136 ≤ 99071007685206487618886951142414025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (99071007685206487618886951142414025000000 : Nat) < 2 ^ (136 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 99071007685206487618886951142414025000000 = 136 := N3.log2 hInt8 hInt9
  have hBridge11 : (32 : Rat) = N3.frac (32) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (32 : Int)
  have hInt12 : 0 ≤ (5 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5 rfl
  have hInt13 : ((2 : Int) ^ 5) = 32 := rfl
  have hBridge14 : pow2z (5 : Int) = (32 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (5 : Int) = (32 : Rat) := hBridge14
  have hBridge16 : pow2z (5 : Int) = N3.frac (32) (1) := hBridge15.trans hBridge11
  have hInt17 : (99071007685206487618886951142414025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (3170272245926607603804382436557248800000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (4704184100956979351422587599452819633355561 : Int) * 1 * (3170272245926607603804382436557248800000000 : Int) = (4704184100956979351422587599452819633355561 : Int) * 99071007685206487618886951142414025000000 * (32 : Int) := rfl
  have hBridge22 : (q11EdgeS002G030082F04LogArgument / pow2z (5 : Int)) = N3.frac (4704184100956979351422587599452819633355561) (3170272245926607603804382436557248800000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt40 : 0 < (3170272245926607603804382436557248800000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3170272245926607603804382436557248799999999 rfl
  have hInt41 : (4 : Int) * 3170272245926607603804382436557248800000000 < (4704184100956979351422587599452819633355561 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1431463319164507639050233052129463700066682 rfl
  have hBridge42 : ((4 : Rat) / (3 : Rat)) < (q11EdgeS002G030082F04LogArgument / pow2z (5 : Int)) := by simpa only [hBridge30, hBridge22] using N3.lt hInt39 hInt40 hInt41
  have hInt43 : (141 : Int) - 136 = 5 := rfl
  have he : (Nat.log2 q11EdgeS002G030082F04LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS002G030082F04LogArgument.den : Int) = 5 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 4704184100956979351422587599452819633355561 : Int) - (Nat.log2 99071007685206487618886951142414025000000 : Int)) = 5
    rw [hBridge7, hBridge10]
    exact hInt43
  exact root129_logRed_upper q11EdgeS002G030082F04LogArgument (5) he hBridge42
theorem q11EdgeS002G030082F04LogDown_exact : rdn (q11EdgeS002G030082F04LogArgument / pow2z q11EdgeS002G030082F04LogK) = q11EdgeS002G030082F04LogDown := by
  have hBridge1 : (64 : Rat) = N3.frac (64) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (64 : Int)
  have hInt2 : 0 ≤ (6 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6 rfl
  have hInt3 : ((2 : Int) ^ 6) = 64 := rfl
  have hBridge4 : pow2z (6 : Int) = (64 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (6 : Int) = (64 : Rat) := hBridge4
  have hBridge6 : pow2z (6 : Int) = N3.frac (64) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS002G030082F04LogK = pow2z (6 : Int) := by simp only [q11EdgeS002G030082F04LogK]
  have hBridge8 : pow2z q11EdgeS002G030082F04LogK = N3.frac (64) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G030082F04LogArgument = N3.frac (4704184100956979351422587599452819633355561) (99071007685206487618886951142414025000000) := rfl
  have hInt10 : (99071007685206487618886951142414025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (6340544491853215207608764873114497600000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (64 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (4704184100956979351422587599452819633355561 : Int) * 1 * (6340544491853215207608764873114497600000000 : Int) = (4704184100956979351422587599452819633355561 : Int) * 99071007685206487618886951142414025000000 * (64 : Int) := rfl
  have hBridge15 : (q11EdgeS002G030082F04LogArgument / pow2z q11EdgeS002G030082F04LogK) = N3.frac (4704184100956979351422587599452819633355561) (6340544491853215207608764873114497600000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (6340544491853215207608764873114497600000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (815750938243 : Int) * 6340544491853215207608764873114497600000000 ≤ (4704184100956979351422587599452819633355561 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 441510587624055014789739218132663291662336 rfl
  have hInt18 : (4704184100956979351422587599452819633355561 : Int) * 1099511627776 < ((815750938243 : Int)+1) * 6340544491853215207608764873114497600000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5899033904229160192819025654981834308337663 rfl
  have hBridge19 : (rdn (q11EdgeS002G030082F04LogArgument / pow2z q11EdgeS002G030082F04LogK)) = N3.frac (815750938243) 1099511627776 := root129_rdn_cert (815750938243 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS002G030082F04LogDown = N3.frac (815750938243) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (815750938243 : Int) * 1099511627776 = (815750938243 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS002G030082F04LogArgument / pow2z q11EdgeS002G030082F04LogK)) = q11EdgeS002G030082F04LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS002G030082F04LogUp_exact : rup (q11EdgeS002G030082F04LogArgument / pow2z q11EdgeS002G030082F04LogK) = q11EdgeS002G030082F04LogUp := by
  have hBridge1 : (64 : Rat) = N3.frac (64) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (64 : Int)
  have hInt2 : 0 ≤ (6 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6 rfl
  have hInt3 : ((2 : Int) ^ 6) = 64 := rfl
  have hBridge4 : pow2z (6 : Int) = (64 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (6 : Int) = (64 : Rat) := hBridge4
  have hBridge6 : pow2z (6 : Int) = N3.frac (64) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS002G030082F04LogK = pow2z (6 : Int) := by simp only [q11EdgeS002G030082F04LogK]
  have hBridge8 : pow2z q11EdgeS002G030082F04LogK = N3.frac (64) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G030082F04LogArgument = N3.frac (4704184100956979351422587599452819633355561) (99071007685206487618886951142414025000000) := rfl
  have hInt10 : (99071007685206487618886951142414025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (6340544491853215207608764873114497600000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (64 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (4704184100956979351422587599452819633355561 : Int) * 1 * (6340544491853215207608764873114497600000000 : Int) = (4704184100956979351422587599452819633355561 : Int) * 99071007685206487618886951142414025000000 * (64 : Int) := rfl
  have hBridge15 : (q11EdgeS002G030082F04LogArgument / pow2z q11EdgeS002G030082F04LogK) = N3.frac (4704184100956979351422587599452819633355561) (6340544491853215207608764873114497600000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (6340544491853215207608764873114497600000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((815750938244 : Int)-1) * 6340544491853215207608764873114497600000000 < (4704184100956979351422587599452819633355561 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 441510587624055014789739218132663291662335 rfl
  have hInt18 : (4704184100956979351422587599452819633355561 : Int) * 1099511627776 ≤ (815750938244 : Int) * 6340544491853215207608764873114497600000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5899033904229160192819025654981834308337664 rfl
  have hBridge19 : (rup (q11EdgeS002G030082F04LogArgument / pow2z q11EdgeS002G030082F04LogK)) = N3.frac (815750938244) 1099511627776 := root129_rup_cert (815750938244 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS002G030082F04LogUp = N3.frac (203937734561) (274877906944) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (815750938244 : Int) * 274877906944 = (203937734561 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS002G030082F04LogArgument / pow2z q11EdgeS002G030082F04LogK)) = q11EdgeS002G030082F04LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS002G030082F04LogY_exact : logCoordinate q11EdgeS002G030082F04LogDown = q11EdgeS002G030082F04LogY := by
  have hBridge1 : q11EdgeS002G030082F04LogDown = N3.frac (815750938243) (1099511627776) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((815750938243 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-283760689533 : Int) * 1099511627776 * 1 := rfl
  have hBridge7 : (q11EdgeS002G030082F04LogDown - (1 : Rat)) = N3.frac (-283760689533) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((815750938243 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (1915262566019 : Int) * 1099511627776 * 1 := rfl
  have hBridge13 : (q11EdgeS002G030082F04LogDown + (1 : Rat)) = N3.frac (1915262566019) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1915262566019 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1915262566019 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-283760689533 : Int) * 1099511627776 * (1915262566019 : Int) = (-283760689533 : Int) * 1099511627776 * (1915262566019 : Int) := rfl
  have hBridge19 : ((q11EdgeS002G030082F04LogDown - (1 : Rat)) / (q11EdgeS002G030082F04LogDown + (1 : Rat))) = N3.frac (-283760689533) (1915262566019) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS002G030082F04LogDown = ((q11EdgeS002G030082F04LogDown - (1 : Rat)) / (q11EdgeS002G030082F04LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS002G030082F04LogDown = N3.frac (-283760689533) (1915262566019) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS002G030082F04LogY = N3.frac (-283760689533) (1915262566019) := rfl
  have hInt23 : (1915262566019 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1915262566019 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-283760689533 : Int) * 1915262566019 = (-283760689533 : Int) * 1915262566019 := rfl
  have hBridge26 : logCoordinate q11EdgeS002G030082F04LogDown = q11EdgeS002G030082F04LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS002G030082F04LogH0 : Rat := ((257603795804217120075858783680209580284479463482003701068000366287201735793392507225967647090827729810257966300449816409926892 : Rat) / 255707775258188390186232396533776698825200001900953017281769366539249911708570367710194991678699720626306391557029193728153385)
def q11EdgeS002G030082F04LogH1 : Rat := ((70641486968280109177025014001888705460148236988850781939424152653414584215347554806778188021858535489 : Rat) / 209126248914794246373008137357334230729403125417064238506312314120761105056676323525479179370067072355)
def q11EdgeS002G030082F04LogH2 : Rat := ((3861300863427226425467469434007721559773649276313819386147309442112567260512 : Rat) / 19003371216318416297546586667244688738521977189839518775241176295749191204185)
def q11EdgeS002G030082F04LogH3 : Rat := ((150587489050304388783950467454010065711525351373415 : Rat) / 1036105566257259874287394344935544487298963981786717)
def q11EdgeS002G030082F04LogH4 : Rat := ((41075218825048720210414772 : Rat) / 363154838982574749017327739)
def q11EdgeS002G030082F04LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS002G030082F04LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS002G030082F04LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS002G030082F04LogP1 : Rat := ((80520128924243615758089 : Rat) / 3668230696793684333508361)
def q11EdgeS002G030082F04LogP2 : Rat := ((6483491161976813342274547900370061278168931921 : Rat) / 13455916444899478886849277206955123211674856906321)
def q11EdgeS002G030082F04LogP3 : Rat := ((522051544241567057633118249215829505246261020652219491659741846058969 : Rat) / 49359405756671211162458666668168022697459681012570178636990068300647249881)
def q11EdgeS002G030082F04LogP4 : Rat := ((42035657647431449263121962200286374920347766486572081716367117521907055409189048069932750241 : Rat) / 181061687372116230625981071305051282016799242785337003035768237333992298750369111277471150969755041)
def q11EdgeS002G030082F04LogP5 : Rat := ((3384716573186547380723293877898809015559290356093348732745087709504491127507244867248325735457484999921209912449449 : Rat) / 664176039631658156327876354633186230714805199742735109822777575426623147294987968078428549814804469159237380667608295397801)
def q11EdgeS002G030082F04LogP6 : Rat := ((272537814845004846892167378408923438702093032399342013255953030708967827744239212671450305161358265355911435667981537770854349837025342961 : Rat) / 2436350936651707099767958049730325197635093880064057696463997395542183855856057845580596591342811102696138246358029928092546017811132677008454514161)
theorem q11EdgeS002G030082F04LogH6_exact : hsum (q11EdgeS002G030082F04LogY ^ 2) 6 0 = q11EdgeS002G030082F04LogH6 := by
  have hBridge1 : q11EdgeS002G030082F04LogY = N3.frac (-283760689533) (1915262566019) := rfl
  have hInt2 : (1915262566019 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1915262566019 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3668230696793684333508361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-283760689533 : Int) * (-283760689533 : Int) * (3668230696793684333508361 : Int) = (80520128924243615758089 : Int) * 1915262566019 * 1915262566019 := rfl
  have hBridge6 : (q11EdgeS002G030082F04LogY * q11EdgeS002G030082F04LogY) = N3.frac (80520128924243615758089) (3668230696793684333508361) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G030082F04LogY ^ 2) = (q11EdgeS002G030082F04LogY * q11EdgeS002G030082F04LogY) := pow_two q11EdgeS002G030082F04LogY
  have hBridge8 : (q11EdgeS002G030082F04LogY ^ 2) = N3.frac (80520128924243615758089) (3668230696793684333508361) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G030082F04LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS002G030082F04LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS002G030082F04LogH5_exact : hsum (q11EdgeS002G030082F04LogY ^ 2) 5 1 = q11EdgeS002G030082F04LogH5 := by
  have hBridge1 : q11EdgeS002G030082F04LogY = N3.frac (-283760689533) (1915262566019) := rfl
  have hInt2 : (1915262566019 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1915262566019 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3668230696793684333508361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-283760689533 : Int) * (-283760689533 : Int) * (3668230696793684333508361 : Int) = (80520128924243615758089 : Int) * 1915262566019 * 1915262566019 := rfl
  have hBridge6 : (q11EdgeS002G030082F04LogY * q11EdgeS002G030082F04LogY) = N3.frac (80520128924243615758089) (3668230696793684333508361) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G030082F04LogY ^ 2) = (q11EdgeS002G030082F04LogY * q11EdgeS002G030082F04LogY) := pow_two q11EdgeS002G030082F04LogY
  have hBridge8 : (q11EdgeS002G030082F04LogY ^ 2) = N3.frac (80520128924243615758089) (3668230696793684333508361) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G030082F04LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G030082F04LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (3668230696793684333508361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (80520128924243615758089 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 3668230696793684333508361 * 1 := rfl
  have hBridge23 : ((q11EdgeS002G030082F04LogY ^ 2) * q11EdgeS002G030082F04LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS002G030082F04LogY ^ 2) * q11EdgeS002G030082F04LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS002G030082F04LogY ^ 2) * q11EdgeS002G030082F04LogH6)) = q11EdgeS002G030082F04LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G030082F04LogY ^ 2) 5 0 q11EdgeS002G030082F04LogH6 q11EdgeS002G030082F04LogH5 q11EdgeS002G030082F04LogH6_exact hBridge32
theorem q11EdgeS002G030082F04LogH4_exact : hsum (q11EdgeS002G030082F04LogY ^ 2) 4 2 = q11EdgeS002G030082F04LogH4 := by
  have hBridge1 : q11EdgeS002G030082F04LogY = N3.frac (-283760689533) (1915262566019) := rfl
  have hInt2 : (1915262566019 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1915262566019 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3668230696793684333508361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-283760689533 : Int) * (-283760689533 : Int) * (3668230696793684333508361 : Int) = (80520128924243615758089 : Int) * 1915262566019 * 1915262566019 := rfl
  have hBridge6 : (q11EdgeS002G030082F04LogY * q11EdgeS002G030082F04LogY) = N3.frac (80520128924243615758089) (3668230696793684333508361) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G030082F04LogY ^ 2) = (q11EdgeS002G030082F04LogY * q11EdgeS002G030082F04LogY) := pow_two q11EdgeS002G030082F04LogY
  have hBridge8 : (q11EdgeS002G030082F04LogY ^ 2) = N3.frac (80520128924243615758089) (3668230696793684333508361) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G030082F04LogH4 = N3.frac (41075218825048720210414772) (363154838982574749017327739) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G030082F04LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (3668230696793684333508361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (40350537664730527668591971 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (80520128924243615758089 : Int) * (1 : Int) * (40350537664730527668591971 : Int) = (80520128924243615758089 : Int) * 3668230696793684333508361 * 11 := rfl
  have hBridge23 : ((q11EdgeS002G030082F04LogY ^ 2) * q11EdgeS002G030082F04LogH5) = N3.frac (80520128924243615758089) (40350537664730527668591971) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (40350537664730527668591971 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (363154838982574749017327739 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 40350537664730527668591971 + (80520128924243615758089 : Int) * 9) * (363154838982574749017327739 : Int) = (41075218825048720210414772 : Int) * 9 * 40350537664730527668591971 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS002G030082F04LogY ^ 2) * q11EdgeS002G030082F04LogH5)) = N3.frac (41075218825048720210414772) (363154838982574749017327739) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (363154838982574749017327739 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (363154838982574749017327739 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (41075218825048720210414772 : Int) * 363154838982574749017327739 = (41075218825048720210414772 : Int) * 363154838982574749017327739 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS002G030082F04LogY ^ 2) * q11EdgeS002G030082F04LogH5)) = q11EdgeS002G030082F04LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G030082F04LogY ^ 2) 4 1 q11EdgeS002G030082F04LogH5 q11EdgeS002G030082F04LogH4 q11EdgeS002G030082F04LogH5_exact hBridge32
theorem q11EdgeS002G030082F04LogH3_exact : hsum (q11EdgeS002G030082F04LogY ^ 2) 3 3 = q11EdgeS002G030082F04LogH3 := by
  have hBridge1 : q11EdgeS002G030082F04LogY = N3.frac (-283760689533) (1915262566019) := rfl
  have hInt2 : (1915262566019 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1915262566019 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3668230696793684333508361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-283760689533 : Int) * (-283760689533 : Int) * (3668230696793684333508361 : Int) = (80520128924243615758089 : Int) * 1915262566019 * 1915262566019 := rfl
  have hBridge6 : (q11EdgeS002G030082F04LogY * q11EdgeS002G030082F04LogY) = N3.frac (80520128924243615758089) (3668230696793684333508361) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G030082F04LogY ^ 2) = (q11EdgeS002G030082F04LogY * q11EdgeS002G030082F04LogY) := pow_two q11EdgeS002G030082F04LogY
  have hBridge8 : (q11EdgeS002G030082F04LogY ^ 2) = N3.frac (80520128924243615758089) (3668230696793684333508361) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G030082F04LogH3 = N3.frac (150587489050304388783950467454010065711525351373415) (1036105566257259874287394344935544487298963981786717) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G030082F04LogH4 = N3.frac (41075218825048720210414772) (363154838982574749017327739) := rfl
  have hInt19 : (3668230696793684333508361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (363154838982574749017327739 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (148015080893894267755342049276506355328423425969531 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (80520128924243615758089 : Int) * (41075218825048720210414772 : Int) * (148015080893894267755342049276506355328423425969531 : Int) = (367486879487160146944059739643387197585989343412 : Int) * 3668230696793684333508361 * 363154838982574749017327739 := rfl
  have hBridge23 : ((q11EdgeS002G030082F04LogY ^ 2) * q11EdgeS002G030082F04LogH4) = N3.frac (367486879487160146944059739643387197585989343412) (148015080893894267755342049276506355328423425969531) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (148015080893894267755342049276506355328423425969531 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1036105566257259874287394344935544487298963981786717 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 148015080893894267755342049276506355328423425969531 + (367486879487160146944059739643387197585989343412 : Int) * 7) * (1036105566257259874287394344935544487298963981786717 : Int) = (150587489050304388783950467454010065711525351373415 : Int) * 7 * 148015080893894267755342049276506355328423425969531 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS002G030082F04LogY ^ 2) * q11EdgeS002G030082F04LogH4)) = N3.frac (150587489050304388783950467454010065711525351373415) (1036105566257259874287394344935544487298963981786717) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1036105566257259874287394344935544487298963981786717 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1036105566257259874287394344935544487298963981786717 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (150587489050304388783950467454010065711525351373415 : Int) * 1036105566257259874287394344935544487298963981786717 = (150587489050304388783950467454010065711525351373415 : Int) * 1036105566257259874287394344935544487298963981786717 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS002G030082F04LogY ^ 2) * q11EdgeS002G030082F04LogH4)) = q11EdgeS002G030082F04LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G030082F04LogY ^ 2) 3 2 q11EdgeS002G030082F04LogH4 q11EdgeS002G030082F04LogH3 q11EdgeS002G030082F04LogH4_exact hBridge32
theorem q11EdgeS002G030082F04LogH2_exact : hsum (q11EdgeS002G030082F04LogY ^ 2) 2 4 = q11EdgeS002G030082F04LogH2 := by
  have hBridge1 : q11EdgeS002G030082F04LogY = N3.frac (-283760689533) (1915262566019) := rfl
  have hInt2 : (1915262566019 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1915262566019 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3668230696793684333508361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-283760689533 : Int) * (-283760689533 : Int) * (3668230696793684333508361 : Int) = (80520128924243615758089 : Int) * 1915262566019 * 1915262566019 := rfl
  have hBridge6 : (q11EdgeS002G030082F04LogY * q11EdgeS002G030082F04LogY) = N3.frac (80520128924243615758089) (3668230696793684333508361) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G030082F04LogY ^ 2) = (q11EdgeS002G030082F04LogY * q11EdgeS002G030082F04LogY) := pow_two q11EdgeS002G030082F04LogY
  have hBridge8 : (q11EdgeS002G030082F04LogY ^ 2) = N3.frac (80520128924243615758089) (3668230696793684333508361) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G030082F04LogH2 = N3.frac (3861300863427226425467469434007721559773649276313819386147309442112567260512) (19003371216318416297546586667244688738521977189839518775241176295749191204185) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G030082F04LogH3 = N3.frac (150587489050304388783950467454010065711525351373415) (1036105566257259874287394344935544487298963981786717) := rfl
  have hInt19 : (3668230696793684333508361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1036105566257259874287394344935544487298963981786717 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (3800674243263683259509317333448937747704395437967903755048235259149838240837 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (80520128924243615758089 : Int) * (150587489050304388783950467454010065711525351373415 : Int) * (3800674243263683259509317333448937747704395437967903755048235259149838240837 : Int) = (12125324032708633191630420111756762413850767669183126219814836592545803935 : Int) * 3668230696793684333508361 * 1036105566257259874287394344935544487298963981786717 := rfl
  have hBridge23 : ((q11EdgeS002G030082F04LogY ^ 2) * q11EdgeS002G030082F04LogH3) = N3.frac (12125324032708633191630420111756762413850767669183126219814836592545803935) (3800674243263683259509317333448937747704395437967903755048235259149838240837) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (3800674243263683259509317333448937747704395437967903755048235259149838240837 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (19003371216318416297546586667244688738521977189839518775241176295749191204185 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 3800674243263683259509317333448937747704395437967903755048235259149838240837 + (12125324032708633191630420111756762413850767669183126219814836592545803935 : Int) * 5) * (19003371216318416297546586667244688738521977189839518775241176295749191204185 : Int) = (3861300863427226425467469434007721559773649276313819386147309442112567260512 : Int) * 5 * 3800674243263683259509317333448937747704395437967903755048235259149838240837 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS002G030082F04LogY ^ 2) * q11EdgeS002G030082F04LogH3)) = N3.frac (3861300863427226425467469434007721559773649276313819386147309442112567260512) (19003371216318416297546586667244688738521977189839518775241176295749191204185) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (19003371216318416297546586667244688738521977189839518775241176295749191204185 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (19003371216318416297546586667244688738521977189839518775241176295749191204185 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (3861300863427226425467469434007721559773649276313819386147309442112567260512 : Int) * 19003371216318416297546586667244688738521977189839518775241176295749191204185 = (3861300863427226425467469434007721559773649276313819386147309442112567260512 : Int) * 19003371216318416297546586667244688738521977189839518775241176295749191204185 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS002G030082F04LogY ^ 2) * q11EdgeS002G030082F04LogH3)) = q11EdgeS002G030082F04LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G030082F04LogY ^ 2) 2 3 q11EdgeS002G030082F04LogH3 q11EdgeS002G030082F04LogH2 q11EdgeS002G030082F04LogH3_exact hBridge32
theorem q11EdgeS002G030082F04LogH1_exact : hsum (q11EdgeS002G030082F04LogY ^ 2) 1 5 = q11EdgeS002G030082F04LogH1 := by
  have hBridge1 : q11EdgeS002G030082F04LogY = N3.frac (-283760689533) (1915262566019) := rfl
  have hInt2 : (1915262566019 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1915262566019 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3668230696793684333508361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-283760689533 : Int) * (-283760689533 : Int) * (3668230696793684333508361 : Int) = (80520128924243615758089 : Int) * 1915262566019 * 1915262566019 := rfl
  have hBridge6 : (q11EdgeS002G030082F04LogY * q11EdgeS002G030082F04LogY) = N3.frac (80520128924243615758089) (3668230696793684333508361) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G030082F04LogY ^ 2) = (q11EdgeS002G030082F04LogY * q11EdgeS002G030082F04LogY) := pow_two q11EdgeS002G030082F04LogY
  have hBridge8 : (q11EdgeS002G030082F04LogY ^ 2) = N3.frac (80520128924243615758089) (3668230696793684333508361) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G030082F04LogH1 = N3.frac (70641486968280109177025014001888705460148236988850781939424152653414584215347554806778188021858535489) (209126248914794246373008137357334230729403125417064238506312314120761105056676323525479179370067072355) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G030082F04LogH2 = N3.frac (3861300863427226425467469434007721559773649276313819386147309442112567260512) (19003371216318416297546586667244688738521977189839518775241176295749191204185) := rfl
  have hInt19 : (3668230696793684333508361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (19003371216318416297546586667244688738521977189839518775241176295749191204185 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (69708749638264748791002712452444743576467708472354746168770771373587035018892107841826393123355690785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (80520128924243615758089 : Int) * (3861300863427226425467469434007721559773649276313819386147309442112567260512 : Int) * (69708749638264748791002712452444743576467708472354746168770771373587035018892107841826393123355690785 : Int) = (310912443338453462007433849814653961226842838832011923551127093275849732151815654983931632834281568 : Int) * 3668230696793684333508361 * 19003371216318416297546586667244688738521977189839518775241176295749191204185 := rfl
  have hBridge23 : ((q11EdgeS002G030082F04LogY ^ 2) * q11EdgeS002G030082F04LogH2) = N3.frac (310912443338453462007433849814653961226842838832011923551127093275849732151815654983931632834281568) (69708749638264748791002712452444743576467708472354746168770771373587035018892107841826393123355690785) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (69708749638264748791002712452444743576467708472354746168770771373587035018892107841826393123355690785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (209126248914794246373008137357334230729403125417064238506312314120761105056676323525479179370067072355 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 69708749638264748791002712452444743576467708472354746168770771373587035018892107841826393123355690785 + (310912443338453462007433849814653961226842838832011923551127093275849732151815654983931632834281568 : Int) * 3) * (209126248914794246373008137357334230729403125417064238506312314120761105056676323525479179370067072355 : Int) = (70641486968280109177025014001888705460148236988850781939424152653414584215347554806778188021858535489 : Int) * 3 * 69708749638264748791002712452444743576467708472354746168770771373587035018892107841826393123355690785 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS002G030082F04LogY ^ 2) * q11EdgeS002G030082F04LogH2)) = N3.frac (70641486968280109177025014001888705460148236988850781939424152653414584215347554806778188021858535489) (209126248914794246373008137357334230729403125417064238506312314120761105056676323525479179370067072355) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (209126248914794246373008137357334230729403125417064238506312314120761105056676323525479179370067072355 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (209126248914794246373008137357334230729403125417064238506312314120761105056676323525479179370067072355 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (70641486968280109177025014001888705460148236988850781939424152653414584215347554806778188021858535489 : Int) * 209126248914794246373008137357334230729403125417064238506312314120761105056676323525479179370067072355 = (70641486968280109177025014001888705460148236988850781939424152653414584215347554806778188021858535489 : Int) * 209126248914794246373008137357334230729403125417064238506312314120761105056676323525479179370067072355 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS002G030082F04LogY ^ 2) * q11EdgeS002G030082F04LogH2)) = q11EdgeS002G030082F04LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G030082F04LogY ^ 2) 1 4 q11EdgeS002G030082F04LogH2 q11EdgeS002G030082F04LogH1 q11EdgeS002G030082F04LogH2_exact hBridge32
theorem q11EdgeS002G030082F04LogH0_exact : hsum (q11EdgeS002G030082F04LogY ^ 2) 0 6 = q11EdgeS002G030082F04LogH0 := by
  have hBridge1 : q11EdgeS002G030082F04LogY = N3.frac (-283760689533) (1915262566019) := rfl
  have hInt2 : (1915262566019 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1915262566019 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3668230696793684333508361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-283760689533 : Int) * (-283760689533 : Int) * (3668230696793684333508361 : Int) = (80520128924243615758089 : Int) * 1915262566019 * 1915262566019 := rfl
  have hBridge6 : (q11EdgeS002G030082F04LogY * q11EdgeS002G030082F04LogY) = N3.frac (80520128924243615758089) (3668230696793684333508361) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G030082F04LogY ^ 2) = (q11EdgeS002G030082F04LogY * q11EdgeS002G030082F04LogY) := pow_two q11EdgeS002G030082F04LogY
  have hBridge8 : (q11EdgeS002G030082F04LogY ^ 2) = N3.frac (80520128924243615758089) (3668230696793684333508361) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G030082F04LogH0 = N3.frac (257603795804217120075858783680209580284479463482003701068000366287201735793392507225967647090827729810257966300449816409926892) (255707775258188390186232396533776698825200001900953017281769366539249911708570367710194991678699720626306391557029193728153385) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G030082F04LogH1 = N3.frac (70641486968280109177025014001888705460148236988850781939424152653414584215347554806778188021858535489) (209126248914794246373008137357334230729403125417064238506312314120761105056676323525479179370067072355) := rfl
  have hInt19 : (3668230696793684333508361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (209126248914794246373008137357334230729403125417064238506312314120761105056676323525479179370067072355 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (255707775258188390186232396533776698825200001900953017281769366539249911708570367710194991678699720626306391557029193728153385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (80520128924243615758089 : Int) * (70641486968280109177025014001888705460148236988850781939424152653414584215347554806778188021858535489 : Int) * (255707775258188390186232396533776698825200001900953017281769366539249911708570367710194991678699720626306391557029193728153385 : Int) = (1896020546028729889626387146432881459279461581050683786230999747951824084822139515772655412128009183951574743420622681773507 : Int) * 3668230696793684333508361 * 209126248914794246373008137357334230729403125417064238506312314120761105056676323525479179370067072355 := rfl
  have hBridge23 : ((q11EdgeS002G030082F04LogY ^ 2) * q11EdgeS002G030082F04LogH1) = N3.frac (1896020546028729889626387146432881459279461581050683786230999747951824084822139515772655412128009183951574743420622681773507) (255707775258188390186232396533776698825200001900953017281769366539249911708570367710194991678699720626306391557029193728153385) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (255707775258188390186232396533776698825200001900953017281769366539249911708570367710194991678699720626306391557029193728153385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (255707775258188390186232396533776698825200001900953017281769366539249911708570367710194991678699720626306391557029193728153385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 255707775258188390186232396533776698825200001900953017281769366539249911708570367710194991678699720626306391557029193728153385 + (1896020546028729889626387146432881459279461581050683786230999747951824084822139515772655412128009183951574743420622681773507 : Int) * 1) * (255707775258188390186232396533776698825200001900953017281769366539249911708570367710194991678699720626306391557029193728153385 : Int) = (257603795804217120075858783680209580284479463482003701068000366287201735793392507225967647090827729810257966300449816409926892 : Int) * 1 * 255707775258188390186232396533776698825200001900953017281769366539249911708570367710194991678699720626306391557029193728153385 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS002G030082F04LogY ^ 2) * q11EdgeS002G030082F04LogH1)) = N3.frac (257603795804217120075858783680209580284479463482003701068000366287201735793392507225967647090827729810257966300449816409926892) (255707775258188390186232396533776698825200001900953017281769366539249911708570367710194991678699720626306391557029193728153385) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (255707775258188390186232396533776698825200001900953017281769366539249911708570367710194991678699720626306391557029193728153385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (255707775258188390186232396533776698825200001900953017281769366539249911708570367710194991678699720626306391557029193728153385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (257603795804217120075858783680209580284479463482003701068000366287201735793392507225967647090827729810257966300449816409926892 : Int) * 255707775258188390186232396533776698825200001900953017281769366539249911708570367710194991678699720626306391557029193728153385 = (257603795804217120075858783680209580284479463482003701068000366287201735793392507225967647090827729810257966300449816409926892 : Int) * 255707775258188390186232396533776698825200001900953017281769366539249911708570367710194991678699720626306391557029193728153385 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS002G030082F04LogY ^ 2) * q11EdgeS002G030082F04LogH1)) = q11EdgeS002G030082F04LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G030082F04LogY ^ 2) 0 5 q11EdgeS002G030082F04LogH1 q11EdgeS002G030082F04LogH0 q11EdgeS002G030082F04LogH1_exact hBridge32
theorem q11EdgeS002G030082F04LogP0_exact : (q11EdgeS002G030082F04LogY ^ 2) ^ (0 : Nat) = q11EdgeS002G030082F04LogP0 := by
  have hBridge1 : q11EdgeS002G030082F04LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS002G030082F04LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS002G030082F04LogP1_exact : (q11EdgeS002G030082F04LogY ^ 2) ^ (1 : Nat) = q11EdgeS002G030082F04LogP1 := by
  have hBridge1 : q11EdgeS002G030082F04LogP1 = N3.frac (80520128924243615758089) (3668230696793684333508361) := rfl
  have hBridge2 : q11EdgeS002G030082F04LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS002G030082F04LogY = N3.frac (-283760689533) (1915262566019) := rfl
  have hInt4 : (1915262566019 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1915262566019 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3668230696793684333508361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-283760689533 : Int) * (-283760689533 : Int) * (3668230696793684333508361 : Int) = (80520128924243615758089 : Int) * 1915262566019 * 1915262566019 := rfl
  have hBridge8 : (q11EdgeS002G030082F04LogY * q11EdgeS002G030082F04LogY) = N3.frac (80520128924243615758089) (3668230696793684333508361) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G030082F04LogY ^ 2) = (q11EdgeS002G030082F04LogY * q11EdgeS002G030082F04LogY) := pow_two q11EdgeS002G030082F04LogY
  have hBridge10 : (q11EdgeS002G030082F04LogY ^ 2) = N3.frac (80520128924243615758089) (3668230696793684333508361) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3668230696793684333508361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (3668230696793684333508361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (80520128924243615758089 : Int) * (3668230696793684333508361 : Int) = (80520128924243615758089 : Int) * 1 * 3668230696793684333508361 := rfl
  have hBridge15 : (q11EdgeS002G030082F04LogP0 * (q11EdgeS002G030082F04LogY ^ 2)) = N3.frac (80520128924243615758089) (3668230696793684333508361) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (3668230696793684333508361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (3668230696793684333508361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (80520128924243615758089 : Int) * 3668230696793684333508361 = (80520128924243615758089 : Int) * 3668230696793684333508361 := rfl
  have hBridge19 : (q11EdgeS002G030082F04LogP0 * (q11EdgeS002G030082F04LogY ^ 2)) = q11EdgeS002G030082F04LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G030082F04LogY ^ 2) 0 q11EdgeS002G030082F04LogP0 q11EdgeS002G030082F04LogP1 q11EdgeS002G030082F04LogP0_exact hBridge19
theorem q11EdgeS002G030082F04LogP2_exact : (q11EdgeS002G030082F04LogY ^ 2) ^ (2 : Nat) = q11EdgeS002G030082F04LogP2 := by
  have hBridge1 : q11EdgeS002G030082F04LogP2 = N3.frac (6483491161976813342274547900370061278168931921) (13455916444899478886849277206955123211674856906321) := rfl
  have hBridge2 : q11EdgeS002G030082F04LogP1 = N3.frac (80520128924243615758089) (3668230696793684333508361) := rfl
  have hBridge3 : q11EdgeS002G030082F04LogY = N3.frac (-283760689533) (1915262566019) := rfl
  have hInt4 : (1915262566019 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1915262566019 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3668230696793684333508361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-283760689533 : Int) * (-283760689533 : Int) * (3668230696793684333508361 : Int) = (80520128924243615758089 : Int) * 1915262566019 * 1915262566019 := rfl
  have hBridge8 : (q11EdgeS002G030082F04LogY * q11EdgeS002G030082F04LogY) = N3.frac (80520128924243615758089) (3668230696793684333508361) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G030082F04LogY ^ 2) = (q11EdgeS002G030082F04LogY * q11EdgeS002G030082F04LogY) := pow_two q11EdgeS002G030082F04LogY
  have hBridge10 : (q11EdgeS002G030082F04LogY ^ 2) = N3.frac (80520128924243615758089) (3668230696793684333508361) := hBridge9.trans hBridge8
  have hInt11 : (3668230696793684333508361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3668230696793684333508361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (13455916444899478886849277206955123211674856906321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (80520128924243615758089 : Int) * (80520128924243615758089 : Int) * (13455916444899478886849277206955123211674856906321 : Int) = (6483491161976813342274547900370061278168931921 : Int) * 3668230696793684333508361 * 3668230696793684333508361 := rfl
  have hBridge15 : (q11EdgeS002G030082F04LogP1 * (q11EdgeS002G030082F04LogY ^ 2)) = N3.frac (6483491161976813342274547900370061278168931921) (13455916444899478886849277206955123211674856906321) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (13455916444899478886849277206955123211674856906321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (13455916444899478886849277206955123211674856906321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (6483491161976813342274547900370061278168931921 : Int) * 13455916444899478886849277206955123211674856906321 = (6483491161976813342274547900370061278168931921 : Int) * 13455916444899478886849277206955123211674856906321 := rfl
  have hBridge19 : (q11EdgeS002G030082F04LogP1 * (q11EdgeS002G030082F04LogY ^ 2)) = q11EdgeS002G030082F04LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G030082F04LogY ^ 2) 1 q11EdgeS002G030082F04LogP1 q11EdgeS002G030082F04LogP2 q11EdgeS002G030082F04LogP1_exact hBridge19
theorem q11EdgeS002G030082F04LogP3_exact : (q11EdgeS002G030082F04LogY ^ 2) ^ (3 : Nat) = q11EdgeS002G030082F04LogP3 := by
  have hBridge1 : q11EdgeS002G030082F04LogP3 = N3.frac (522051544241567057633118249215829505246261020652219491659741846058969) (49359405756671211162458666668168022697459681012570178636990068300647249881) := rfl
  have hBridge2 : q11EdgeS002G030082F04LogP2 = N3.frac (6483491161976813342274547900370061278168931921) (13455916444899478886849277206955123211674856906321) := rfl
  have hBridge3 : q11EdgeS002G030082F04LogY = N3.frac (-283760689533) (1915262566019) := rfl
  have hInt4 : (1915262566019 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1915262566019 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3668230696793684333508361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-283760689533 : Int) * (-283760689533 : Int) * (3668230696793684333508361 : Int) = (80520128924243615758089 : Int) * 1915262566019 * 1915262566019 := rfl
  have hBridge8 : (q11EdgeS002G030082F04LogY * q11EdgeS002G030082F04LogY) = N3.frac (80520128924243615758089) (3668230696793684333508361) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G030082F04LogY ^ 2) = (q11EdgeS002G030082F04LogY * q11EdgeS002G030082F04LogY) := pow_two q11EdgeS002G030082F04LogY
  have hBridge10 : (q11EdgeS002G030082F04LogY ^ 2) = N3.frac (80520128924243615758089) (3668230696793684333508361) := hBridge9.trans hBridge8
  have hInt11 : (13455916444899478886849277206955123211674856906321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3668230696793684333508361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (49359405756671211162458666668168022697459681012570178636990068300647249881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (6483491161976813342274547900370061278168931921 : Int) * (80520128924243615758089 : Int) * (49359405756671211162458666668168022697459681012570178636990068300647249881 : Int) = (522051544241567057633118249215829505246261020652219491659741846058969 : Int) * 13455916444899478886849277206955123211674856906321 * 3668230696793684333508361 := rfl
  have hBridge15 : (q11EdgeS002G030082F04LogP2 * (q11EdgeS002G030082F04LogY ^ 2)) = N3.frac (522051544241567057633118249215829505246261020652219491659741846058969) (49359405756671211162458666668168022697459681012570178636990068300647249881) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (49359405756671211162458666668168022697459681012570178636990068300647249881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (49359405756671211162458666668168022697459681012570178636990068300647249881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (522051544241567057633118249215829505246261020652219491659741846058969 : Int) * 49359405756671211162458666668168022697459681012570178636990068300647249881 = (522051544241567057633118249215829505246261020652219491659741846058969 : Int) * 49359405756671211162458666668168022697459681012570178636990068300647249881 := rfl
  have hBridge19 : (q11EdgeS002G030082F04LogP2 * (q11EdgeS002G030082F04LogY ^ 2)) = q11EdgeS002G030082F04LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G030082F04LogY ^ 2) 2 q11EdgeS002G030082F04LogP2 q11EdgeS002G030082F04LogP3 q11EdgeS002G030082F04LogP2_exact hBridge19
theorem q11EdgeS002G030082F04LogP4_exact : (q11EdgeS002G030082F04LogY ^ 2) ^ (4 : Nat) = q11EdgeS002G030082F04LogP4 := by
  have hBridge1 : q11EdgeS002G030082F04LogP4 = N3.frac (42035657647431449263121962200286374920347766486572081716367117521907055409189048069932750241) (181061687372116230625981071305051282016799242785337003035768237333992298750369111277471150969755041) := rfl
  have hBridge2 : q11EdgeS002G030082F04LogP3 = N3.frac (522051544241567057633118249215829505246261020652219491659741846058969) (49359405756671211162458666668168022697459681012570178636990068300647249881) := rfl
  have hBridge3 : q11EdgeS002G030082F04LogY = N3.frac (-283760689533) (1915262566019) := rfl
  have hInt4 : (1915262566019 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1915262566019 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3668230696793684333508361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-283760689533 : Int) * (-283760689533 : Int) * (3668230696793684333508361 : Int) = (80520128924243615758089 : Int) * 1915262566019 * 1915262566019 := rfl
  have hBridge8 : (q11EdgeS002G030082F04LogY * q11EdgeS002G030082F04LogY) = N3.frac (80520128924243615758089) (3668230696793684333508361) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G030082F04LogY ^ 2) = (q11EdgeS002G030082F04LogY * q11EdgeS002G030082F04LogY) := pow_two q11EdgeS002G030082F04LogY
  have hBridge10 : (q11EdgeS002G030082F04LogY ^ 2) = N3.frac (80520128924243615758089) (3668230696793684333508361) := hBridge9.trans hBridge8
  have hInt11 : (49359405756671211162458666668168022697459681012570178636990068300647249881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3668230696793684333508361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (181061687372116230625981071305051282016799242785337003035768237333992298750369111277471150969755041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (522051544241567057633118249215829505246261020652219491659741846058969 : Int) * (80520128924243615758089 : Int) * (181061687372116230625981071305051282016799242785337003035768237333992298750369111277471150969755041 : Int) = (42035657647431449263121962200286374920347766486572081716367117521907055409189048069932750241 : Int) * 49359405756671211162458666668168022697459681012570178636990068300647249881 * 3668230696793684333508361 := rfl
  have hBridge15 : (q11EdgeS002G030082F04LogP3 * (q11EdgeS002G030082F04LogY ^ 2)) = N3.frac (42035657647431449263121962200286374920347766486572081716367117521907055409189048069932750241) (181061687372116230625981071305051282016799242785337003035768237333992298750369111277471150969755041) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (181061687372116230625981071305051282016799242785337003035768237333992298750369111277471150969755041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (181061687372116230625981071305051282016799242785337003035768237333992298750369111277471150969755041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (42035657647431449263121962200286374920347766486572081716367117521907055409189048069932750241 : Int) * 181061687372116230625981071305051282016799242785337003035768237333992298750369111277471150969755041 = (42035657647431449263121962200286374920347766486572081716367117521907055409189048069932750241 : Int) * 181061687372116230625981071305051282016799242785337003035768237333992298750369111277471150969755041 := rfl
  have hBridge19 : (q11EdgeS002G030082F04LogP3 * (q11EdgeS002G030082F04LogY ^ 2)) = q11EdgeS002G030082F04LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G030082F04LogY ^ 2) 3 q11EdgeS002G030082F04LogP3 q11EdgeS002G030082F04LogP4 q11EdgeS002G030082F04LogP3_exact hBridge19
theorem q11EdgeS002G030082F04LogP5_exact : (q11EdgeS002G030082F04LogY ^ 2) ^ (5 : Nat) = q11EdgeS002G030082F04LogP5 := by
  have hBridge1 : q11EdgeS002G030082F04LogP5 = N3.frac (3384716573186547380723293877898809015559290356093348732745087709504491127507244867248325735457484999921209912449449) (664176039631658156327876354633186230714805199742735109822777575426623147294987968078428549814804469159237380667608295397801) := rfl
  have hBridge2 : q11EdgeS002G030082F04LogP4 = N3.frac (42035657647431449263121962200286374920347766486572081716367117521907055409189048069932750241) (181061687372116230625981071305051282016799242785337003035768237333992298750369111277471150969755041) := rfl
  have hBridge3 : q11EdgeS002G030082F04LogY = N3.frac (-283760689533) (1915262566019) := rfl
  have hInt4 : (1915262566019 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1915262566019 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3668230696793684333508361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-283760689533 : Int) * (-283760689533 : Int) * (3668230696793684333508361 : Int) = (80520128924243615758089 : Int) * 1915262566019 * 1915262566019 := rfl
  have hBridge8 : (q11EdgeS002G030082F04LogY * q11EdgeS002G030082F04LogY) = N3.frac (80520128924243615758089) (3668230696793684333508361) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G030082F04LogY ^ 2) = (q11EdgeS002G030082F04LogY * q11EdgeS002G030082F04LogY) := pow_two q11EdgeS002G030082F04LogY
  have hBridge10 : (q11EdgeS002G030082F04LogY ^ 2) = N3.frac (80520128924243615758089) (3668230696793684333508361) := hBridge9.trans hBridge8
  have hInt11 : (181061687372116230625981071305051282016799242785337003035768237333992298750369111277471150969755041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3668230696793684333508361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (664176039631658156327876354633186230714805199742735109822777575426623147294987968078428549814804469159237380667608295397801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (42035657647431449263121962200286374920347766486572081716367117521907055409189048069932750241 : Int) * (80520128924243615758089 : Int) * (664176039631658156327876354633186230714805199742735109822777575426623147294987968078428549814804469159237380667608295397801 : Int) = (3384716573186547380723293877898809015559290356093348732745087709504491127507244867248325735457484999921209912449449 : Int) * 181061687372116230625981071305051282016799242785337003035768237333992298750369111277471150969755041 * 3668230696793684333508361 := rfl
  have hBridge15 : (q11EdgeS002G030082F04LogP4 * (q11EdgeS002G030082F04LogY ^ 2)) = N3.frac (3384716573186547380723293877898809015559290356093348732745087709504491127507244867248325735457484999921209912449449) (664176039631658156327876354633186230714805199742735109822777575426623147294987968078428549814804469159237380667608295397801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (664176039631658156327876354633186230714805199742735109822777575426623147294987968078428549814804469159237380667608295397801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (664176039631658156327876354633186230714805199742735109822777575426623147294987968078428549814804469159237380667608295397801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (3384716573186547380723293877898809015559290356093348732745087709504491127507244867248325735457484999921209912449449 : Int) * 664176039631658156327876354633186230714805199742735109822777575426623147294987968078428549814804469159237380667608295397801 = (3384716573186547380723293877898809015559290356093348732745087709504491127507244867248325735457484999921209912449449 : Int) * 664176039631658156327876354633186230714805199742735109822777575426623147294987968078428549814804469159237380667608295397801 := rfl
  have hBridge19 : (q11EdgeS002G030082F04LogP4 * (q11EdgeS002G030082F04LogY ^ 2)) = q11EdgeS002G030082F04LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G030082F04LogY ^ 2) 4 q11EdgeS002G030082F04LogP4 q11EdgeS002G030082F04LogP5 q11EdgeS002G030082F04LogP4_exact hBridge19
theorem q11EdgeS002G030082F04LogP6_exact : (q11EdgeS002G030082F04LogY ^ 2) ^ (6 : Nat) = q11EdgeS002G030082F04LogP6 := by
  have hBridge1 : q11EdgeS002G030082F04LogP6 = N3.frac (272537814845004846892167378408923438702093032399342013255953030708967827744239212671450305161358265355911435667981537770854349837025342961) (2436350936651707099767958049730325197635093880064057696463997395542183855856057845580596591342811102696138246358029928092546017811132677008454514161) := rfl
  have hBridge2 : q11EdgeS002G030082F04LogP5 = N3.frac (3384716573186547380723293877898809015559290356093348732745087709504491127507244867248325735457484999921209912449449) (664176039631658156327876354633186230714805199742735109822777575426623147294987968078428549814804469159237380667608295397801) := rfl
  have hBridge3 : q11EdgeS002G030082F04LogY = N3.frac (-283760689533) (1915262566019) := rfl
  have hInt4 : (1915262566019 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1915262566019 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3668230696793684333508361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-283760689533 : Int) * (-283760689533 : Int) * (3668230696793684333508361 : Int) = (80520128924243615758089 : Int) * 1915262566019 * 1915262566019 := rfl
  have hBridge8 : (q11EdgeS002G030082F04LogY * q11EdgeS002G030082F04LogY) = N3.frac (80520128924243615758089) (3668230696793684333508361) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G030082F04LogY ^ 2) = (q11EdgeS002G030082F04LogY * q11EdgeS002G030082F04LogY) := pow_two q11EdgeS002G030082F04LogY
  have hBridge10 : (q11EdgeS002G030082F04LogY ^ 2) = N3.frac (80520128924243615758089) (3668230696793684333508361) := hBridge9.trans hBridge8
  have hInt11 : (664176039631658156327876354633186230714805199742735109822777575426623147294987968078428549814804469159237380667608295397801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3668230696793684333508361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2436350936651707099767958049730325197635093880064057696463997395542183855856057845580596591342811102696138246358029928092546017811132677008454514161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3384716573186547380723293877898809015559290356093348732745087709504491127507244867248325735457484999921209912449449 : Int) * (80520128924243615758089 : Int) * (2436350936651707099767958049730325197635093880064057696463997395542183855856057845580596591342811102696138246358029928092546017811132677008454514161 : Int) = (272537814845004846892167378408923438702093032399342013255953030708967827744239212671450305161358265355911435667981537770854349837025342961 : Int) * 664176039631658156327876354633186230714805199742735109822777575426623147294987968078428549814804469159237380667608295397801 * 3668230696793684333508361 := rfl
  have hBridge15 : (q11EdgeS002G030082F04LogP5 * (q11EdgeS002G030082F04LogY ^ 2)) = N3.frac (272537814845004846892167378408923438702093032399342013255953030708967827744239212671450305161358265355911435667981537770854349837025342961) (2436350936651707099767958049730325197635093880064057696463997395542183855856057845580596591342811102696138246358029928092546017811132677008454514161) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (2436350936651707099767958049730325197635093880064057696463997395542183855856057845580596591342811102696138246358029928092546017811132677008454514161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2436350936651707099767958049730325197635093880064057696463997395542183855856057845580596591342811102696138246358029928092546017811132677008454514161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (272537814845004846892167378408923438702093032399342013255953030708967827744239212671450305161358265355911435667981537770854349837025342961 : Int) * 2436350936651707099767958049730325197635093880064057696463997395542183855856057845580596591342811102696138246358029928092546017811132677008454514161 = (272537814845004846892167378408923438702093032399342013255953030708967827744239212671450305161358265355911435667981537770854349837025342961 : Int) * 2436350936651707099767958049730325197635093880064057696463997395542183855856057845580596591342811102696138246358029928092546017811132677008454514161 := rfl
  have hBridge19 : (q11EdgeS002G030082F04LogP5 * (q11EdgeS002G030082F04LogY ^ 2)) = q11EdgeS002G030082F04LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G030082F04LogY ^ 2) 5 q11EdgeS002G030082F04LogP5 q11EdgeS002G030082F04LogP6 q11EdgeS002G030082F04LogP5_exact hBridge19
def q11EdgeS002G030082F04LogPositive : QI := ⟨((4244522563995 : Rat) / 1099511627776), ((530565320509 : Rat) / 137438953472)⟩
theorem q11EdgeS002G030082F04LogPositive_exact : logPos q11EdgeS002G030082F04LogArgument q11EdgeS002G030082F04LogK = q11EdgeS002G030082F04LogPositive := by
  refine q11LogPos082_exact q11EdgeS002G030082F04LogArgument q11EdgeS002G030082F04LogK q11EdgeS002G030082F04LogDown q11EdgeS002G030082F04LogUp q11EdgeS002G030082F04LogY q11EdgeS002G030082F04LogH0 q11EdgeS002G030082F04LogP6 q11EdgeS002G030082F04LogPositive
    q11EdgeS002G030082F04LogDown_exact q11EdgeS002G030082F04LogUp_exact q11EdgeS002G030082F04LogY_exact q11EdgeS002G030082F04LogH0_exact q11EdgeS002G030082F04LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G030082F04LogDown = N3.frac (815750938243) (1099511627776) := rfl
  have hBridge5 : q11EdgeS002G030082F04LogUp = N3.frac (203937734561) (274877906944) := rfl
  have hBridge6 : q11EdgeS002G030082F04LogY = N3.frac (-283760689533) (1915262566019) := rfl
  have hBridge7 : q11EdgeS002G030082F04LogH0 = N3.frac (257603795804217120075858783680209580284479463482003701068000366287201735793392507225967647090827729810257966300449816409926892) (255707775258188390186232396533776698825200001900953017281769366539249911708570367710194991678699720626306391557029193728153385) := rfl
  have hBridge8 : q11EdgeS002G030082F04LogP6 = N3.frac (272537814845004846892167378408923438702093032399342013255953030708967827744239212671450305161358265355911435667981537770854349837025342961) (2436350936651707099767958049730325197635093880064057696463997395542183855856057845580596591342811102696138246358029928092546017811132677008454514161) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt11 : (0 : Int) * 1099511627776 < (815750938243 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 815750938242 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS002G030082F04LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1915262566019 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1915262566018 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-283760689533 : Int) * 1 < (0 : Int) * 1915262566019 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 283760689532 rfl
  have hBridge16 : q11EdgeS002G030082F04LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS002G030082F04LogY) = N3.frac (283760689533) (1915262566019) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-283760689533) (1915262566019))
  have hInt18 : (1915262566019 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (255707775258188390186232396533776698825200001900953017281769366539249911708570367710194991678699720626306391557029193728153385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (489747529792007656429398257071149081397103498381702953760642049306511943578475674974654441109388779312118001287616290356277713277520824315 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-283760689533 : Int) * (257603795804217120075858783680209580284479463482003701068000366287201735793392507225967647090827729810257966300449816409926892 : Int) * (489747529792007656429398257071149081397103498381702953760642049306511943578475674974654441109388779312118001287616290356277713277520824315 : Int) = (-73097830723722782261969145724230957867476414855631263351513792459152931661807544675756264581642878090675819774021916952544113460039621436 : Int) * 1915262566019 * 255707775258188390186232396533776698825200001900953017281769366539249911708570367710194991678699720626306391557029193728153385 := rfl
  have hBridge22 : (q11EdgeS002G030082F04LogY * q11EdgeS002G030082F04LogH0) = N3.frac (-73097830723722782261969145724230957867476414855631263351513792459152931661807544675756264581642878090675819774021916952544113460039621436) (489747529792007656429398257071149081397103498381702953760642049306511943578475674974654441109388779312118001287616290356277713277520824315) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (489747529792007656429398257071149081397103498381702953760642049306511943578475674974654441109388779312118001287616290356277713277520824315 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (489747529792007656429398257071149081397103498381702953760642049306511943578475674974654441109388779312118001287616290356277713277520824315 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-73097830723722782261969145724230957867476414855631263351513792459152931661807544675756264581642878090675819774021916952544113460039621436 : Int) * (489747529792007656429398257071149081397103498381702953760642049306511943578475674974654441109388779312118001287616290356277713277520824315 : Int) = (-146195661447445564523938291448461915734952829711262526703027584918305863323615089351512529163285756181351639548043833905088226920079242872 : Int) * 1 * 489747529792007656429398257071149081397103498381702953760642049306511943578475674974654441109388779312118001287616290356277713277520824315 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS002G030082F04LogY * q11EdgeS002G030082F04LogH0)) = N3.frac (-146195661447445564523938291448461915734952829711262526703027584918305863323615089351512529163285756181351639548043833905088226920079242872) (489747529792007656429398257071149081397103498381702953760642049306511943578475674974654441109388779312118001287616290356277713277520824315) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (1915262566019 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (2436350936651707099767958049730325197635093880064057696463997395542183855856057845580596591342811102696138246358029928092546017811132677008454514161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (4666251746654342655978379773802449448981923215137450171822901874636255963525948969232390286412117113438608666961647181464127740179790048672073317349440832895059 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (283760689533 : Int) * (272537814845004846892167378408923438702093032399342013255953030708967827744239212671450305161358265355911435667981537770854349837025342961 : Int) * (4666251746654342655978379773802449448981923215137450171822901874636255963525948969232390286412117113438608666961647181464127740179790048672073317349440832895059 : Int) = (77335518264235658874848507394165051406311377443952199097005658411037834647418486956147769575730290204242214642826411608171314060266717492209167927213 : Int) * 1915262566019 * 2436350936651707099767958049730325197635093880064057696463997395542183855856057845580596591342811102696138246358029928092546017811132677008454514161 := rfl
  have hBridge32 : ((-q11EdgeS002G030082F04LogY) * q11EdgeS002G030082F04LogP6) = N3.frac (77335518264235658874848507394165051406311377443952199097005658411037834647418486956147769575730290204242214642826411608171314060266717492209167927213) (4666251746654342655978379773802449448981923215137450171822901874636255963525948969232390286412117113438608666961647181464127740179790048672073317349440832895059) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (1915262566019 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1915262566019 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (3668230696793684333508361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-283760689533 : Int) * (-283760689533 : Int) * (3668230696793684333508361 : Int) = (80520128924243615758089 : Int) * 1915262566019 * 1915262566019 := rfl
  have hBridge37 : (q11EdgeS002G030082F04LogY * q11EdgeS002G030082F04LogY) = N3.frac (80520128924243615758089) (3668230696793684333508361) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS002G030082F04LogY ^ 2) = (q11EdgeS002G030082F04LogY * q11EdgeS002G030082F04LogY) := pow_two q11EdgeS002G030082F04LogY
  have hBridge39 : (q11EdgeS002G030082F04LogY ^ 2) = N3.frac (80520128924243615758089) (3668230696793684333508361) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (3668230696793684333508361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (3668230696793684333508361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 3668230696793684333508361 - (80520128924243615758089 : Int) * 1) * (3668230696793684333508361 : Int) = (3587710567869440717750272 : Int) * 1 * 3668230696793684333508361 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS002G030082F04LogY ^ 2)) = N3.frac (3587710567869440717750272) (3668230696793684333508361) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (4666251746654342655978379773802449448981923215137450171822901874636255963525948969232390286412117113438608666961647181464127740179790048672073317349440832895059 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (3668230696793684333508361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (4563824384994128895936216812189919166420309118986434487315147170748092026341590912909750548288742706933199836175081951201899154500421804776076245651991526637568 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (3587710567869440717750272 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (77335518264235658874848507394165051406311377443952199097005658411037834647418486956147769575730290204242214642826411608171314060266717492209167927213 : Int) * 3668230696793684333508361 * (4563824384994128895936216812189919166420309118986434487315147170748092026341590912909750548288742706933199836175081951201899154500421804776076245651991526637568 : Int) = (77335518264235658874848507394165051406311377443952199097005658411037834647418486956147769575730290204242214642826411608171314060266717492209167927213 : Int) * 4666251746654342655978379773802449448981923215137450171822901874636255963525948969232390286412117113438608666961647181464127740179790048672073317349440832895059 * (3587710567869440717750272 : Int) := rfl
  have hBridge50 : (((-q11EdgeS002G030082F04LogY) * q11EdgeS002G030082F04LogP6) / ((1 : Rat) - (q11EdgeS002G030082F04LogY ^ 2))) = N3.frac (77335518264235658874848507394165051406311377443952199097005658411037834647418486956147769575730290204242214642826411608171314060266717492209167927213) (4563824384994128895936216812189919166420309118986434487315147170748092026341590912909750548288742706933199836175081951201899154500421804776076245651991526637568) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (4563824384994128895936216812189919166420309118986434487315147170748092026341590912909750548288742706933199836175081951201899154500421804776076245651991526637568 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (2281912192497064447968108406094959583210154559493217243657573585374046013170795456454875274144371353466599918087540975600949577250210902388038122825995763318784 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (77335518264235658874848507394165051406311377443952199097005658411037834647418486956147769575730290204242214642826411608171314060266717492209167927213 : Int) * (2281912192497064447968108406094959583210154559493217243657573585374046013170795456454875274144371353466599918087540975600949577250210902388038122825995763318784 : Int) = (77335518264235658874848507394165051406311377443952199097005658411037834647418486956147769575730290204242214642826411608171314060266717492209167927213 : Int) * 1 * 4563824384994128895936216812189919166420309118986434487315147170748092026341590912909750548288742706933199836175081951201899154500421804776076245651991526637568 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS002G030082F04LogY) * q11EdgeS002G030082F04LogP6) / ((1 : Rat) - (q11EdgeS002G030082F04LogY ^ 2)))) = N3.frac (77335518264235658874848507394165051406311377443952199097005658411037834647418486956147769575730290204242214642826411608171314060266717492209167927213) (2281912192497064447968108406094959583210154559493217243657573585374046013170795456454875274144371353466599918087540975600949577250210902388038122825995763318784) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (6 : Rat) = N3.frac (6) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (6 : Int)
  have hBridge61 : (q11EdgeS002G030082F04LogK : Rat) = (6 : Rat) := by simp only [q11EdgeS002G030082F04LogK, Int.cast_ofNat]
  have hBridge62 : (q11EdgeS002G030082F04LogK : Rat) = N3.frac (6) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (6 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS002G030082F04LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((203937734561 : Int) * 1099511627776 - (815750938243 : Int) * 274877906944) * (1099511627776 : Int) = (1 : Int) * 274877906944 * 1099511627776 := rfl
  have hBridge71 : (q11EdgeS002G030082F04LogUp - q11EdgeS002G030082F04LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (815750938243 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (815750938243 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 1099511627776 * (815750938243 : Int) = (1 : Int) * 1099511627776 * (815750938243 : Int) := rfl
  have hBridge77 : ((q11EdgeS002G030082F04LogUp - q11EdgeS002G030082F04LogDown) / q11EdgeS002G030082F04LogDown) = N3.frac (1) (815750938243) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (489747529792007656429398257071149081397103498381702953760642049306511943578475674974654441109388779312118001287616290356277713277520824315 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (2281912192497064447968108406094959583210154559493217243657573585374046013170795456454875274144371353466599918087540975600949577250210902388038122825995763318784 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (878536194111369812467721736346559439535909505404888638808165830369007715070756250735126980545582971084640968463703275606365587241331197419394677288008368877731840 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-146195661447445564523938291448461915734952829711262526703027584918305863323615089351512529163285756181351639548043833905088226920079242872 : Int) * 2281912192497064447968108406094959583210154559493217243657573585374046013170795456454875274144371353466599918087540975600949577250210902388038122825995763318784 - (77335518264235658874848507394165051406311377443952199097005658411037834647418486956147769575730290204242214642826411608171314060266717492209167927213 : Int) * 489747529792007656429398257071149081397103498381702953760642049306511943578475674974654441109388779312118001287616290356277713277520824315) * (878536194111369812467721736346559439535909505404888638808165830369007715070756250735126980545582971084640968463703275606365587241331197419394677288008368877731840 : Int) = (-262253859805605888442059015381433226020035427174959637631524227126815221248687438905398998136791608586940877608578377367463043965806418634464976850115786118007597 : Int) * 489747529792007656429398257071149081397103498381702953760642049306511943578475674974654441109388779312118001287616290356277713277520824315 * 2281912192497064447968108406094959583210154559493217243657573585374046013170795456454875274144371353466599918087540975600949577250210902388038122825995763318784 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS002G030082F04LogY * q11EdgeS002G030082F04LogH0)) - ((2 : Rat) * (((-q11EdgeS002G030082F04LogY) * q11EdgeS002G030082F04LogP6) / ((1 : Rat) - (q11EdgeS002G030082F04LogY ^ 2))))) = N3.frac (-262253859805605888442059015381433226020035427174959637631524227126815221248687438905398998136791608586940877608578377367463043965806418634464976850115786118007597) (878536194111369812467721736346559439535909505404888638808165830369007715070756250735126980545582971084640968463703275606365587241331197419394677288008368877731840) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (6 : Int) * (693147180559945309417 : Int) * (500000000000000000000 : Int) = (2079441541679835928251 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS002G030082F04LogK : Rat) * L2.lo) = N3.frac (2079441541679835928251) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (878536194111369812467721736346559439535909505404888638808165830369007715070756250735126980545582971084640968463703275606365587241331197419394677288008368877731840 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (83783740435730916258594678530364936784354162731636871224228461300755282885623574327004144720609948261703583570833518562923964237340087644519298294831120384000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-262253859805605888442059015381433226020035427174959637631524227126815221248687438905398998136791608586940877608578377367463043965806418634464976850115786118007597 : Int) * 500000000000000000000 + (2079441541679835928251 : Int) * 878536194111369812467721736346559439535909505404888638808165830369007715070756250735126980545582971084640968463703275606365587241331197419394677288008368877731840) * (83783740435730916258594678530364936784354162731636871224228461300755282885623574327004144720609948261703583570833518562923964237340087644519298294831120384000000000000000000000 : Int) = (323436303711257837918002054029293452757065390620279500666684992500324186449228887262009321222508205755938536768888805083179927431576406216164001379481400780797023044856011308643 : Int) * 878536194111369812467721736346559439535909505404888638808165830369007715070756250735126980545582971084640968463703275606365587241331197419394677288008368877731840 * 500000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS002G030082F04LogY * q11EdgeS002G030082F04LogH0)) - ((2 : Rat) * (((-q11EdgeS002G030082F04LogY) * q11EdgeS002G030082F04LogP6) / ((1 : Rat) - (q11EdgeS002G030082F04LogY ^ 2))))) + ((q11EdgeS002G030082F04LogK : Rat) * L2.lo)) = N3.frac (323436303711257837918002054029293452757065390620279500666684992500324186449228887262009321222508205755938536768888805083179927431576406216164001379481400780797023044856011308643) (83783740435730916258594678530364936784354162731636871224228461300755282885623574327004144720609948261703583570833518562923964237340087644519298294831120384000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (489747529792007656429398257071149081397103498381702953760642049306511943578475674974654441109388779312118001287616290356277713277520824315 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (2281912192497064447968108406094959583210154559493217243657573585374046013170795456454875274144371353466599918087540975600949577250210902388038122825995763318784 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (878536194111369812467721736346559439535909505404888638808165830369007715070756250735126980545582971084640968463703275606365587241331197419394677288008368877731840 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-146195661447445564523938291448461915734952829711262526703027584918305863323615089351512529163285756181351639548043833905088226920079242872 : Int) * 2281912192497064447968108406094959583210154559493217243657573585374046013170795456454875274144371353466599918087540975600949577250210902388038122825995763318784 + (77335518264235658874848507394165051406311377443952199097005658411037834647418486956147769575730290204242214642826411608171314060266717492209167927213 : Int) * 489747529792007656429398257071149081397103498381702953760642049306511943578475674974654441109388779312118001287616290356277713277520824315) * (878536194111369812467721736346559439535909505404888638808165830369007715070756250735126980545582971084640968463703275606365587241331197419394677288008368877731840 : Int) = (-262253859746057539378597558047799875326528337592099876999681033822120864272188306226886763180557826013628554151311872092486707027514506808059604381114726814053587 : Int) * 489747529792007656429398257071149081397103498381702953760642049306511943578475674974654441109388779312118001287616290356277713277520824315 * 2281912192497064447968108406094959583210154559493217243657573585374046013170795456454875274144371353466599918087540975600949577250210902388038122825995763318784 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS002G030082F04LogY * q11EdgeS002G030082F04LogH0)) + ((2 : Rat) * (((-q11EdgeS002G030082F04LogY) * q11EdgeS002G030082F04LogP6) / ((1 : Rat) - (q11EdgeS002G030082F04LogY ^ 2))))) = N3.frac (-262253859746057539378597558047799875326528337592099876999681033822120864272188306226886763180557826013628554151311872092486707027514506808059604381114726814053587) (878536194111369812467721736346559439535909505404888638808165830369007715070756250735126980545582971084640968463703275606365587241331197419394677288008368877731840) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (878536194111369812467721736346559439535909505404888638808165830369007715070756250735126980545582971084640968463703275606365587241331197419394677288008368877731840 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (815750938243 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (878536194111369812467721736346559439535909505404888638808165830369007715070756250735126980545582971084640968463703275606365587241331197419394677288008368877731840 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-262253859746057539378597558047799875326528337592099876999681033822120864272188306226886763180557826013628554151311872092486707027514506808059604381114726814053587 : Int) * 815750938243 + (1 : Int) * 878536194111369812467721736346559439535909505404888638808165830369007715070756250735126980545582971084640968463703275606365587241331197419394677288008368877731840) * (878536194111369812467721736346559439535909505404888638808165830369007715070756250735126980545582971084640968463703275606365587241331197419394677288008368877731840 : Int) = (-262253859744980573171235787261728390067223384734632484224166613029192322671556555428805252660981420789453970975276079098170829724793455689047448521970080873706707 : Int) * 878536194111369812467721736346559439535909505404888638808165830369007715070756250735126980545582971084640968463703275606365587241331197419394677288008368877731840 * 815750938243 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS002G030082F04LogY * q11EdgeS002G030082F04LogH0)) + ((2 : Rat) * (((-q11EdgeS002G030082F04LogY) * q11EdgeS002G030082F04LogP6) / ((1 : Rat) - (q11EdgeS002G030082F04LogY ^ 2))))) + ((q11EdgeS002G030082F04LogUp - q11EdgeS002G030082F04LogDown) / q11EdgeS002G030082F04LogDown)) = N3.frac (-262253859744980573171235787261728390067223384734632484224166613029192322671556555428805252660981420789453970975276079098170829724793455689047448521970080873706707) (878536194111369812467721736346559439535909505404888638808165830369007715070756250735126980545582971084640968463703275606365587241331197419394677288008368877731840) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (6 : Int) * (693147180559945309418 : Int) * (250000000000000000000 : Int) = (1039720770839917964127 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS002G030082F04LogK : Rat) * L2.hi) = N3.frac (1039720770839917964127) (250000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (878536194111369812467721736346559439535909505404888638808165830369007715070756250735126980545582971084640968463703275606365587241331197419394677288008368877731840 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (83783740435730916258594678530364936784354162731636871224228461300755282885623574327004144720609948261703583570833518562923964237340087644519298294831120384000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-262253859744980573171235787261728390067223384734632484224166613029192322671556555428805252660981420789453970975276079098170829724793455689047448521970080873706707 : Int) * 250000000000000000000 + (1039720770839917964127 : Int) * 878536194111369812467721736346559439535909505404888638808165830369007715070756250735126980545582971084640968463703275606365587241331197419394677288008368877731840) * (83783740435730916258594678530364936784354162731636871224228461300755282885623574327004144720609948261703583570833518562923964237340087644519298294831120384000000000000000000000 : Int) = (323436303717039518528286329588182179451898990937128876395728292283082158251938455138711419283710705651215337736732413567047578422233753189493137450838526294714684527068845687197 : Int) * 878536194111369812467721736346559439535909505404888638808165830369007715070756250735126980545582971084640968463703275606365587241331197419394677288008368877731840 * 250000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS002G030082F04LogY * q11EdgeS002G030082F04LogH0)) + ((2 : Rat) * (((-q11EdgeS002G030082F04LogY) * q11EdgeS002G030082F04LogP6) / ((1 : Rat) - (q11EdgeS002G030082F04LogY ^ 2))))) + ((q11EdgeS002G030082F04LogUp - q11EdgeS002G030082F04LogDown) / q11EdgeS002G030082F04LogDown)) + ((q11EdgeS002G030082F04LogK : Rat) * L2.hi)) = N3.frac (323436303717039518528286329588182179451898990937128876395728292283082158251938455138711419283710705651215337736732413567047578422233753189493137450838526294714684527068845687197) (83783740435730916258594678530364936784354162731636871224228461300755282885623574327004144720609948261703583570833518562923964237340087644519298294831120384000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (83783740435730916258594678530364936784354162731636871224228461300755282885623574327004144720609948261703583570833518562923964237340087644519298294831120384000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (4244522563995 : Int) * 83783740435730916258594678530364936784354162731636871224228461300755282885623574327004144720609948261703583570833518562923964237340087644519298294831120384000000000000000000000 ≤ (323436303711257837918002054029293452757065390620279500666684992500324186449228887262009321222508205755938536768888805083179927431576406216164001379481400780797023044856011308643 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 57668075839895868292583885127301527937990342169470191926352306766059386580971665329479084158725336614513681761292659677695732737613971692285911396583196624616857504728867667968 rfl
  have hInt115 : (323436303711257837918002054029293452757065390620279500666684992500324186449228887262009321222508205755938536768888805083179927431576406216164001379481400780797023044856011308643 : Int) * 1099511627776 < ((4244522563995 : Int)+1) * 83783740435730916258594678530364936784354162731636871224228461300755282885623574327004144720609948261703583570833518562923964237340087644519298294831120384000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 26115664595835047966010793403063408846363820562166679297876154534695896304651908997525060561884611647189901809540858885228231499726115952233386898247923759383142495271132332031 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS002G030082F04LogY * q11EdgeS002G030082F04LogH0)) - ((2 : Rat) * (((-q11EdgeS002G030082F04LogY) * q11EdgeS002G030082F04LogP6) / ((1 : Rat) - (q11EdgeS002G030082F04LogY ^ 2))))) + ((q11EdgeS002G030082F04LogK : Rat) * L2.lo))) = N3.frac (4244522563995) 1099511627776 := root129_rdn_cert (4244522563995 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (83783740435730916258594678530364936784354162731636871224228461300755282885623574327004144720609948261703583570833518562923964237340087644519298294831120384000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((4244522564072 : Int)-1) * 83783740435730916258594678530364936784354162731636871224228461300755282885623574327004144720609948261703583570833518562923964237340087644519298294831120384000000000000000000000 < (323436303717039518528286329588182179451898990937128876395728292283082158251938455138711419283710705651215337736732413567047578422233753189493137450838526294714684527068845687197 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 47128861818947138490064350712042626164720442214893242211554003346163990755863922384298417208634234968739527072909625782592989598512570334490004213366566583787255547330792783871 rfl
  have hInt119 : (323436303717039518528286329588182179451898990937128876395728292283082158251938455138711419283710705651215337736732413567047578422233753189493137450838526294714684527068845687197 : Int) * 1099511627776 ≤ (4244522564072 : Int) * 83783740435730916258594678530364936784354162731636871224228461300755282885623574327004144720609948261703583570833518562923964237340087644519298294831120384000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 36654878616783777768530327818322310619633720516743629012674457954591292129759651942705727511975713292964056497923892780330974638827517310029294081464553800212744452669207216128 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS002G030082F04LogY * q11EdgeS002G030082F04LogH0)) + ((2 : Rat) * (((-q11EdgeS002G030082F04LogY) * q11EdgeS002G030082F04LogP6) / ((1 : Rat) - (q11EdgeS002G030082F04LogY ^ 2))))) + ((q11EdgeS002G030082F04LogUp - q11EdgeS002G030082F04LogDown) / q11EdgeS002G030082F04LogDown)) + ((q11EdgeS002G030082F04LogK : Rat) * L2.hi))) = N3.frac (4244522564072) 1099511627776 := root129_rup_cert (4244522564072 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS002G030082F04LogPositive.lo = N3.frac (4244522563995) (1099511627776) := rfl
  have hBridge122 : q11EdgeS002G030082F04LogPositive.hi = N3.frac (530565320509) (137438953472) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (4244522563995 : Int) * 1099511627776 = (4244522563995 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS002G030082F04LogY * q11EdgeS002G030082F04LogH0)) - ((2 : Rat) * (((-q11EdgeS002G030082F04LogY) * q11EdgeS002G030082F04LogP6) / ((1 : Rat) - (q11EdgeS002G030082F04LogY ^ 2))))) + ((q11EdgeS002G030082F04LogK : Rat) * L2.lo))) = q11EdgeS002G030082F04LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (4244522564072 : Int) * 137438953472 = (530565320509 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS002G030082F04LogY * q11EdgeS002G030082F04LogH0)) + ((2 : Rat) * (((-q11EdgeS002G030082F04LogY) * q11EdgeS002G030082F04LogP6) / ((1 : Rat) - (q11EdgeS002G030082F04LogY ^ 2))))) + ((q11EdgeS002G030082F04LogUp - q11EdgeS002G030082F04LogDown) / q11EdgeS002G030082F04LogDown)) + ((q11EdgeS002G030082F04LogK : Rat) * L2.hi))) = q11EdgeS002G030082F04LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS002G030082F04LogValue : QI := ⟨((4244522563995 : Rat) / 1099511627776), ((530565320509 : Rat) / 137438953472)⟩
theorem q11EdgeS002G030082F04LogValue_exact : logI q11EdgeS002G030082F04LogArgument = q11EdgeS002G030082F04LogValue := by
  refine q11LogI082_exact q11EdgeS002G030082F04LogArgument q11EdgeS002G030082F04LogK q11EdgeS002G030082F04LogPositive q11EdgeS002G030082F04LogValue q11EdgeS002G030082F04LogK_exact q11EdgeS002G030082F04LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G030082F04LogArgument = N3.frac (4704184100956979351422587599452819633355561) (99071007685206487618886951142414025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (99071007685206487618886951142414025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 99071007685206487618886951142414024999999 rfl
  have hInt7 : (0 : Int) * 99071007685206487618886951142414025000000 < (4704184100956979351422587599452819633355561 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4704184100956979351422587599452819633355560 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS002G030082F04LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS002G030082F04LogPositive.lo = N3.frac (4244522563995) (1099511627776) := rfl
  have hBridge10 : q11EdgeS002G030082F04LogPositive.hi = N3.frac (530565320509) (137438953472) := rfl
  have hBridge11 : q11EdgeS002G030082F04LogValue.lo = N3.frac (4244522563995) (1099511627776) := rfl
  have hBridge12 : q11EdgeS002G030082F04LogValue.hi = N3.frac (530565320509) (137438953472) := rfl
  have hInt13 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (4244522563995 : Int) * 1099511627776 = (4244522563995 : Int) * 1099511627776 := rfl
  have hBridge16 : q11EdgeS002G030082F04LogPositive.lo = q11EdgeS002G030082F04LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (530565320509 : Int) * 137438953472 = (530565320509 : Int) * 137438953472 := rfl
  have hBridge20 : q11EdgeS002G030082F04LogPositive.hi = q11EdgeS002G030082F04LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS002G030082F04AtanMagnitude : Rat := ((2168060855776530389581 : Rat) / 60796600287500000000)
def q11EdgeS002G030082F04AtanReduced : Rat := ((60796600287500000000 : Rat) / 2168060855776530389581)
def q11EdgeS002G030082F04AtanRatio : Rat := ((60796600287500000000 : Rat) / 2168060855776530389581)
def q11EdgeS002G030082F04AtanDown : Rat := ((3854052849 : Rat) / 137438953472)
def q11EdgeS002G030082F04AtanUp : Rat := ((30832422793 : Rat) / 1099511627776)
def q11EdgeS002G030082F04AtanIndex : Nat := 0
theorem q11EdgeS002G030082F04AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS002G030082F04AtanArgument = q11EdgeS002G030082F04AtanMagnitude := by
  have hBridge1 : q11EdgeS002G030082F04AtanArgument = N3.frac (2168060855776530389581) (60796600287500000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (60796600287500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 60796600287499999999 rfl
  have hInt5 : (0 : Int) * 60796600287500000000 ≤ (2168060855776530389581 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2168060855776530389581 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS002G030082F04AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS002G030082F04AtanMagnitude = N3.frac (2168060855776530389581) (60796600287500000000) := rfl
  have hInt8 : (60796600287500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (60796600287500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (2168060855776530389581 : Int) * 60796600287500000000 = (2168060855776530389581 : Int) * 60796600287500000000 := rfl
  have hBridge11 : q11EdgeS002G030082F04AtanArgument = q11EdgeS002G030082F04AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS002G030082F04AtanReduced_exact : q11AtanPArg082 q11EdgeS002G030082F04AtanMagnitude = q11EdgeS002G030082F04AtanReduced := by
  have hBridge1 : q11EdgeS002G030082F04AtanMagnitude = N3.frac (2168060855776530389581) (60796600287500000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (60796600287500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 60796600287499999999 rfl
  have hInt5 : (1 : Int) * 60796600287500000000 < (2168060855776530389581 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2107264255489030389580 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS002G030082F04AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (60796600287500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (2168060855776530389581 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (2168060855776530389581 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 60796600287500000000 * (2168060855776530389581 : Int) = (60796600287500000000 : Int) * 1 * (2168060855776530389581 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS002G030082F04AtanMagnitude) = N3.frac (60796600287500000000) (2168060855776530389581) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS002G030082F04AtanReduced = N3.frac (60796600287500000000) (2168060855776530389581) := rfl
  have hInt14 : (2168060855776530389581 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (2168060855776530389581 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (60796600287500000000 : Int) * 2168060855776530389581 = (60796600287500000000 : Int) * 2168060855776530389581 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS002G030082F04AtanMagnitude) = q11EdgeS002G030082F04AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS002G030082F04AtanIndex_exact : atIdx q11EdgeS002G030082F04AtanReduced = q11EdgeS002G030082F04AtanIndex := by
  have hBridge1 : q11EdgeS002G030082F04AtanReduced = N3.frac (60796600287500000000) (2168060855776530389581) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (2168060855776530389581 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2168060855776530389580 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (60796600287500000000 : Int) * 8 < (1 : Int) * 2168060855776530389581 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1681688053476530389580 rfl
  have hBridge13 : q11EdgeS002G030082F04AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS002G030082F04AtanIndex]
theorem q11EdgeS002G030082F04AtanRatio_exact : (q11EdgeS002G030082F04AtanReduced - (q11EdgeS002G030082F04AtanIndex : Rat) / 4) / (1 + q11EdgeS002G030082F04AtanReduced * ((q11EdgeS002G030082F04AtanIndex : Rat) / 4)) = q11EdgeS002G030082F04AtanRatio := by
  have hBridge1 : q11EdgeS002G030082F04AtanReduced = N3.frac (60796600287500000000) (2168060855776530389581) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS002G030082F04AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS002G030082F04AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS002G030082F04AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS002G030082F04AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (2168060855776530389581 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (2168060855776530389581 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((60796600287500000000 : Int) * 1 - (0 : Int) * 2168060855776530389581) * (2168060855776530389581 : Int) = (60796600287500000000 : Int) * 2168060855776530389581 * 1 := rfl
  have hBridge16 : (q11EdgeS002G030082F04AtanReduced - ((q11EdgeS002G030082F04AtanIndex : Rat) / (4 : Rat))) = N3.frac (60796600287500000000) (2168060855776530389581) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (2168060855776530389581 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (60796600287500000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 2168060855776530389581 * 1 := rfl
  have hBridge22 : (q11EdgeS002G030082F04AtanReduced * ((q11EdgeS002G030082F04AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS002G030082F04AtanReduced * ((q11EdgeS002G030082F04AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (2168060855776530389581 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (2168060855776530389581 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (60796600287500000000 : Int) * 1 * (2168060855776530389581 : Int) = (60796600287500000000 : Int) * 2168060855776530389581 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS002G030082F04AtanReduced - ((q11EdgeS002G030082F04AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS002G030082F04AtanReduced * ((q11EdgeS002G030082F04AtanIndex : Rat) / (4 : Rat))))) = N3.frac (60796600287500000000) (2168060855776530389581) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS002G030082F04AtanRatio = N3.frac (60796600287500000000) (2168060855776530389581) := rfl
  have hInt35 : (2168060855776530389581 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (2168060855776530389581 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (60796600287500000000 : Int) * 2168060855776530389581 = (60796600287500000000 : Int) * 2168060855776530389581 := rfl
  have hBridge38 : ((q11EdgeS002G030082F04AtanReduced - ((q11EdgeS002G030082F04AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS002G030082F04AtanReduced * ((q11EdgeS002G030082F04AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS002G030082F04AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS002G030082F04AtanDown_exact : rdn q11EdgeS002G030082F04AtanRatio = q11EdgeS002G030082F04AtanDown := by
  have hBridge1 : q11EdgeS002G030082F04AtanRatio = N3.frac (60796600287500000000) (2168060855776530389581) := rfl
  have hInt2 : 0 < (2168060855776530389581 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (30832422792 : Int) * 2168060855776530389581 ≤ (60796600287500000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1268634143202136269848 rfl
  have hInt4 : (60796600287500000000 : Int) * 1099511627776 < ((30832422792 : Int)+1) * 2168060855776530389581 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 899426712574394119732 rfl
  have hBridge5 : (rdn q11EdgeS002G030082F04AtanRatio) = N3.frac (30832422792) 1099511627776 := root129_rdn_cert (30832422792 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS002G030082F04AtanDown = N3.frac (3854052849) (137438953472) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (30832422792 : Int) * 137438953472 = (3854052849 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS002G030082F04AtanRatio) = q11EdgeS002G030082F04AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS002G030082F04AtanUp_exact : rup q11EdgeS002G030082F04AtanRatio = q11EdgeS002G030082F04AtanUp := by
  have hBridge1 : q11EdgeS002G030082F04AtanRatio = N3.frac (60796600287500000000) (2168060855776530389581) := rfl
  have hInt2 : 0 < (2168060855776530389581 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((30832422793 : Int)-1) * 2168060855776530389581 < (60796600287500000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1268634143202136269847 rfl
  have hInt4 : (60796600287500000000 : Int) * 1099511627776 ≤ (30832422793 : Int) * 2168060855776530389581 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 899426712574394119733 rfl
  have hBridge5 : (rup q11EdgeS002G030082F04AtanRatio) = N3.frac (30832422793) 1099511627776 := root129_rup_cert (30832422793 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS002G030082F04AtanUp = N3.frac (30832422793) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (30832422793 : Int) * 1099511627776 = (30832422793 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS002G030082F04AtanRatio) = q11EdgeS002G030082F04AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS002G030082F04AtanH0 : Rat := ((925646851355419582941558427016982846013441733547272330063989507384566715406095837213170594666012309007013650614973 : Rat) / (385 * 2 ^ 370))
def q11EdgeS002G030082F04AtanH1 : Rat := ((48993064851851438381786074144892510045118882785754133371675055798375569839026585074407553001 : Rat) / (1155 * 2 ^ 296))
def q11EdgeS002G030082F04AtanH2 : Rat := ((518687652302414615462653375701458399659267181047032860566841930925053 : Rat) / (385 * 2 ^ 222))
def q11EdgeS002G030082F04AtanH3 : Rat := ((3922532190994268366652220968884644424290201671 : Rat) / (77 * 2 ^ 148))
def q11EdgeS002G030082F04AtanH4 : Rat := ((207650441735998424251415 : Rat) / (99 * 2 ^ 74))
def q11EdgeS002G030082F04AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS002G030082F04AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS002G030082F04AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS002G030082F04AtanP1 : Rat := ((14853723362885016801 : Rat) / (1 * 2 ^ 74))
def q11EdgeS002G030082F04AtanP2 : Rat := ((220633097741116172510335664662052273601 : Rat) / (1 * 2 ^ 148))
def q11EdgeS002G030082F04AtanP3 : Rat := ((3277222998542910717930358009816985100627807815839133770401 : Rat) / (1 * 2 ^ 222))
def q11EdgeS002G030082F04AtanP4 : Rat := ((48678963818840922304736425564253715720234144570198220484065225108253361507201 : Rat) / (1 * 2 ^ 296))
def q11EdgeS002G030082F04AtanP5 : Rat := ((723063862156951844234435664242156827789999012751523790173474931950952011835194293628361567484001 : Rat) / (1 * 2 ^ 370))
def q11EdgeS002G030082F04AtanP6 : Rat := ((10740190582178586985618872511935123443820022890735257649257042422095940155666250211495579753680472452257398183700801 : Rat) / (1 * 2 ^ 444))
theorem q11EdgeS002G030082F04AtanH6_exact : hsum (-q11EdgeS002G030082F04AtanDown ^ 2) 6 0 = q11EdgeS002G030082F04AtanH6 := by
  have hBridge1 : q11EdgeS002G030082F04AtanDown = N3.frac (3854052849) (137438953472) := rfl
  have hInt2 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (3854052849 : Int) * (3854052849 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (14853723362885016801 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS002G030082F04AtanDown * q11EdgeS002G030082F04AtanDown) = N3.frac (14853723362885016801) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G030082F04AtanDown ^ 2) = (q11EdgeS002G030082F04AtanDown * q11EdgeS002G030082F04AtanDown) := pow_two q11EdgeS002G030082F04AtanDown
  have hBridge8 : (q11EdgeS002G030082F04AtanDown ^ 2) = N3.frac (14853723362885016801) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G030082F04AtanDown ^ 2)) = N3.frac (-14853723362885016801) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (14853723362885016801) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G030082F04AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS002G030082F04AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS002G030082F04AtanH5_exact : hsum (-q11EdgeS002G030082F04AtanDown ^ 2) 5 1 = q11EdgeS002G030082F04AtanH5 := by
  have hBridge1 : q11EdgeS002G030082F04AtanDown = N3.frac (3854052849) (137438953472) := rfl
  have hInt2 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (3854052849 : Int) * (3854052849 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (14853723362885016801 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS002G030082F04AtanDown * q11EdgeS002G030082F04AtanDown) = N3.frac (14853723362885016801) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G030082F04AtanDown ^ 2) = (q11EdgeS002G030082F04AtanDown * q11EdgeS002G030082F04AtanDown) := pow_two q11EdgeS002G030082F04AtanDown
  have hBridge8 : (q11EdgeS002G030082F04AtanDown ^ 2) = N3.frac (14853723362885016801) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G030082F04AtanDown ^ 2)) = N3.frac (-14853723362885016801) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (14853723362885016801) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G030082F04AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G030082F04AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-14853723362885016801 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS002G030082F04AtanDown ^ 2)) * q11EdgeS002G030082F04AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS002G030082F04AtanDown ^ 2)) * q11EdgeS002G030082F04AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS002G030082F04AtanDown ^ 2)) * q11EdgeS002G030082F04AtanH6)) = q11EdgeS002G030082F04AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G030082F04AtanDown ^ 2) 5 0 q11EdgeS002G030082F04AtanH6 q11EdgeS002G030082F04AtanH5 q11EdgeS002G030082F04AtanH6_exact hBridge33
private theorem root158SharedFracBridge_60581a254c11e127 : q11EdgeS002G030082F04AtanH4 = N3.frac (207650441735998424251415) (((99 * 2 ^ 74 : Nat) : Int)) := by simp only [q11EdgeS002G030082F04AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G030082F04AtanH4_exact : hsum (-q11EdgeS002G030082F04AtanDown ^ 2) 4 2 = q11EdgeS002G030082F04AtanH4 := by
  have hBridge1 : q11EdgeS002G030082F04AtanDown = N3.frac (3854052849) (137438953472) := rfl
  have hInt2 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (3854052849 : Int) * (3854052849 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (14853723362885016801 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS002G030082F04AtanDown * q11EdgeS002G030082F04AtanDown) = N3.frac (14853723362885016801) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G030082F04AtanDown ^ 2) = (q11EdgeS002G030082F04AtanDown * q11EdgeS002G030082F04AtanDown) := pow_two q11EdgeS002G030082F04AtanDown
  have hBridge8 : (q11EdgeS002G030082F04AtanDown ^ 2) = N3.frac (14853723362885016801) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G030082F04AtanDown ^ 2)) = N3.frac (-14853723362885016801) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (14853723362885016801) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G030082F04AtanH4 = N3.frac (207650441735998424251415) (((99 * 2 ^ 74 : Nat) : Int)) := root158SharedFracBridge_60581a254c11e127
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G030082F04AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-14853723362885016801 : Int) * (1 : Int) * (((11 * 2 ^ 74 : Nat) : Int) : Int) = (-14853723362885016801 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS002G030082F04AtanDown ^ 2)) * q11EdgeS002G030082F04AtanH5) = N3.frac (-14853723362885016801) (((11 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 74 : Nat) : Int) + (-14853723362885016801 : Int) * 9) * (((99 * 2 ^ 74 : Nat) : Int) : Int) = (207650441735998424251415 : Int) * 9 * ((11 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS002G030082F04AtanDown ^ 2)) * q11EdgeS002G030082F04AtanH5)) = N3.frac (207650441735998424251415) (((99 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (207650441735998424251415 : Int) * ((99 * 2 ^ 74 : Nat) : Int) = (207650441735998424251415 : Int) * ((99 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS002G030082F04AtanDown ^ 2)) * q11EdgeS002G030082F04AtanH5)) = q11EdgeS002G030082F04AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G030082F04AtanDown ^ 2) 4 1 q11EdgeS002G030082F04AtanH5 q11EdgeS002G030082F04AtanH4 q11EdgeS002G030082F04AtanH5_exact hBridge33
private theorem root158SharedFracBridge_c9bfa79e855b0d70 : q11EdgeS002G030082F04AtanH3 = N3.frac (3922532190994268366652220968884644424290201671) (((77 * 2 ^ 148 : Nat) : Int)) := by simp only [q11EdgeS002G030082F04AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G030082F04AtanH3_exact : hsum (-q11EdgeS002G030082F04AtanDown ^ 2) 3 3 = q11EdgeS002G030082F04AtanH3 := by
  have hBridge1 : q11EdgeS002G030082F04AtanDown = N3.frac (3854052849) (137438953472) := rfl
  have hInt2 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (3854052849 : Int) * (3854052849 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (14853723362885016801 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS002G030082F04AtanDown * q11EdgeS002G030082F04AtanDown) = N3.frac (14853723362885016801) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G030082F04AtanDown ^ 2) = (q11EdgeS002G030082F04AtanDown * q11EdgeS002G030082F04AtanDown) := pow_two q11EdgeS002G030082F04AtanDown
  have hBridge8 : (q11EdgeS002G030082F04AtanDown ^ 2) = N3.frac (14853723362885016801) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G030082F04AtanDown ^ 2)) = N3.frac (-14853723362885016801) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (14853723362885016801) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G030082F04AtanH3 = N3.frac (3922532190994268366652220968884644424290201671) (((77 * 2 ^ 148 : Nat) : Int)) := root158SharedFracBridge_c9bfa79e855b0d70
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G030082F04AtanH4 = N3.frac (207650441735998424251415) (((99 * 2 ^ 74 : Nat) : Int)) := root158SharedFracBridge_60581a254c11e127
  have hInt20 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((11 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-14853723362885016801 : Int) * (207650441735998424251415 : Int) * (((11 * 2 ^ 148 : Nat) : Int) : Int) = (-342709135303043751152206728781028680335935 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * ((99 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G030082F04AtanDown ^ 2)) * q11EdgeS002G030082F04AtanH4) = N3.frac (-342709135303043751152206728781028680335935) (((11 * 2 ^ 148 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((77 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 148 : Nat) : Int) + (-342709135303043751152206728781028680335935 : Int) * 7) * (((77 * 2 ^ 148 : Nat) : Int) : Int) = (3922532190994268366652220968884644424290201671 : Int) * 7 * ((11 * 2 ^ 148 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS002G030082F04AtanDown ^ 2)) * q11EdgeS002G030082F04AtanH4)) = N3.frac (3922532190994268366652220968884644424290201671) (((77 * 2 ^ 148 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((77 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt31 : (((77 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt32 : (3922532190994268366652220968884644424290201671 : Int) * ((77 * 2 ^ 148 : Nat) : Int) = (3922532190994268366652220968884644424290201671 : Int) * ((77 * 2 ^ 148 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS002G030082F04AtanDown ^ 2)) * q11EdgeS002G030082F04AtanH4)) = q11EdgeS002G030082F04AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G030082F04AtanDown ^ 2) 3 2 q11EdgeS002G030082F04AtanH4 q11EdgeS002G030082F04AtanH3 q11EdgeS002G030082F04AtanH4_exact hBridge33
private theorem root158SharedFracBridge_a681d1b3242ecf22 : q11EdgeS002G030082F04AtanH2 = N3.frac (518687652302414615462653375701458399659267181047032860566841930925053) (((385 * 2 ^ 222 : Nat) : Int)) := by simp only [q11EdgeS002G030082F04AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G030082F04AtanH2_exact : hsum (-q11EdgeS002G030082F04AtanDown ^ 2) 2 4 = q11EdgeS002G030082F04AtanH2 := by
  have hBridge1 : q11EdgeS002G030082F04AtanDown = N3.frac (3854052849) (137438953472) := rfl
  have hInt2 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (3854052849 : Int) * (3854052849 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (14853723362885016801 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS002G030082F04AtanDown * q11EdgeS002G030082F04AtanDown) = N3.frac (14853723362885016801) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G030082F04AtanDown ^ 2) = (q11EdgeS002G030082F04AtanDown * q11EdgeS002G030082F04AtanDown) := pow_two q11EdgeS002G030082F04AtanDown
  have hBridge8 : (q11EdgeS002G030082F04AtanDown ^ 2) = N3.frac (14853723362885016801) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G030082F04AtanDown ^ 2)) = N3.frac (-14853723362885016801) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (14853723362885016801) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G030082F04AtanH2 = N3.frac (518687652302414615462653375701458399659267181047032860566841930925053) (((385 * 2 ^ 222 : Nat) : Int)) := root158SharedFracBridge_a681d1b3242ecf22
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G030082F04AtanH3 = N3.frac (3922532190994268366652220968884644424290201671) (((77 * 2 ^ 148 : Nat) : Int)) := root158SharedFracBridge_c9bfa79e855b0d70
  have hInt20 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((77 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt22 : (((77 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt23 : (-14853723362885016801 : Int) * (3922532190994268366652220968884644424290201671 : Int) * (((77 * 2 ^ 222 : Nat) : Int) : Int) = (-58264208047040116937332944733898161649569817374631938880513274471 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * ((77 * 2 ^ 148 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G030082F04AtanDown ^ 2)) * q11EdgeS002G030082F04AtanH3) = N3.frac (-58264208047040116937332944733898161649569817374631938880513274471) (((77 * 2 ^ 222 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((77 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt27 : (((385 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((77 * 2 ^ 222 : Nat) : Int) + (-58264208047040116937332944733898161649569817374631938880513274471 : Int) * 5) * (((385 * 2 ^ 222 : Nat) : Int) : Int) = (518687652302414615462653375701458399659267181047032860566841930925053 : Int) * 5 * ((77 * 2 ^ 222 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS002G030082F04AtanDown ^ 2)) * q11EdgeS002G030082F04AtanH3)) = N3.frac (518687652302414615462653375701458399659267181047032860566841930925053) (((385 * 2 ^ 222 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (518687652302414615462653375701458399659267181047032860566841930925053 : Int) * ((385 * 2 ^ 222 : Nat) : Int) = (518687652302414615462653375701458399659267181047032860566841930925053 : Int) * ((385 * 2 ^ 222 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS002G030082F04AtanDown ^ 2)) * q11EdgeS002G030082F04AtanH3)) = q11EdgeS002G030082F04AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G030082F04AtanDown ^ 2) 2 3 q11EdgeS002G030082F04AtanH3 q11EdgeS002G030082F04AtanH2 q11EdgeS002G030082F04AtanH3_exact hBridge33
private theorem root158SharedFracBridge_d5469462b8f126ed : q11EdgeS002G030082F04AtanH1 = N3.frac (48993064851851438381786074144892510045118882785754133371675055798375569839026585074407553001) (((1155 * 2 ^ 296 : Nat) : Int)) := by simp only [q11EdgeS002G030082F04AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G030082F04AtanH1_exact : hsum (-q11EdgeS002G030082F04AtanDown ^ 2) 1 5 = q11EdgeS002G030082F04AtanH1 := by
  have hBridge1 : q11EdgeS002G030082F04AtanDown = N3.frac (3854052849) (137438953472) := rfl
  have hInt2 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (3854052849 : Int) * (3854052849 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (14853723362885016801 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS002G030082F04AtanDown * q11EdgeS002G030082F04AtanDown) = N3.frac (14853723362885016801) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G030082F04AtanDown ^ 2) = (q11EdgeS002G030082F04AtanDown * q11EdgeS002G030082F04AtanDown) := pow_two q11EdgeS002G030082F04AtanDown
  have hBridge8 : (q11EdgeS002G030082F04AtanDown ^ 2) = N3.frac (14853723362885016801) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G030082F04AtanDown ^ 2)) = N3.frac (-14853723362885016801) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (14853723362885016801) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G030082F04AtanH1 = N3.frac (48993064851851438381786074144892510045118882785754133371675055798375569839026585074407553001) (((1155 * 2 ^ 296 : Nat) : Int)) := root158SharedFracBridge_d5469462b8f126ed
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G030082F04AtanH2 = N3.frac (518687652302414615462653375701458399659267181047032860566841930925053) (((385 * 2 ^ 222 : Nat) : Int)) := root158SharedFracBridge_a681d1b3242ecf22
  have hInt20 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((385 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt22 : (((385 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt23 : (-14853723362885016801 : Int) * (518687652302414615462653375701458399659267181047032860566841930925053 : Int) * (((385 * 2 ^ 296 : Nat) : Int) : Int) = (-7704442899044356349466744152717318394025145610819219752357921404743395509568139376815453 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * ((385 * 2 ^ 222 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G030082F04AtanDown ^ 2)) * q11EdgeS002G030082F04AtanH2) = N3.frac (-7704442899044356349466744152717318394025145610819219752357921404743395509568139376815453) (((385 * 2 ^ 296 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((385 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt27 : (((1155 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt28 : ((1 : Int) * ((385 * 2 ^ 296 : Nat) : Int) + (-7704442899044356349466744152717318394025145610819219752357921404743395509568139376815453 : Int) * 3) * (((1155 * 2 ^ 296 : Nat) : Int) : Int) = (48993064851851438381786074144892510045118882785754133371675055798375569839026585074407553001 : Int) * 3 * ((385 * 2 ^ 296 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS002G030082F04AtanDown ^ 2)) * q11EdgeS002G030082F04AtanH2)) = N3.frac (48993064851851438381786074144892510045118882785754133371675055798375569839026585074407553001) (((1155 * 2 ^ 296 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((1155 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt31 : (((1155 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt32 : (48993064851851438381786074144892510045118882785754133371675055798375569839026585074407553001 : Int) * ((1155 * 2 ^ 296 : Nat) : Int) = (48993064851851438381786074144892510045118882785754133371675055798375569839026585074407553001 : Int) * ((1155 * 2 ^ 296 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS002G030082F04AtanDown ^ 2)) * q11EdgeS002G030082F04AtanH2)) = q11EdgeS002G030082F04AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G030082F04AtanDown ^ 2) 1 4 q11EdgeS002G030082F04AtanH2 q11EdgeS002G030082F04AtanH1 q11EdgeS002G030082F04AtanH2_exact hBridge33
private theorem root158SharedFracBridge_50a9b89f9bd4999e : q11EdgeS002G030082F04AtanH0 = N3.frac (925646851355419582941558427016982846013441733547272330063989507384566715406095837213170594666012309007013650614973) (((385 * 2 ^ 370 : Nat) : Int)) := by simp only [q11EdgeS002G030082F04AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G030082F04AtanH0_exact : hsum (-q11EdgeS002G030082F04AtanDown ^ 2) 0 6 = q11EdgeS002G030082F04AtanH0 := by
  have hBridge1 : q11EdgeS002G030082F04AtanDown = N3.frac (3854052849) (137438953472) := rfl
  have hInt2 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (3854052849 : Int) * (3854052849 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (14853723362885016801 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS002G030082F04AtanDown * q11EdgeS002G030082F04AtanDown) = N3.frac (14853723362885016801) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G030082F04AtanDown ^ 2) = (q11EdgeS002G030082F04AtanDown * q11EdgeS002G030082F04AtanDown) := pow_two q11EdgeS002G030082F04AtanDown
  have hBridge8 : (q11EdgeS002G030082F04AtanDown ^ 2) = N3.frac (14853723362885016801) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G030082F04AtanDown ^ 2)) = N3.frac (-14853723362885016801) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (14853723362885016801) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G030082F04AtanH0 = N3.frac (925646851355419582941558427016982846013441733547272330063989507384566715406095837213170594666012309007013650614973) (((385 * 2 ^ 370 : Nat) : Int)) := root158SharedFracBridge_50a9b89f9bd4999e
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G030082F04AtanH1 = N3.frac (48993064851851438381786074144892510045118882785754133371675055798375569839026585074407553001) (((1155 * 2 ^ 296 : Nat) : Int)) := root158SharedFracBridge_d5469462b8f126ed
  have hInt20 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((1155 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt22 : (((385 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt23 : (-14853723362885016801 : Int) * (48993064851851438381786074144892510045118882785754133371675055798375569839026585074407553001 : Int) * (((385 * 2 ^ 370 : Nat) : Int) : Int) = (-242576477336428821590403461245383659147354534343695763652885232291370655087395537958098457198904476296394323267 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * ((1155 * 2 ^ 296 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G030082F04AtanDown ^ 2)) * q11EdgeS002G030082F04AtanH1) = N3.frac (-242576477336428821590403461245383659147354534343695763652885232291370655087395537958098457198904476296394323267) (((385 * 2 ^ 370 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((385 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt27 : (((385 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((385 * 2 ^ 370 : Nat) : Int) + (-242576477336428821590403461245383659147354534343695763652885232291370655087395537958098457198904476296394323267 : Int) * 1) * (((385 * 2 ^ 370 : Nat) : Int) : Int) = (925646851355419582941558427016982846013441733547272330063989507384566715406095837213170594666012309007013650614973 : Int) * 1 * ((385 * 2 ^ 370 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS002G030082F04AtanDown ^ 2)) * q11EdgeS002G030082F04AtanH1)) = N3.frac (925646851355419582941558427016982846013441733547272330063989507384566715406095837213170594666012309007013650614973) (((385 * 2 ^ 370 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (925646851355419582941558427016982846013441733547272330063989507384566715406095837213170594666012309007013650614973 : Int) * ((385 * 2 ^ 370 : Nat) : Int) = (925646851355419582941558427016982846013441733547272330063989507384566715406095837213170594666012309007013650614973 : Int) * ((385 * 2 ^ 370 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS002G030082F04AtanDown ^ 2)) * q11EdgeS002G030082F04AtanH1)) = q11EdgeS002G030082F04AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G030082F04AtanDown ^ 2) 0 5 q11EdgeS002G030082F04AtanH1 q11EdgeS002G030082F04AtanH0 q11EdgeS002G030082F04AtanH1_exact hBridge33
theorem q11EdgeS002G030082F04AtanP0_exact : (q11EdgeS002G030082F04AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS002G030082F04AtanP0 := by
  have hBridge1 : q11EdgeS002G030082F04AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS002G030082F04AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_bce6f3197a970f25 : q11EdgeS002G030082F04AtanP1 = N3.frac (14853723362885016801) (((1 * 2 ^ 74 : Nat) : Int)) := by simp only [q11EdgeS002G030082F04AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G030082F04AtanP1_exact : (q11EdgeS002G030082F04AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS002G030082F04AtanP1 := by
  have hBridge1 : q11EdgeS002G030082F04AtanP1 = N3.frac (14853723362885016801) (((1 * 2 ^ 74 : Nat) : Int)) := root158SharedFracBridge_bce6f3197a970f25
  have hBridge2 : q11EdgeS002G030082F04AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS002G030082F04AtanDown = N3.frac (3854052849) (137438953472) := rfl
  have hInt4 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (3854052849 : Int) * (3854052849 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (14853723362885016801 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge8 : (q11EdgeS002G030082F04AtanDown * q11EdgeS002G030082F04AtanDown) = N3.frac (14853723362885016801) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G030082F04AtanDown ^ 2) = (q11EdgeS002G030082F04AtanDown * q11EdgeS002G030082F04AtanDown) := pow_two q11EdgeS002G030082F04AtanDown
  have hBridge10 : (q11EdgeS002G030082F04AtanDown ^ 2) = N3.frac (14853723362885016801) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (14853723362885016801 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (14853723362885016801 : Int) * 1 * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G030082F04AtanP0 * (q11EdgeS002G030082F04AtanDown ^ 2)) = N3.frac (14853723362885016801) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (14853723362885016801 : Int) * ((1 * 2 ^ 74 : Nat) : Int) = (14853723362885016801 : Int) * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G030082F04AtanP0 * (q11EdgeS002G030082F04AtanDown ^ 2)) = q11EdgeS002G030082F04AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G030082F04AtanDown ^ 2) 0 q11EdgeS002G030082F04AtanP0 q11EdgeS002G030082F04AtanP1 q11EdgeS002G030082F04AtanP0_exact hBridge19
private theorem root158SharedFracBridge_3d5f4e7adbddc292 : q11EdgeS002G030082F04AtanP2 = N3.frac (220633097741116172510335664662052273601) (((1 * 2 ^ 148 : Nat) : Int)) := by simp only [q11EdgeS002G030082F04AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G030082F04AtanP2_exact : (q11EdgeS002G030082F04AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS002G030082F04AtanP2 := by
  have hBridge1 : q11EdgeS002G030082F04AtanP2 = N3.frac (220633097741116172510335664662052273601) (((1 * 2 ^ 148 : Nat) : Int)) := root158SharedFracBridge_3d5f4e7adbddc292
  have hBridge2 : q11EdgeS002G030082F04AtanP1 = N3.frac (14853723362885016801) (((1 * 2 ^ 74 : Nat) : Int)) := root158SharedFracBridge_bce6f3197a970f25
  have hBridge3 : q11EdgeS002G030082F04AtanDown = N3.frac (3854052849) (137438953472) := rfl
  have hInt4 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (3854052849 : Int) * (3854052849 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (14853723362885016801 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge8 : (q11EdgeS002G030082F04AtanDown * q11EdgeS002G030082F04AtanDown) = N3.frac (14853723362885016801) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G030082F04AtanDown ^ 2) = (q11EdgeS002G030082F04AtanDown * q11EdgeS002G030082F04AtanDown) := pow_two q11EdgeS002G030082F04AtanDown
  have hBridge10 : (q11EdgeS002G030082F04AtanDown ^ 2) = N3.frac (14853723362885016801) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (14853723362885016801 : Int) * (14853723362885016801 : Int) * (((1 * 2 ^ 148 : Nat) : Int) : Int) = (220633097741116172510335664662052273601 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G030082F04AtanP1 * (q11EdgeS002G030082F04AtanDown ^ 2)) = N3.frac (220633097741116172510335664662052273601) (((1 * 2 ^ 148 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (220633097741116172510335664662052273601 : Int) * ((1 * 2 ^ 148 : Nat) : Int) = (220633097741116172510335664662052273601 : Int) * ((1 * 2 ^ 148 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G030082F04AtanP1 * (q11EdgeS002G030082F04AtanDown ^ 2)) = q11EdgeS002G030082F04AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G030082F04AtanDown ^ 2) 1 q11EdgeS002G030082F04AtanP1 q11EdgeS002G030082F04AtanP2 q11EdgeS002G030082F04AtanP1_exact hBridge19
private theorem root158SharedFracBridge_f1c5fc91874436e5 : q11EdgeS002G030082F04AtanP3 = N3.frac (3277222998542910717930358009816985100627807815839133770401) (((1 * 2 ^ 222 : Nat) : Int)) := by simp only [q11EdgeS002G030082F04AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G030082F04AtanP3_exact : (q11EdgeS002G030082F04AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS002G030082F04AtanP3 := by
  have hBridge1 : q11EdgeS002G030082F04AtanP3 = N3.frac (3277222998542910717930358009816985100627807815839133770401) (((1 * 2 ^ 222 : Nat) : Int)) := root158SharedFracBridge_f1c5fc91874436e5
  have hBridge2 : q11EdgeS002G030082F04AtanP2 = N3.frac (220633097741116172510335664662052273601) (((1 * 2 ^ 148 : Nat) : Int)) := root158SharedFracBridge_3d5f4e7adbddc292
  have hBridge3 : q11EdgeS002G030082F04AtanDown = N3.frac (3854052849) (137438953472) := rfl
  have hInt4 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (3854052849 : Int) * (3854052849 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (14853723362885016801 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge8 : (q11EdgeS002G030082F04AtanDown * q11EdgeS002G030082F04AtanDown) = N3.frac (14853723362885016801) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G030082F04AtanDown ^ 2) = (q11EdgeS002G030082F04AtanDown * q11EdgeS002G030082F04AtanDown) := pow_two q11EdgeS002G030082F04AtanDown
  have hBridge10 : (q11EdgeS002G030082F04AtanDown ^ 2) = N3.frac (14853723362885016801) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (220633097741116172510335664662052273601 : Int) * (14853723362885016801 : Int) * (((1 * 2 ^ 222 : Nat) : Int) : Int) = (3277222998542910717930358009816985100627807815839133770401 : Int) * ((1 * 2 ^ 148 : Nat) : Int) * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G030082F04AtanP2 * (q11EdgeS002G030082F04AtanDown ^ 2)) = N3.frac (3277222998542910717930358009816985100627807815839133770401) (((1 * 2 ^ 222 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (3277222998542910717930358009816985100627807815839133770401 : Int) * ((1 * 2 ^ 222 : Nat) : Int) = (3277222998542910717930358009816985100627807815839133770401 : Int) * ((1 * 2 ^ 222 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G030082F04AtanP2 * (q11EdgeS002G030082F04AtanDown ^ 2)) = q11EdgeS002G030082F04AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G030082F04AtanDown ^ 2) 2 q11EdgeS002G030082F04AtanP2 q11EdgeS002G030082F04AtanP3 q11EdgeS002G030082F04AtanP2_exact hBridge19
private theorem root158SharedFracBridge_5ff776843e19c1ea : q11EdgeS002G030082F04AtanP4 = N3.frac (48678963818840922304736425564253715720234144570198220484065225108253361507201) (((1 * 2 ^ 296 : Nat) : Int)) := by simp only [q11EdgeS002G030082F04AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G030082F04AtanP4_exact : (q11EdgeS002G030082F04AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS002G030082F04AtanP4 := by
  have hBridge1 : q11EdgeS002G030082F04AtanP4 = N3.frac (48678963818840922304736425564253715720234144570198220484065225108253361507201) (((1 * 2 ^ 296 : Nat) : Int)) := root158SharedFracBridge_5ff776843e19c1ea
  have hBridge2 : q11EdgeS002G030082F04AtanP3 = N3.frac (3277222998542910717930358009816985100627807815839133770401) (((1 * 2 ^ 222 : Nat) : Int)) := root158SharedFracBridge_f1c5fc91874436e5
  have hBridge3 : q11EdgeS002G030082F04AtanDown = N3.frac (3854052849) (137438953472) := rfl
  have hInt4 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (3854052849 : Int) * (3854052849 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (14853723362885016801 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge8 : (q11EdgeS002G030082F04AtanDown * q11EdgeS002G030082F04AtanDown) = N3.frac (14853723362885016801) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G030082F04AtanDown ^ 2) = (q11EdgeS002G030082F04AtanDown * q11EdgeS002G030082F04AtanDown) := pow_two q11EdgeS002G030082F04AtanDown
  have hBridge10 : (q11EdgeS002G030082F04AtanDown ^ 2) = N3.frac (14853723362885016801) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (3277222998542910717930358009816985100627807815839133770401 : Int) * (14853723362885016801 : Int) * (((1 * 2 ^ 296 : Nat) : Int) : Int) = (48678963818840922304736425564253715720234144570198220484065225108253361507201 : Int) * ((1 * 2 ^ 222 : Nat) : Int) * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G030082F04AtanP3 * (q11EdgeS002G030082F04AtanDown ^ 2)) = N3.frac (48678963818840922304736425564253715720234144570198220484065225108253361507201) (((1 * 2 ^ 296 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (48678963818840922304736425564253715720234144570198220484065225108253361507201 : Int) * ((1 * 2 ^ 296 : Nat) : Int) = (48678963818840922304736425564253715720234144570198220484065225108253361507201 : Int) * ((1 * 2 ^ 296 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G030082F04AtanP3 * (q11EdgeS002G030082F04AtanDown ^ 2)) = q11EdgeS002G030082F04AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G030082F04AtanDown ^ 2) 3 q11EdgeS002G030082F04AtanP3 q11EdgeS002G030082F04AtanP4 q11EdgeS002G030082F04AtanP3_exact hBridge19
private theorem root158SharedFracBridge_94c537ad4812efc4 : q11EdgeS002G030082F04AtanP5 = N3.frac (723063862156951844234435664242156827789999012751523790173474931950952011835194293628361567484001) (((1 * 2 ^ 370 : Nat) : Int)) := by simp only [q11EdgeS002G030082F04AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G030082F04AtanP5_exact : (q11EdgeS002G030082F04AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS002G030082F04AtanP5 := by
  have hBridge1 : q11EdgeS002G030082F04AtanP5 = N3.frac (723063862156951844234435664242156827789999012751523790173474931950952011835194293628361567484001) (((1 * 2 ^ 370 : Nat) : Int)) := root158SharedFracBridge_94c537ad4812efc4
  have hBridge2 : q11EdgeS002G030082F04AtanP4 = N3.frac (48678963818840922304736425564253715720234144570198220484065225108253361507201) (((1 * 2 ^ 296 : Nat) : Int)) := root158SharedFracBridge_5ff776843e19c1ea
  have hBridge3 : q11EdgeS002G030082F04AtanDown = N3.frac (3854052849) (137438953472) := rfl
  have hInt4 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (3854052849 : Int) * (3854052849 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (14853723362885016801 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge8 : (q11EdgeS002G030082F04AtanDown * q11EdgeS002G030082F04AtanDown) = N3.frac (14853723362885016801) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G030082F04AtanDown ^ 2) = (q11EdgeS002G030082F04AtanDown * q11EdgeS002G030082F04AtanDown) := pow_two q11EdgeS002G030082F04AtanDown
  have hBridge10 : (q11EdgeS002G030082F04AtanDown ^ 2) = N3.frac (14853723362885016801) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (48678963818840922304736425564253715720234144570198220484065225108253361507201 : Int) * (14853723362885016801 : Int) * (((1 * 2 ^ 370 : Nat) : Int) : Int) = (723063862156951844234435664242156827789999012751523790173474931950952011835194293628361567484001 : Int) * ((1 * 2 ^ 296 : Nat) : Int) * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G030082F04AtanP4 * (q11EdgeS002G030082F04AtanDown ^ 2)) = N3.frac (723063862156951844234435664242156827789999012751523790173474931950952011835194293628361567484001) (((1 * 2 ^ 370 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (723063862156951844234435664242156827789999012751523790173474931950952011835194293628361567484001 : Int) * ((1 * 2 ^ 370 : Nat) : Int) = (723063862156951844234435664242156827789999012751523790173474931950952011835194293628361567484001 : Int) * ((1 * 2 ^ 370 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G030082F04AtanP4 * (q11EdgeS002G030082F04AtanDown ^ 2)) = q11EdgeS002G030082F04AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G030082F04AtanDown ^ 2) 4 q11EdgeS002G030082F04AtanP4 q11EdgeS002G030082F04AtanP5 q11EdgeS002G030082F04AtanP4_exact hBridge19
private theorem root158SharedFracBridge_dcf681cb87b59788 : q11EdgeS002G030082F04AtanP6 = N3.frac (10740190582178586985618872511935123443820022890735257649257042422095940155666250211495579753680472452257398183700801) (((1 * 2 ^ 444 : Nat) : Int)) := by simp only [q11EdgeS002G030082F04AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G030082F04AtanP6_exact : (q11EdgeS002G030082F04AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS002G030082F04AtanP6 := by
  have hBridge1 : q11EdgeS002G030082F04AtanP6 = N3.frac (10740190582178586985618872511935123443820022890735257649257042422095940155666250211495579753680472452257398183700801) (((1 * 2 ^ 444 : Nat) : Int)) := root158SharedFracBridge_dcf681cb87b59788
  have hBridge2 : q11EdgeS002G030082F04AtanP5 = N3.frac (723063862156951844234435664242156827789999012751523790173474931950952011835194293628361567484001) (((1 * 2 ^ 370 : Nat) : Int)) := root158SharedFracBridge_94c537ad4812efc4
  have hBridge3 : q11EdgeS002G030082F04AtanDown = N3.frac (3854052849) (137438953472) := rfl
  have hInt4 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (3854052849 : Int) * (3854052849 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (14853723362885016801 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge8 : (q11EdgeS002G030082F04AtanDown * q11EdgeS002G030082F04AtanDown) = N3.frac (14853723362885016801) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G030082F04AtanDown ^ 2) = (q11EdgeS002G030082F04AtanDown * q11EdgeS002G030082F04AtanDown) := pow_two q11EdgeS002G030082F04AtanDown
  have hBridge10 : (q11EdgeS002G030082F04AtanDown ^ 2) = N3.frac (14853723362885016801) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 444 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 444 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (723063862156951844234435664242156827789999012751523790173474931950952011835194293628361567484001 : Int) * (14853723362885016801 : Int) * (((1 * 2 ^ 444 : Nat) : Int) : Int) = (10740190582178586985618872511935123443820022890735257649257042422095940155666250211495579753680472452257398183700801 : Int) * ((1 * 2 ^ 370 : Nat) : Int) * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G030082F04AtanP5 * (q11EdgeS002G030082F04AtanDown ^ 2)) = N3.frac (10740190582178586985618872511935123443820022890735257649257042422095940155666250211495579753680472452257398183700801) (((1 * 2 ^ 444 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 444 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 444 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 444 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 444 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (10740190582178586985618872511935123443820022890735257649257042422095940155666250211495579753680472452257398183700801 : Int) * ((1 * 2 ^ 444 : Nat) : Int) = (10740190582178586985618872511935123443820022890735257649257042422095940155666250211495579753680472452257398183700801 : Int) * ((1 * 2 ^ 444 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G030082F04AtanP5 * (q11EdgeS002G030082F04AtanDown ^ 2)) = q11EdgeS002G030082F04AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G030082F04AtanDown ^ 2) 5 q11EdgeS002G030082F04AtanP5 q11EdgeS002G030082F04AtanP6 q11EdgeS002G030082F04AtanP5_exact hBridge19
def q11EdgeS002G030082F04AtanSeries : QI := ⟨((876044213403120912327767183984511621158959651866495626253817325751124793087587598725975562122776565932454011448206534063659273558301539669743235919 : Rat) / (5005 * 2 ^ 481)), ((876044213431541442165104937117033896250843882144057269760419898854868494998845287891845491514460674831865178726649323529426545208844776783613791409 : Rat) / (5005 * 2 ^ 481))⟩
def q11EdgeS002G030082F04AtanShifted : QI := ⟨((876044213403120912327767183984511621158959651866495626253817325751124793087587598725975562122776565932454011448206534063659273558301539669743235919 : Rat) / (5005 * 2 ^ 481)), ((876044213431541442165104937117033896250843882144057269760419898854868494998845287891845491514460674831865178726649323529426545208844776783613791409 : Rat) / (5005 * 2 ^ 481))⟩
def q11EdgeS002G030082F04AtanPositive : QI := ⟨((919519494214346621459848633268900793509465140247651911414401644592438484527089107324887867740078426182422553645707186900395060421284658680322705964313569846671571 : Rat) / (95462799072265625 * 2 ^ 481)), ((919519494214888700050119272079551384144240934689422648435071961482089315902435453130916611196339362503422318807922811950411780421612143547223869574252160443434797 : Rat) / (95462799072265625 * 2 ^ 481))⟩
def q11EdgeS002G030082F04AtanValue : QI := ⟨((848142240631 : Rat) / 549755813888), ((106017780079 : Rat) / 68719476736)⟩
private theorem root158SharedFracBridge_1b222fe75c869a38 : q11EdgeS002G030082F04AtanSeries.lo = N3.frac (876044213403120912327767183984511621158959651866495626253817325751124793087587598725975562122776565932454011448206534063659273558301539669743235919) (((5005 * 2 ^ 481 : Nat) : Int)) := by simp only [q11EdgeS002G030082F04AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_dc29b6e6e47b6a4b : q11EdgeS002G030082F04AtanSeries.hi = N3.frac (876044213431541442165104937117033896250843882144057269760419898854868494998845287891845491514460674831865178726649323529426545208844776783613791409) (((5005 * 2 ^ 481 : Nat) : Int)) := by simp only [q11EdgeS002G030082F04AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G030082F04AtanSeries_exact : atser q11EdgeS002G030082F04AtanRatio = q11EdgeS002G030082F04AtanSeries := by
  refine q11Atser082_exact q11EdgeS002G030082F04AtanRatio q11EdgeS002G030082F04AtanDown q11EdgeS002G030082F04AtanUp q11EdgeS002G030082F04AtanH0 q11EdgeS002G030082F04AtanP6 q11EdgeS002G030082F04AtanSeries
    q11EdgeS002G030082F04AtanDown_exact q11EdgeS002G030082F04AtanUp_exact q11EdgeS002G030082F04AtanH0_exact q11EdgeS002G030082F04AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G030082F04AtanDown = N3.frac (3854052849) (137438953472) := rfl
  have hBridge5 : q11EdgeS002G030082F04AtanUp = N3.frac (30832422793) (1099511627776) := rfl
  have hBridge6 : q11EdgeS002G030082F04AtanH0 = N3.frac (925646851355419582941558427016982846013441733547272330063989507384566715406095837213170594666012309007013650614973) (((385 * 2 ^ 370 : Nat) : Int)) := root158SharedFracBridge_50a9b89f9bd4999e
  have hBridge7 : q11EdgeS002G030082F04AtanP6 = N3.frac (10740190582178586985618872511935123443820022890735257649257042422095940155666250211495579753680472452257398183700801) (((1 * 2 ^ 444 : Nat) : Int)) := root158SharedFracBridge_dcf681cb87b59788
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (137438953472 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 137438953471 rfl
  have hInt10 : (0 : Int) * 137438953472 ≤ (3854052849 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3854052849 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS002G030082F04AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((385 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt14 : (((385 * 2 ^ 407 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 407 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt15 : (3854052849 : Int) * (925646851355419582941558427016982846013441733547272330063989507384566715406095837213170594666012309007013650614973 : Int) * (((385 * 2 ^ 407 : Nat) : Int) : Int) = (3567491884634234355226305056144761309062233405473363799861987113241595888141435853378460350695568942997549321134527292708077 : Int) * 137438953472 * ((385 * 2 ^ 370 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS002G030082F04AtanDown * q11EdgeS002G030082F04AtanH0) = N3.frac (3567491884634234355226305056144761309062233405473363799861987113241595888141435853378460350695568942997549321134527292708077) (((385 * 2 ^ 407 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 444 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 444 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (3854052849 : Int) * (10740190582178586985618872511935123443820022890735257649257042422095940155666250211495579753680472452257398183700801 : Int) * (((1 * 2 ^ 481 : Nat) : Int) : Int) = (41393262112048351798718737632791349011821250665283435447868147080192718708279015120761391700578943090288641951219497457632049 : Int) * 137438953472 * ((1 * 2 ^ 444 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS002G030082F04AtanDown * q11EdgeS002G030082F04AtanP6) = N3.frac (41393262112048351798718737632791349011821250665283435447868147080192718708279015120761391700578943090288641951219497457632049) (((1 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (41393262112048351798718737632791349011821250665283435447868147080192718708279015120761391700578943090288641951219497457632049 : Int) * 1 * (((13 * 2 ^ 481 : Nat) : Int) : Int) = (41393262112048351798718737632791349011821250665283435447868147080192718708279015120761391700578943090288641951219497457632049 : Int) * ((1 * 2 ^ 481 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS002G030082F04AtanDown * q11EdgeS002G030082F04AtanP6) / (13 : Rat)) = N3.frac (41393262112048351798718737632791349011821250665283435447868147080192718708279015120761391700578943090288641951219497457632049) (((13 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((385 * 2 ^ 407 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 407 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt30 : (((13 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((5005 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt32 : ((3567491884634234355226305056144761309062233405473363799861987113241595888141435853378460350695568942997549321134527292708077 : Int) * ((13 * 2 ^ 481 : Nat) : Int) - (41393262112048351798718737632791349011821250665283435447868147080192718708279015120761391700578943090288641951219497457632049 : Int) * ((385 * 2 ^ 407 : Nat) : Int)) * (((5005 * 2 ^ 481 : Nat) : Int) : Int) = (876044213403120912327767183984511621158959651866495626253817325751124793087587598725975562122776565932454011448206534063659273558301539669743235919 : Int) * ((385 * 2 ^ 407 : Nat) : Int) * ((13 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS002G030082F04AtanDown * q11EdgeS002G030082F04AtanH0) - ((q11EdgeS002G030082F04AtanDown * q11EdgeS002G030082F04AtanP6) / (13 : Rat))) = N3.frac (876044213403120912327767183984511621158959651866495626253817325751124793087587598725975562122776565932454011448206534063659273558301539669743235919) (((5005 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((385 * 2 ^ 407 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 407 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt35 : (((13 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((5005 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt37 : ((3567491884634234355226305056144761309062233405473363799861987113241595888141435853378460350695568942997549321134527292708077 : Int) * ((13 * 2 ^ 481 : Nat) : Int) + (41393262112048351798718737632791349011821250665283435447868147080192718708279015120761391700578943090288641951219497457632049 : Int) * ((385 * 2 ^ 407 : Nat) : Int)) * (((5005 * 2 ^ 481 : Nat) : Int) : Int) = (876044213403120912359639995810788852043973079843744964992919688763393038382446071977723955528151407575440283057652320243181527860740552712119913649 : Int) * ((385 * 2 ^ 407 : Nat) : Int) * ((13 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS002G030082F04AtanDown * q11EdgeS002G030082F04AtanH0) + ((q11EdgeS002G030082F04AtanDown * q11EdgeS002G030082F04AtanP6) / (13 : Rat))) = N3.frac (876044213403120912359639995810788852043973079843744964992919688763393038382446071977723955528151407575440283057652320243181527860740552712119913649) (((5005 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((30832422793 : Int) * 137438953472 - (3854052849 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 137438953472 := rfl
  have hBridge43 : (q11EdgeS002G030082F04AtanUp - q11EdgeS002G030082F04AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((5005 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((5005 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt47 : ((876044213403120912359639995810788852043973079843744964992919688763393038382446071977723955528151407575440283057652320243181527860740552712119913649 : Int) * 1099511627776 + (1 : Int) * ((5005 * 2 ^ 481 : Nat) : Int)) * (((5005 * 2 ^ 481 : Nat) : Int) : Int) = (876044213431541442165104937117033896250843882144057269760419898854868494998845287891845491514460674831865178726649323529426545208844776783613791409 : Int) * ((5005 * 2 ^ 481 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS002G030082F04AtanDown * q11EdgeS002G030082F04AtanH0) + ((q11EdgeS002G030082F04AtanDown * q11EdgeS002G030082F04AtanP6) / (13 : Rat))) + (q11EdgeS002G030082F04AtanUp - q11EdgeS002G030082F04AtanDown)) = N3.frac (876044213431541442165104937117033896250843882144057269760419898854868494998845287891845491514460674831865178726649323529426545208844776783613791409) (((5005 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS002G030082F04AtanSeries.lo = N3.frac (876044213403120912327767183984511621158959651866495626253817325751124793087587598725975562122776565932454011448206534063659273558301539669743235919) (((5005 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_1b222fe75c869a38
  have hBridge52 : q11EdgeS002G030082F04AtanSeries.hi = N3.frac (876044213431541442165104937117033896250843882144057269760419898854868494998845287891845491514460674831865178726649323529426545208844776783613791409) (((5005 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_dc29b6e6e47b6a4b
  have hInt53 : (((5005 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt54 : (((5005 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt55 : (876044213403120912327767183984511621158959651866495626253817325751124793087587598725975562122776565932454011448206534063659273558301539669743235919 : Int) * ((5005 * 2 ^ 481 : Nat) : Int) = (876044213403120912327767183984511621158959651866495626253817325751124793087587598725975562122776565932454011448206534063659273558301539669743235919 : Int) * ((5005 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS002G030082F04AtanDown * q11EdgeS002G030082F04AtanH0) - ((q11EdgeS002G030082F04AtanDown * q11EdgeS002G030082F04AtanP6) / (13 : Rat))) = q11EdgeS002G030082F04AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((5005 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt58 : (((5005 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt59 : (876044213431541442165104937117033896250843882144057269760419898854868494998845287891845491514460674831865178726649323529426545208844776783613791409 : Int) * ((5005 * 2 ^ 481 : Nat) : Int) = (876044213431541442165104937117033896250843882144057269760419898854868494998845287891845491514460674831865178726649323529426545208844776783613791409 : Int) * ((5005 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS002G030082F04AtanDown * q11EdgeS002G030082F04AtanH0) + ((q11EdgeS002G030082F04AtanDown * q11EdgeS002G030082F04AtanP6) / (13 : Rat))) + (q11EdgeS002G030082F04AtanUp - q11EdgeS002G030082F04AtanDown)) = q11EdgeS002G030082F04AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_44463db9b117ea19 : q11EdgeS002G030082F04AtanShifted.lo = N3.frac (876044213403120912327767183984511621158959651866495626253817325751124793087587598725975562122776565932454011448206534063659273558301539669743235919) (((5005 * 2 ^ 481 : Nat) : Int)) := by simp only [q11EdgeS002G030082F04AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_de30d5ade6d070ac : q11EdgeS002G030082F04AtanShifted.hi = N3.frac (876044213431541442165104937117033896250843882144057269760419898854868494998845287891845491514460674831865178726649323529426545208844776783613791409) (((5005 * 2 ^ 481 : Nat) : Int)) := by simp only [q11EdgeS002G030082F04AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G030082F04AtanShifted_exact : atanS q11EdgeS002G030082F04AtanReduced = q11EdgeS002G030082F04AtanShifted := by
  refine q11AtanS082_exact q11EdgeS002G030082F04AtanReduced q11EdgeS002G030082F04AtanRatio q11EdgeS002G030082F04AtanIndex q11EdgeS002G030082F04AtanSeries q11EdgeS002G030082F04AtanShifted
    q11EdgeS002G030082F04AtanIndex_exact q11EdgeS002G030082F04AtanRatio_exact q11EdgeS002G030082F04AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G030082F04AtanSeries.lo = N3.frac (876044213403120912327767183984511621158959651866495626253817325751124793087587598725975562122776565932454011448206534063659273558301539669743235919) (((5005 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_1b222fe75c869a38
  have hBridge5 : q11EdgeS002G030082F04AtanSeries.hi = N3.frac (876044213431541442165104937117033896250843882144057269760419898854868494998845287891845491514460674831865178726649323529426545208844776783613791409) (((5005 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_dc29b6e6e47b6a4b
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((5005 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt8 : (((5005 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt9 : ((0 : Int) * ((5005 * 2 ^ 481 : Nat) : Int) + (876044213403120912327767183984511621158959651866495626253817325751124793087587598725975562122776565932454011448206534063659273558301539669743235919 : Int) * 1) * (((5005 * 2 ^ 481 : Nat) : Int) : Int) = (876044213403120912327767183984511621158959651866495626253817325751124793087587598725975562122776565932454011448206534063659273558301539669743235919 : Int) * 1 * ((5005 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS002G030082F04AtanSeries.lo) = N3.frac (876044213403120912327767183984511621158959651866495626253817325751124793087587598725975562122776565932454011448206534063659273558301539669743235919) (((5005 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((5005 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt13 : (((5005 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt14 : ((0 : Int) * ((5005 * 2 ^ 481 : Nat) : Int) + (876044213431541442165104937117033896250843882144057269760419898854868494998845287891845491514460674831865178726649323529426545208844776783613791409 : Int) * 1) * (((5005 * 2 ^ 481 : Nat) : Int) : Int) = (876044213431541442165104937117033896250843882144057269760419898854868494998845287891845491514460674831865178726649323529426545208844776783613791409 : Int) * 1 * ((5005 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS002G030082F04AtanSeries.hi) = N3.frac (876044213431541442165104937117033896250843882144057269760419898854868494998845287891845491514460674831865178726649323529426545208844776783613791409) (((5005 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS002G030082F04AtanShifted.lo = N3.frac (876044213403120912327767183984511621158959651866495626253817325751124793087587598725975562122776565932454011448206534063659273558301539669743235919) (((5005 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_44463db9b117ea19
  have hBridge17 : q11EdgeS002G030082F04AtanShifted.hi = N3.frac (876044213431541442165104937117033896250843882144057269760419898854868494998845287891845491514460674831865178726649323529426545208844776783613791409) (((5005 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_de30d5ade6d070ac
  have hInt18 : (((5005 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt19 : (((5005 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt20 : (876044213403120912327767183984511621158959651866495626253817325751124793087587598725975562122776565932454011448206534063659273558301539669743235919 : Int) * ((5005 * 2 ^ 481 : Nat) : Int) = (876044213403120912327767183984511621158959651866495626253817325751124793087587598725975562122776565932454011448206534063659273558301539669743235919 : Int) * ((5005 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS002G030082F04AtanSeries.lo) = q11EdgeS002G030082F04AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((5005 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt23 : (((5005 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt24 : (876044213431541442165104937117033896250843882144057269760419898854868494998845287891845491514460674831865178726649323529426545208844776783613791409 : Int) * ((5005 * 2 ^ 481 : Nat) : Int) = (876044213431541442165104937117033896250843882144057269760419898854868494998845287891845491514460674831865178726649323529426545208844776783613791409 : Int) * ((5005 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS002G030082F04AtanSeries.hi) = q11EdgeS002G030082F04AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS002G030082F04AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_f9cdee9adeac303e : q11EdgeS002G030082F04AtanPositive.lo = N3.frac (919519494214346621459848633268900793509465140247651911414401644592438484527089107324887867740078426182422553645707186900395060421284658680322705964313569846671571) (((95462799072265625 * 2 ^ 481 : Nat) : Int)) := by simp only [q11EdgeS002G030082F04AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_21fcc60df5a5b765 : q11EdgeS002G030082F04AtanPositive.hi = N3.frac (919519494214888700050119272079551384144240934689422648435071961482089315902435453130916611196339362503422318807922811950411780421612143547223869574252160443434797) (((95462799072265625 * 2 ^ 481 : Nat) : Int)) := by simp only [q11EdgeS002G030082F04AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G030082F04AtanPositive_exact : atanP q11EdgeS002G030082F04AtanMagnitude = q11EdgeS002G030082F04AtanPositive := by
  refine q11AtanP082_exact q11EdgeS002G030082F04AtanMagnitude q11EdgeS002G030082F04AtanReduced q11EdgeS002G030082F04AtanShifted q11EdgeS002G030082F04AtanPositive
    q11EdgeS002G030082F04AtanReduced_exact q11EdgeS002G030082F04AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G030082F04AtanMagnitude = N3.frac (2168060855776530389581) (60796600287500000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (60796600287500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 60796600287499999999 rfl
  have hInt7 : (1 : Int) * 60796600287500000000 < (2168060855776530389581 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2107264255489030389580 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS002G030082F04AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS002G030082F04AtanShifted.lo = N3.frac (876044213403120912327767183984511621158959651866495626253817325751124793087587598725975562122776565932454011448206534063659273558301539669743235919) (((5005 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_44463db9b117ea19
  have hBridge24 : q11EdgeS002G030082F04AtanShifted.hi = N3.frac (876044213431541442165104937117033896250843882144057269760419898854868494998845287891845491514460674831865178726649323529426545208844776783613791409) (((5005 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_de30d5ade6d070ac
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((5005 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt32 : (((95462799072265625 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt33 : ((157079632679489661923 : Int) * ((5005 * 2 ^ 481 : Nat) : Int) - (876044213431541442165104937117033896250843882144057269760419898854868494998845287891845491514460674831865178726649323529426545208844776783613791409 : Int) * 100000000000000000000) * (((95462799072265625 * 2 ^ 481 : Nat) : Int) : Int) = (919519494214346621459848633268900793509465140247651911414401644592438484527089107324887867740078426182422553645707186900395060421284658680322705964313569846671571 : Int) * 100000000000000000000 * ((5005 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS002G030082F04AtanShifted.hi) = N3.frac (919519494214346621459848633268900793509465140247651911414401644592438484527089107324887867740078426182422553645707186900395060421284658680322705964313569846671571) (((95462799072265625 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((5005 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt42 : (((95462799072265625 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt43 : ((314159265358979323847 : Int) * ((5005 * 2 ^ 481 : Nat) : Int) - (876044213403120912327767183984511621158959651866495626253817325751124793087587598725975562122776565932454011448206534063659273558301539669743235919 : Int) * 200000000000000000000) * (((95462799072265625 * 2 ^ 481 : Nat) : Int) : Int) = (919519494214888700050119272079551384144240934689422648435071961482089315902435453130916611196339362503422318807922811950411780421612143547223869574252160443434797 : Int) * 200000000000000000000 * ((5005 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS002G030082F04AtanShifted.lo) = N3.frac (919519494214888700050119272079551384144240934689422648435071961482089315902435453130916611196339362503422318807922811950411780421612143547223869574252160443434797) (((95462799072265625 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS002G030082F04AtanPositive.lo = N3.frac (919519494214346621459848633268900793509465140247651911414401644592438484527089107324887867740078426182422553645707186900395060421284658680322705964313569846671571) (((95462799072265625 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_f9cdee9adeac303e
  have hBridge46 : q11EdgeS002G030082F04AtanPositive.hi = N3.frac (919519494214888700050119272079551384144240934689422648435071961482089315902435453130916611196339362503422318807922811950411780421612143547223869574252160443434797) (((95462799072265625 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_21fcc60df5a5b765
  have hInt47 : (((95462799072265625 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt48 : (((95462799072265625 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt49 : (919519494214346621459848633268900793509465140247651911414401644592438484527089107324887867740078426182422553645707186900395060421284658680322705964313569846671571 : Int) * ((95462799072265625 * 2 ^ 481 : Nat) : Int) = (919519494214346621459848633268900793509465140247651911414401644592438484527089107324887867740078426182422553645707186900395060421284658680322705964313569846671571 : Int) * ((95462799072265625 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS002G030082F04AtanShifted.hi) = q11EdgeS002G030082F04AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((95462799072265625 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt52 : (((95462799072265625 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt53 : (919519494214888700050119272079551384144240934689422648435071961482089315902435453130916611196339362503422318807922811950411780421612143547223869574252160443434797 : Int) * ((95462799072265625 * 2 ^ 481 : Nat) : Int) = (919519494214888700050119272079551384144240934689422648435071961482089315902435453130916611196339362503422318807922811950411780421612143547223869574252160443434797 : Int) * ((95462799072265625 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS002G030082F04AtanShifted.lo) = q11EdgeS002G030082F04AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS002G030082F04AtanValue_exact : atanI q11EdgeS002G030082F04AtanArgument = q11EdgeS002G030082F04AtanValue := by
  refine q11AtanI082_exact q11EdgeS002G030082F04AtanArgument q11EdgeS002G030082F04AtanMagnitude q11EdgeS002G030082F04AtanPositive q11EdgeS002G030082F04AtanValue
    q11EdgeS002G030082F04AtanMagnitude_exact q11EdgeS002G030082F04AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G030082F04AtanArgument = N3.frac (2168060855776530389581) (60796600287500000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (60796600287500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 60796600287499999999 rfl
  have hInt7 : (0 : Int) * 60796600287500000000 ≤ (2168060855776530389581 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2168060855776530389581 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS002G030082F04AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS002G030082F04AtanPositive.lo = N3.frac (919519494214346621459848633268900793509465140247651911414401644592438484527089107324887867740078426182422553645707186900395060421284658680322705964313569846671571) (((95462799072265625 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_f9cdee9adeac303e
  have hBridge10 : q11EdgeS002G030082F04AtanPositive.hi = N3.frac (919519494214888700050119272079551384144240934689422648435071961482089315902435453130916611196339362503422318807922811950411780421612143547223869574252160443434797) (((95462799072265625 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_21fcc60df5a5b765
  have hInt11 : 0 < ((95462799072265625 * 2 ^ 481) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 95462799072265625 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt12 : (1696284481262 : Int) * ((95462799072265625 * 2 ^ 481 : Nat) : Int) ≤ (919519494214346621459848633268900793509465140247651911414401644592438484527089107324887867740078426182422553645707186900395060421284658680322705964313569846671571 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 227088233722502822881107934131660246353951151492556636914117580101560915057444875466130411192443843943636054096330056593688766467844149698694548599329765873156096 rfl
  have hInt13 : (919519494214346621459848633268900793509465140247651911414401644592438484527089107324887867740078426182422553645707186900395060421284658680322705964313569846671571 : Int) * 1099511627776 < ((1696284481262 : Int)+1) * ((95462799072265625 * 2 ^ 481 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 368933475503401303021636135353614921503094354185169369023461787838387569469873198901474113261015984076647980261223049622425930731971137622700651400670234126843903 rfl
  have hBridge14 : (rdn q11EdgeS002G030082F04AtanPositive.lo) = N3.frac (1696284481262) 1099511627776 := root129_rdn_cert (1696284481262 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((95462799072265625 * 2 ^ 481) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 95462799072265625 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt16 : ((1696284481264 : Int)-1) * ((95462799072265625 * 2 ^ 481 : Nat) : Int) < (919519494214888700050119272079551384144240934689422648435071961482089315902435453130916611196339362503422318807922811950411780421612143547223869574252160443434797 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 227088237667588132056155419064539937971821955215275312962269185940365943490181272935896239643316661144790609183942173954062208346533968049375427045711621990121471 rfl
  have hInt17 : (919519494214888700050119272079551384144240934689422648435071961482089315902435453130916611196339362503422318807922811950411780421612143547223869574252160443434797 : Int) * 1099511627776 ≤ (1696284481264 : Int) * ((95462799072265625 * 2 ^ 481 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 368933471558315993846588650420735229885223550462450692975310181999582541037136801431708284810143166875493425173610932262052488853281319272019772954288378009878528 rfl
  have hBridge18 : (rup q11EdgeS002G030082F04AtanPositive.hi) = N3.frac (1696284481264) 1099511627776 := root129_rup_cert (1696284481264 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS002G030082F04AtanValue.lo = N3.frac (848142240631) (549755813888) := rfl
  have hBridge20 : q11EdgeS002G030082F04AtanValue.hi = N3.frac (106017780079) (68719476736) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1696284481262 : Int) * 549755813888 = (848142240631 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS002G030082F04AtanPositive.lo) = q11EdgeS002G030082F04AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1696284481264 : Int) * 68719476736 = (106017780079 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS002G030082F04AtanPositive.hi) = q11EdgeS002G030082F04AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS002G030082F04 : EV := ⟨⟨((7372427234357 : Rat) / 1099511627776), ((115194175541 : Rat) / 17179869184)⟩, ⟨((4244522563995 : Rat) / 2199023255552), ((530565320509 : Rat) / 274877906944)⟩, ⟨((848142240631 : Rat) / 549755813888), ((106017780079 : Rat) / 68719476736)⟩⟩
theorem q11EdgeS002G030082F04AtU_exact : edge q11EdgeS002G030082F04U q11EdgeS002G030082Y = q11EdgeS002G030082F04 := by
  refine q11Edge082_exact q11EdgeS002G030082F04U q11EdgeS002G030082Y q11EdgeS002G030082F04LogArgument q11EdgeS002G030082F04AtanArgument q11EdgeS002G030082F04LogValue q11EdgeS002G030082F04AtanValue q11EdgeS002G030082F04
    q11EdgeS002G030082F04LogArgument_exact q11EdgeS002G030082F04AtanArgument_exact q11EdgeS002G030082F04LogValue_exact q11EdgeS002G030082F04AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G030082F04U = N3.frac (2168060855776530389581) (314755472843930845000) := rfl
  have hBridge5 : q11EdgeS002G030082Y = N3.frac (12159320057500000) (62951094568786169) := rfl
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
  have hInt17 : 0 < (314755472843930845000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 314755472843930844999 rfl
  have hInt18 : (0 : Int) * 314755472843930845000 ≤ (2168060855776530389581 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2168060855776530389581 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS002G030082F04U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (62951094568786169 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 62951094568786168 rfl
  have hInt22 : (0 : Int) * 62951094568786169 ≤ (12159320057500000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 12159320057500000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS002G030082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS002G030082F04LogValue.lo = N3.frac (4244522563995) (1099511627776) := rfl
  have hBridge25 : q11EdgeS002G030082F04LogValue.hi = N3.frac (530565320509) (137438953472) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (4244522563995 : Int) * (2199023255552 : Int) = (4244522563995 : Int) * 2 * 1099511627776 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G030082F04LogValue.lo) = N3.frac (4244522563995) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (530565320509 : Int) * (274877906944 : Int) = (530565320509 : Int) * 2 * 137438953472 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G030082F04LogValue.hi) = N3.frac (530565320509) (274877906944) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS002G030082F04AtanValue.lo = N3.frac (848142240631) (549755813888) := rfl
  have hBridge37 : q11EdgeS002G030082F04AtanValue.hi = N3.frac (106017780079) (68719476736) := rfl
  have hInt38 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((4244522563995 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (2045499308443 : Int) * 2199023255552 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G030082F04LogValue.lo) - (1 : Rat)) = N3.frac (2045499308443) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (314755472843930845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (692154604596069934776650301440000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (2168060855776530389581 : Int) * (2045499308443 : Int) * (692154604596069934776650301440000 : Int) = (4434766981153231673637908872532383 : Int) * 314755472843930845000 * 2199023255552 := rfl
  have hBridge47 : (q11EdgeS002G030082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G030082F04LogValue.lo) - (1 : Rat))) = N3.frac (4434766981153231673637908872532383) (692154604596069934776650301440000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (62951094568786169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (1081491569681359273088516096 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (12159320057500000 : Int) * (848142240631 : Int) * (1081491569681359273088516096 : Int) = (322276029941172179883828125 : Int) * 62951094568786169 * 549755813888 := rfl
  have hBridge52 : (q11EdgeS002G030082Y * q11EdgeS002G030082F04AtanValue.lo) = N3.frac (322276029941172179883828125) (1081491569681359273088516096) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (692154604596069934776650301440000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (1081491569681359273088516096 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (692154604596069934776650301440000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((4434766981153231673637908872532383 : Int) * 1081491569681359273088516096 + (322276029941172179883828125 : Int) * 692154604596069934776650301440000) * (692154604596069934776650301440000 : Int) = (4641023640315581868763558872532383 : Int) * 692154604596069934776650301440000 * 1081491569681359273088516096 := rfl
  have hBridge57 : ((q11EdgeS002G030082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G030082F04LogValue.lo) - (1 : Rat))) + (q11EdgeS002G030082Y * q11EdgeS002G030082F04AtanValue.lo)) = N3.frac (4641023640315581868763558872532383) (692154604596069934776650301440000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((530565320509 : Int) * 1 - (1 : Int) * 274877906944) * (274877906944 : Int) = (255687413565 : Int) * 274877906944 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G030082F04LogValue.hi) - (1 : Rat)) = N3.frac (255687413565) (274877906944) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (314755472843930845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (17303865114901748369416257536000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (2168060855776530389581 : Int) * (255687413565 : Int) * (17303865114901748369416257536000 : Int) = (110869174533004308988317542813253 : Int) * 314755472843930845000 * 274877906944 := rfl
  have hBridge67 : (q11EdgeS002G030082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G030082F04LogValue.hi) - (1 : Rat))) = N3.frac (110869174533004308988317542813253) (17303865114901748369416257536000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (62951094568786169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (135186446210169909136064512 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (12159320057500000 : Int) * (106017780079 : Int) * (135186446210169909136064512 : Int) = (40284503742694019829453125 : Int) * 62951094568786169 * 68719476736 := rfl
  have hBridge72 : (q11EdgeS002G030082Y * q11EdgeS002G030082F04AtanValue.hi) = N3.frac (40284503742694019829453125) (135186446210169909136064512) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (17303865114901748369416257536000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (135186446210169909136064512 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (17303865114901748369416257536000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((110869174533004308988317542813253 : Int) * 135186446210169909136064512 + (40284503742694019829453125 : Int) * 17303865114901748369416257536000) * (17303865114901748369416257536000 : Int) = (116025591012069143526487542813253 : Int) * 17303865114901748369416257536000 * 135186446210169909136064512 := rfl
  have hBridge77 : ((q11EdgeS002G030082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G030082F04LogValue.hi) - (1 : Rat))) + (q11EdgeS002G030082Y * q11EdgeS002G030082F04AtanValue.hi)) = N3.frac (116025591012069143526487542813253) (17303865114901748369416257536000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (692154604596069934776650301440000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (7372427234357 : Int) * 692154604596069934776650301440000 ≤ (4641023640315581868763558872532383 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 615808504035268063058153028190208 rfl
  have hInt80 : (4641023640315581868763558872532383 : Int) * 1099511627776 < ((7372427234357 : Int)+1) * 692154604596069934776650301440000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 76346100560801871718497273249791 rfl
  have hBridge81 : (rdn ((q11EdgeS002G030082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G030082F04LogValue.lo) - (1 : Rat))) + (q11EdgeS002G030082Y * q11EdgeS002G030082F04AtanValue.lo))) = N3.frac (7372427234357) 1099511627776 := root129_rdn_cert (7372427234357 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (17303865114901748369416257536000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((7372427234624 : Int)-1) * 17303865114901748369416257536000 < (116025591012069143526487542813253 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 8082381187192195475832546787327 rfl
  have hInt84 : (116025591012069143526487542813253 : Int) * 1099511627776 ≤ (7372427234624 : Int) * 17303865114901748369416257536000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 9221483927709552893583710748672 rfl
  have hBridge85 : (rup ((q11EdgeS002G030082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G030082F04LogValue.hi) - (1 : Rat))) + (q11EdgeS002G030082Y * q11EdgeS002G030082F04AtanValue.hi))) = N3.frac (7372427234624) 1099511627776 := root129_rup_cert (7372427234624 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS002G030082F04.g.lo = N3.frac (7372427234357) (1099511627776) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (7372427234357 : Int) * 1099511627776 = (7372427234357 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS002G030082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G030082F04LogValue.lo) - (1 : Rat))) + (q11EdgeS002G030082Y * q11EdgeS002G030082F04AtanValue.lo))) = q11EdgeS002G030082F04.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS002G030082F04.g.hi = N3.frac (115194175541) (17179869184) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (17179869184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (7372427234624 : Int) * 17179869184 = (115194175541 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS002G030082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G030082F04LogValue.hi) - (1 : Rat))) + (q11EdgeS002G030082Y * q11EdgeS002G030082F04AtanValue.hi))) = q11EdgeS002G030082F04.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS002G030082F04.l.lo = N3.frac (4244522563995) (2199023255552) := rfl
  have hInt97 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (4244522563995 : Int) * 2199023255552 = (4244522563995 : Int) * 2199023255552 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G030082F04LogValue.lo) = q11EdgeS002G030082F04.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS002G030082F04.l.hi = N3.frac (530565320509) (274877906944) := rfl
  have hInt102 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (530565320509 : Int) * 274877906944 = (530565320509 : Int) * 274877906944 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G030082F04LogValue.hi) = q11EdgeS002G030082F04.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS002G030082F04.a.lo = N3.frac (848142240631) (549755813888) := rfl
  have hInt107 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (848142240631 : Int) * 549755813888 = (848142240631 : Int) * 549755813888 := rfl
  have hBridge110 : q11EdgeS002G030082F04AtanValue.lo = q11EdgeS002G030082F04.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS002G030082F04.a.hi = N3.frac (106017780079) (68719476736) := rfl
  have hInt112 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (106017780079 : Int) * 68719476736 = (106017780079 : Int) * 68719476736 := rfl
  have hBridge115 : q11EdgeS002G030082F04AtanValue.hi = q11EdgeS002G030082F04.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS002G030082F04_exact : edge (q11EdgeS002G030082X + frequencyEdge 4) q11EdgeS002G030082Y = q11EdgeS002G030082F04 := by
  rw [q11EdgeS002G030082F04U_exact]
  exact q11EdgeS002G030082F04AtU_exact

end Li2Lean.P0.Q11Data
end
