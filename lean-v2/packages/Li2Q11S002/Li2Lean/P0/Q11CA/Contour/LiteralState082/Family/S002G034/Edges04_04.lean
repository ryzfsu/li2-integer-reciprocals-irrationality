/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S002G034.Coordinates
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
def q11EdgeS002G034082P04U : Rat := ((515444194900518311411 : Rat) / 314922578426440445000)
def q11EdgeS002G034082P04LogArgument : Rat := ((269652794158548612733557274654518772810921 : Rat) / 99176230402757532787585873131798025000000)
def q11EdgeS002G034082P04AtanArgument : Rat := ((515444194900518311411 : Rat) / 63008539912500000000)
theorem q11EdgeS002G034082P04U_exact : q11EdgeS002G034082X - pinnedEdge 4 = q11EdgeS002G034082P04U := by
  have hBridge1 : q11EdgeS002G034082X = N3.frac (751636128720348645161) (314922578426440445000) := rfl
  have hBridge2 : pinnedEdge 4 = N3.frac (24) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (314922578426440445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (314922578426440445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((751636128720348645161 : Int) * 32 - (24 : Int) * 314922578426440445000) * (314922578426440445000 : Int) = (515444194900518311411 : Int) * 314922578426440445000 * 32 := rfl
  have hBridge7 : (q11EdgeS002G034082X - pinnedEdge 4) = N3.frac (515444194900518311411) (314922578426440445000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS002G034082P04U = N3.frac (515444194900518311411) (314922578426440445000) := rfl
  have hInt9 : (314922578426440445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (314922578426440445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (515444194900518311411 : Int) * 314922578426440445000 = (515444194900518311411 : Int) * 314922578426440445000 := rfl
  have hBridge12 : (q11EdgeS002G034082X - pinnedEdge 4) = q11EdgeS002G034082P04U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS002G034082P04LogArgument_exact : q11EdgeS002G034082P04U ^ 2 + q11EdgeS002G034082Y ^ 2 = q11EdgeS002G034082P04LogArgument := by
  have hBridge1 : q11EdgeS002G034082P04U = N3.frac (515444194900518311411) (314922578426440445000) := rfl
  have hInt2 : (314922578426440445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (314922578426440445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (99176230402757532787585873131798025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (515444194900518311411 : Int) * (515444194900518311411 : Int) * (99176230402757532787585873131798025000000 : Int) = (265682718056643507225901024654518772810921 : Int) * 314922578426440445000 * 314922578426440445000 := rfl
  have hBridge6 : (q11EdgeS002G034082P04U * q11EdgeS002G034082P04U) = N3.frac (265682718056643507225901024654518772810921) (99176230402757532787585873131798025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G034082P04U ^ 2) = (q11EdgeS002G034082P04U * q11EdgeS002G034082P04U) := pow_two q11EdgeS002G034082P04U
  have hBridge8 : (q11EdgeS002G034082P04U ^ 2) = N3.frac (265682718056643507225901024654518772810921) (99176230402757532787585873131798025000000) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G034082Y = N3.frac (12601707982500000) (62984515685288089) := rfl
  have hInt10 : (62984515685288089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (62984515685288089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3967049216110301311503434925271921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (12601707982500000 : Int) * (12601707982500000 : Int) * (3967049216110301311503434925271921 : Int) = (158803044076204220306250000000000 : Int) * 62984515685288089 * 62984515685288089 := rfl
  have hBridge14 : (q11EdgeS002G034082Y * q11EdgeS002G034082Y) = N3.frac (158803044076204220306250000000000) (3967049216110301311503434925271921) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS002G034082Y ^ 2) = (q11EdgeS002G034082Y * q11EdgeS002G034082Y) := pow_two q11EdgeS002G034082Y
  have hBridge16 : (q11EdgeS002G034082Y ^ 2) = N3.frac (158803044076204220306250000000000) (3967049216110301311503434925271921) := hBridge15.trans hBridge14
  have hInt17 : (99176230402757532787585873131798025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (3967049216110301311503434925271921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (99176230402757532787585873131798025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((265682718056643507225901024654518772810921 : Int) * 3967049216110301311503434925271921 + (158803044076204220306250000000000 : Int) * 99176230402757532787585873131798025000000) * (99176230402757532787585873131798025000000 : Int) = (269652794158548612733557274654518772810921 : Int) * 99176230402757532787585873131798025000000 * 3967049216110301311503434925271921 := rfl
  have hBridge21 : ((q11EdgeS002G034082P04U ^ 2) + (q11EdgeS002G034082Y ^ 2)) = N3.frac (269652794158548612733557274654518772810921) (99176230402757532787585873131798025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS002G034082P04LogArgument = N3.frac (269652794158548612733557274654518772810921) (99176230402757532787585873131798025000000) := rfl
  have hInt23 : (99176230402757532787585873131798025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (99176230402757532787585873131798025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (269652794158548612733557274654518772810921 : Int) * 99176230402757532787585873131798025000000 = (269652794158548612733557274654518772810921 : Int) * 99176230402757532787585873131798025000000 := rfl
  have hBridge26 : ((q11EdgeS002G034082P04U ^ 2) + (q11EdgeS002G034082Y ^ 2)) = q11EdgeS002G034082P04LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS002G034082P04AtanArgument_exact : q11EdgeS002G034082P04U / q11EdgeS002G034082Y = q11EdgeS002G034082P04AtanArgument := by
  have hBridge1 : q11EdgeS002G034082P04U = N3.frac (515444194900518311411) (314922578426440445000) := rfl
  have hBridge2 : q11EdgeS002G034082Y = N3.frac (12601707982500000) (62984515685288089) := rfl
  have hInt3 : (314922578426440445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (62984515685288089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (63008539912500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (12601707982500000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (515444194900518311411 : Int) * 62984515685288089 * (63008539912500000000 : Int) = (515444194900518311411 : Int) * 314922578426440445000 * (12601707982500000 : Int) := rfl
  have hBridge8 : (q11EdgeS002G034082P04U / q11EdgeS002G034082Y) = N3.frac (515444194900518311411) (63008539912500000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS002G034082P04AtanArgument = N3.frac (515444194900518311411) (63008539912500000000) := rfl
  have hInt10 : (63008539912500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (63008539912500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (515444194900518311411 : Int) * 63008539912500000000 = (515444194900518311411 : Int) * 63008539912500000000 := rfl
  have hBridge13 : (q11EdgeS002G034082P04U / q11EdgeS002G034082Y) = q11EdgeS002G034082P04AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS002G034082P04LogK : Int := 2
def q11EdgeS002G034082P04LogDown : Rat := ((373686292365 : Rat) / 549755813888)
def q11EdgeS002G034082P04LogUp : Rat := ((747372584731 : Rat) / 1099511627776)
def q11EdgeS002G034082P04LogY : Rat := ((-176069521523 : Rat) / 923442106253)
theorem q11EdgeS002G034082P04LogK_exact : logRed q11EdgeS002G034082P04LogArgument = q11EdgeS002G034082P04LogK := by
  have hBridge1 : q11EdgeS002G034082P04LogArgument = N3.frac (269652794158548612733557274654518772810921) (99176230402757532787585873131798025000000) := rfl
  have hInt2 : (99176230402757532787585873131798025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (28561261649915070822050062394976196507481 : Int) * 269652794158548612733557274654518772810921 + (-77655946160854065942581977695986262219655 : Int) * 99176230402757532787585873131798025000000 = 1 := rfl
  have hBridge4 : q11EdgeS002G034082P04LogArgument.num = (269652794158548612733557274654518772810921 : Int) ∧ q11EdgeS002G034082P04LogArgument.den = (99176230402757532787585873131798025000000 : Nat) := N3.canonical hInt2 (28561261649915070822050062394976196507481) (-77655946160854065942581977695986262219655) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 137 ≤ 269652794158548612733557274654518772810921 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (269652794158548612733557274654518772810921 : Nat) < 2 ^ (137 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 269652794158548612733557274654518772810921 = 137 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 136 ≤ 99176230402757532787585873131798025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (99176230402757532787585873131798025000000 : Nat) < 2 ^ (136 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 99176230402757532787585873131798025000000 = 136 := N3.log2 hInt8 hInt9
  have hBridge11 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt12 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt13 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge14 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (1 : Int) = (2 : Rat) := hBridge14
  have hBridge16 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge15.trans hBridge11
  have hInt17 : (99176230402757532787585873131798025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (198352460805515065575171746263596050000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (269652794158548612733557274654518772810921 : Int) * 1 * (198352460805515065575171746263596050000000 : Int) = (269652794158548612733557274654518772810921 : Int) * 99176230402757532787585873131798025000000 * (2 : Int) := rfl
  have hBridge22 : (q11EdgeS002G034082P04LogArgument / pow2z (1 : Int)) = N3.frac (269652794158548612733557274654518772810921) (198352460805515065575171746263596050000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt40 : 0 < (198352460805515065575171746263596050000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 198352460805515065575171746263596049999999 rfl
  have hInt41 : (4 : Int) * 198352460805515065575171746263596050000000 < (269652794158548612733557274654518772810921 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 15548539253585575899984838909172118432762 rfl
  have hBridge42 : ((4 : Rat) / (3 : Rat)) < (q11EdgeS002G034082P04LogArgument / pow2z (1 : Int)) := by simpa only [hBridge30, hBridge22] using N3.lt hInt39 hInt40 hInt41
  have hInt43 : (137 : Int) - 136 = 1 := rfl
  have he : (Nat.log2 q11EdgeS002G034082P04LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS002G034082P04LogArgument.den : Int) = 1 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 269652794158548612733557274654518772810921 : Int) - (Nat.log2 99176230402757532787585873131798025000000 : Int)) = 1
    rw [hBridge7, hBridge10]
    exact hInt43
  exact root129_logRed_upper q11EdgeS002G034082P04LogArgument (1) he hBridge42
theorem q11EdgeS002G034082P04LogDown_exact : rdn (q11EdgeS002G034082P04LogArgument / pow2z q11EdgeS002G034082P04LogK) = q11EdgeS002G034082P04LogDown := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS002G034082P04LogK = pow2z (2 : Int) := by simp only [q11EdgeS002G034082P04LogK]
  have hBridge8 : pow2z q11EdgeS002G034082P04LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G034082P04LogArgument = N3.frac (269652794158548612733557274654518772810921) (99176230402757532787585873131798025000000) := rfl
  have hInt10 : (99176230402757532787585873131798025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (396704921611030131150343492527192100000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (269652794158548612733557274654518772810921 : Int) * 1 * (396704921611030131150343492527192100000000 : Int) = (269652794158548612733557274654518772810921 : Int) * 99176230402757532787585873131798025000000 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS002G034082P04LogArgument / pow2z q11EdgeS002G034082P04LogK) = N3.frac (269652794158548612733557274654518772810921) (396704921611030131150343492527192100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (396704921611030131150343492527192100000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (747372584730 : Int) * 396704921611030131150343492527192100000000 ≤ (269652794158548612733557274654518772810921 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 64824616557095796933244341049046779741696 rfl
  have hInt18 : (269652794158548612733557274654518772810921 : Int) * 1099511627776 < ((747372584730 : Int)+1) * 396704921611030131150343492527192100000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 331880305053934334217099151478145320258303 rfl
  have hBridge19 : (rdn (q11EdgeS002G034082P04LogArgument / pow2z q11EdgeS002G034082P04LogK)) = N3.frac (747372584730) 1099511627776 := root129_rdn_cert (747372584730 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS002G034082P04LogDown = N3.frac (373686292365) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (747372584730 : Int) * 549755813888 = (373686292365 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS002G034082P04LogArgument / pow2z q11EdgeS002G034082P04LogK)) = q11EdgeS002G034082P04LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS002G034082P04LogUp_exact : rup (q11EdgeS002G034082P04LogArgument / pow2z q11EdgeS002G034082P04LogK) = q11EdgeS002G034082P04LogUp := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS002G034082P04LogK = pow2z (2 : Int) := by simp only [q11EdgeS002G034082P04LogK]
  have hBridge8 : pow2z q11EdgeS002G034082P04LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G034082P04LogArgument = N3.frac (269652794158548612733557274654518772810921) (99176230402757532787585873131798025000000) := rfl
  have hInt10 : (99176230402757532787585873131798025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (396704921611030131150343492527192100000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (269652794158548612733557274654518772810921 : Int) * 1 * (396704921611030131150343492527192100000000 : Int) = (269652794158548612733557274654518772810921 : Int) * 99176230402757532787585873131798025000000 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS002G034082P04LogArgument / pow2z q11EdgeS002G034082P04LogK) = N3.frac (269652794158548612733557274654518772810921) (396704921611030131150343492527192100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (396704921611030131150343492527192100000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((747372584731 : Int)-1) * 396704921611030131150343492527192100000000 < (269652794158548612733557274654518772810921 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 64824616557095796933244341049046779741695 rfl
  have hInt18 : (269652794158548612733557274654518772810921 : Int) * 1099511627776 ≤ (747372584731 : Int) * 396704921611030131150343492527192100000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 331880305053934334217099151478145320258304 rfl
  have hBridge19 : (rup (q11EdgeS002G034082P04LogArgument / pow2z q11EdgeS002G034082P04LogK)) = N3.frac (747372584731) 1099511627776 := root129_rup_cert (747372584731 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS002G034082P04LogUp = N3.frac (747372584731) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (747372584731 : Int) * 1099511627776 = (747372584731 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS002G034082P04LogArgument / pow2z q11EdgeS002G034082P04LogK)) = q11EdgeS002G034082P04LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS002G034082P04LogY_exact : logCoordinate q11EdgeS002G034082P04LogDown = q11EdgeS002G034082P04LogY := by
  have hBridge1 : q11EdgeS002G034082P04LogDown = N3.frac (373686292365) (549755813888) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((373686292365 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (-176069521523 : Int) * 549755813888 * 1 := rfl
  have hBridge7 : (q11EdgeS002G034082P04LogDown - (1 : Rat)) = N3.frac (-176069521523) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((373686292365 : Int) * 1 + (1 : Int) * 549755813888) * (549755813888 : Int) = (923442106253 : Int) * 549755813888 * 1 := rfl
  have hBridge13 : (q11EdgeS002G034082P04LogDown + (1 : Rat)) = N3.frac (923442106253) (549755813888) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (923442106253 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (923442106253 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-176069521523 : Int) * 549755813888 * (923442106253 : Int) = (-176069521523 : Int) * 549755813888 * (923442106253 : Int) := rfl
  have hBridge19 : ((q11EdgeS002G034082P04LogDown - (1 : Rat)) / (q11EdgeS002G034082P04LogDown + (1 : Rat))) = N3.frac (-176069521523) (923442106253) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS002G034082P04LogDown = ((q11EdgeS002G034082P04LogDown - (1 : Rat)) / (q11EdgeS002G034082P04LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS002G034082P04LogDown = N3.frac (-176069521523) (923442106253) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS002G034082P04LogY = N3.frac (-176069521523) (923442106253) := rfl
  have hInt23 : (923442106253 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (923442106253 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-176069521523 : Int) * 923442106253 = (-176069521523 : Int) * 923442106253 := rfl
  have hBridge26 : logCoordinate q11EdgeS002G034082P04LogDown = q11EdgeS002G034082P04LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS002G034082P04LogH0 : Rat := ((225969317943522237109432422714991228459608156967887282509444427647619039703750392391714428081173167813252942285137316143316 : Rat) / 223203978363438308137986158568351033624510400566336004274173571933306760699667673590744286107355290552033178552871936729255)
def q11EdgeS002G034082P04LogH1 : Rat := ((89203131705773909774816799879406780751401030711107020268994546700463333197496453468157887871572709 : Rat) / 261747525534225745316555850219391226553475378244630449212590836854607462630784924079104488617247695)
def q11EdgeS002G034082P04LogH2 : Rat := ((63029887086189364189080459076835867775998835520594257911964976557109579936 : Rat) / 306946890577971240016615589789208061685558162982209231645961676282384860855)
def q11EdgeS002G034082P04LogH3 : Rat := ((74086363335414172140600195341097056677807732437599 : Rat) / 503931988737871073151312598645140641417140765856133)
def q11EdgeS002G034082P04LogH4 : Rat := ((9659202847294789800855860 : Rat) / 84421787036496717228300891)
def q11EdgeS002G034082P04LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS002G034082P04LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS002G034082P04LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS002G034082P04LogP1 : Rat := ((31000476409338160239529 : Rat) / 852745323600976941700009)
def q11EdgeS002G034082P04LogP2 : Rat := ((961029537605931792337075459890320310654141841 : Rat) / 727174586923334881892225972070910016474950600081)
def q11EdgeS002G034082P04LogP3 : Rat := ((29792373509229848845439860778490642242111134048379667264628501032889 : Rat) / 620094728440345939427506241998400124617289218145877235648407426833100729)
def q11EdgeS002G034082P04LogP4 : Rat := ((923577772151071069053712891269733936874043885414707886412823302175647671754082968146869281 : Rat) / 528782879867122717811223939837153993037323996453798887298163306776984772991484695109301997206561)
def q11EdgeS002G034082P04LogP5 : Rat := ((28631350937758373140936302817951674616449061035270777860161675862550569674949094466976791456939576522314412008649 : Rat) / 450917128006946077046436683976466734594970506194618190452875902895569213534682168870190476984556142529359956672468559049)
def q11EdgeS002G034082P04LogP6 : Rat := ((887585519313460458388966317911255490885523455943557949664135840461470084154116359621582642567202601698020759640895294839734539859686321 : Rat) / 384517472239506375264312464070893199724503189339229940894567077925712053920007954109424720219771223066995713619467116818331505273283932660331441)
theorem q11EdgeS002G034082P04LogH6_exact : hsum (q11EdgeS002G034082P04LogY ^ 2) 6 0 = q11EdgeS002G034082P04LogH6 := by
  have hBridge1 : q11EdgeS002G034082P04LogY = N3.frac (-176069521523) (923442106253) := rfl
  have hInt2 : (923442106253 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (923442106253 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (852745323600976941700009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-176069521523 : Int) * (-176069521523 : Int) * (852745323600976941700009 : Int) = (31000476409338160239529 : Int) * 923442106253 * 923442106253 := rfl
  have hBridge6 : (q11EdgeS002G034082P04LogY * q11EdgeS002G034082P04LogY) = N3.frac (31000476409338160239529) (852745323600976941700009) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G034082P04LogY ^ 2) = (q11EdgeS002G034082P04LogY * q11EdgeS002G034082P04LogY) := pow_two q11EdgeS002G034082P04LogY
  have hBridge8 : (q11EdgeS002G034082P04LogY ^ 2) = N3.frac (31000476409338160239529) (852745323600976941700009) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G034082P04LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS002G034082P04LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS002G034082P04LogH5_exact : hsum (q11EdgeS002G034082P04LogY ^ 2) 5 1 = q11EdgeS002G034082P04LogH5 := by
  have hBridge1 : q11EdgeS002G034082P04LogY = N3.frac (-176069521523) (923442106253) := rfl
  have hInt2 : (923442106253 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (923442106253 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (852745323600976941700009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-176069521523 : Int) * (-176069521523 : Int) * (852745323600976941700009 : Int) = (31000476409338160239529 : Int) * 923442106253 * 923442106253 := rfl
  have hBridge6 : (q11EdgeS002G034082P04LogY * q11EdgeS002G034082P04LogY) = N3.frac (31000476409338160239529) (852745323600976941700009) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G034082P04LogY ^ 2) = (q11EdgeS002G034082P04LogY * q11EdgeS002G034082P04LogY) := pow_two q11EdgeS002G034082P04LogY
  have hBridge8 : (q11EdgeS002G034082P04LogY ^ 2) = N3.frac (31000476409338160239529) (852745323600976941700009) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G034082P04LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G034082P04LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (852745323600976941700009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (31000476409338160239529 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 852745323600976941700009 * 1 := rfl
  have hBridge23 : ((q11EdgeS002G034082P04LogY ^ 2) * q11EdgeS002G034082P04LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS002G034082P04LogY ^ 2) * q11EdgeS002G034082P04LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS002G034082P04LogY ^ 2) * q11EdgeS002G034082P04LogH6)) = q11EdgeS002G034082P04LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G034082P04LogY ^ 2) 5 0 q11EdgeS002G034082P04LogH6 q11EdgeS002G034082P04LogH5 q11EdgeS002G034082P04LogH6_exact hBridge32
theorem q11EdgeS002G034082P04LogH4_exact : hsum (q11EdgeS002G034082P04LogY ^ 2) 4 2 = q11EdgeS002G034082P04LogH4 := by
  have hBridge1 : q11EdgeS002G034082P04LogY = N3.frac (-176069521523) (923442106253) := rfl
  have hInt2 : (923442106253 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (923442106253 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (852745323600976941700009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-176069521523 : Int) * (-176069521523 : Int) * (852745323600976941700009 : Int) = (31000476409338160239529 : Int) * 923442106253 * 923442106253 := rfl
  have hBridge6 : (q11EdgeS002G034082P04LogY * q11EdgeS002G034082P04LogY) = N3.frac (31000476409338160239529) (852745323600976941700009) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G034082P04LogY ^ 2) = (q11EdgeS002G034082P04LogY * q11EdgeS002G034082P04LogY) := pow_two q11EdgeS002G034082P04LogY
  have hBridge8 : (q11EdgeS002G034082P04LogY ^ 2) = N3.frac (31000476409338160239529) (852745323600976941700009) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G034082P04LogH4 = N3.frac (9659202847294789800855860) (84421787036496717228300891) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G034082P04LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (852745323600976941700009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (9380198559610746358700099 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (31000476409338160239529 : Int) * (1 : Int) * (9380198559610746358700099 : Int) = (31000476409338160239529 : Int) * 852745323600976941700009 * 11 := rfl
  have hBridge23 : ((q11EdgeS002G034082P04LogY ^ 2) * q11EdgeS002G034082P04LogH5) = N3.frac (31000476409338160239529) (9380198559610746358700099) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (9380198559610746358700099 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (84421787036496717228300891 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 9380198559610746358700099 + (31000476409338160239529 : Int) * 9) * (84421787036496717228300891 : Int) = (9659202847294789800855860 : Int) * 9 * 9380198559610746358700099 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS002G034082P04LogY ^ 2) * q11EdgeS002G034082P04LogH5)) = N3.frac (9659202847294789800855860) (84421787036496717228300891) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (84421787036496717228300891 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (84421787036496717228300891 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (9659202847294789800855860 : Int) * 84421787036496717228300891 = (9659202847294789800855860 : Int) * 84421787036496717228300891 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS002G034082P04LogY ^ 2) * q11EdgeS002G034082P04LogH5)) = q11EdgeS002G034082P04LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G034082P04LogY ^ 2) 4 1 q11EdgeS002G034082P04LogH5 q11EdgeS002G034082P04LogH4 q11EdgeS002G034082P04LogH5_exact hBridge32
theorem q11EdgeS002G034082P04LogH3_exact : hsum (q11EdgeS002G034082P04LogY ^ 2) 3 3 = q11EdgeS002G034082P04LogH3 := by
  have hBridge1 : q11EdgeS002G034082P04LogY = N3.frac (-176069521523) (923442106253) := rfl
  have hInt2 : (923442106253 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (923442106253 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (852745323600976941700009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-176069521523 : Int) * (-176069521523 : Int) * (852745323600976941700009 : Int) = (31000476409338160239529 : Int) * 923442106253 * 923442106253 := rfl
  have hBridge6 : (q11EdgeS002G034082P04LogY * q11EdgeS002G034082P04LogY) = N3.frac (31000476409338160239529) (852745323600976941700009) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G034082P04LogY ^ 2) = (q11EdgeS002G034082P04LogY * q11EdgeS002G034082P04LogY) := pow_two q11EdgeS002G034082P04LogY
  have hBridge8 : (q11EdgeS002G034082P04LogY ^ 2) = N3.frac (31000476409338160239529) (852745323600976941700009) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G034082P04LogH3 = N3.frac (74086363335414172140600195341097056677807732437599) (503931988737871073151312598645140641417140765856133) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G034082P04LogH4 = N3.frac (9659202847294789800855860) (84421787036496717228300891) := rfl
  have hInt19 : (852745323600976941700009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (84421787036496717228300891 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (71990284105410153307330371235020091631020109408019 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (31000476409338160239529 : Int) * (9659202847294789800855860 : Int) * (71990284105410153307330371235020091631020109408019 : Int) = (299439890000574119038546300868137863826803289940 : Int) * 852745323600976941700009 * 84421787036496717228300891 := rfl
  have hBridge23 : ((q11EdgeS002G034082P04LogY ^ 2) * q11EdgeS002G034082P04LogH4) = N3.frac (299439890000574119038546300868137863826803289940) (71990284105410153307330371235020091631020109408019) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (71990284105410153307330371235020091631020109408019 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (503931988737871073151312598645140641417140765856133 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 71990284105410153307330371235020091631020109408019 + (299439890000574119038546300868137863826803289940 : Int) * 7) * (503931988737871073151312598645140641417140765856133 : Int) = (74086363335414172140600195341097056677807732437599 : Int) * 7 * 71990284105410153307330371235020091631020109408019 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS002G034082P04LogY ^ 2) * q11EdgeS002G034082P04LogH4)) = N3.frac (74086363335414172140600195341097056677807732437599) (503931988737871073151312598645140641417140765856133) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (503931988737871073151312598645140641417140765856133 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (503931988737871073151312598645140641417140765856133 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (74086363335414172140600195341097056677807732437599 : Int) * 503931988737871073151312598645140641417140765856133 = (74086363335414172140600195341097056677807732437599 : Int) * 503931988737871073151312598645140641417140765856133 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS002G034082P04LogY ^ 2) * q11EdgeS002G034082P04LogH4)) = q11EdgeS002G034082P04LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G034082P04LogY ^ 2) 3 2 q11EdgeS002G034082P04LogH4 q11EdgeS002G034082P04LogH3 q11EdgeS002G034082P04LogH4_exact hBridge32
theorem q11EdgeS002G034082P04LogH2_exact : hsum (q11EdgeS002G034082P04LogY ^ 2) 2 4 = q11EdgeS002G034082P04LogH2 := by
  have hBridge1 : q11EdgeS002G034082P04LogY = N3.frac (-176069521523) (923442106253) := rfl
  have hInt2 : (923442106253 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (923442106253 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (852745323600976941700009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-176069521523 : Int) * (-176069521523 : Int) * (852745323600976941700009 : Int) = (31000476409338160239529 : Int) * 923442106253 * 923442106253 := rfl
  have hBridge6 : (q11EdgeS002G034082P04LogY * q11EdgeS002G034082P04LogY) = N3.frac (31000476409338160239529) (852745323600976941700009) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G034082P04LogY ^ 2) = (q11EdgeS002G034082P04LogY * q11EdgeS002G034082P04LogY) := pow_two q11EdgeS002G034082P04LogY
  have hBridge8 : (q11EdgeS002G034082P04LogY ^ 2) = N3.frac (31000476409338160239529) (852745323600976941700009) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G034082P04LogH2 = N3.frac (63029887086189364189080459076835867775998835520594257911964976557109579936) (306946890577971240016615589789208061685558162982209231645961676282384860855) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G034082P04LogH3 = N3.frac (74086363335414172140600195341097056677807732437599) (503931988737871073151312598645140641417140765856133) := rfl
  have hInt19 : (852745323600976941700009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (503931988737871073151312598645140641417140765856133 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (61389378115594248003323117957841612337111632596441846329192335256476972171 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (31000476409338160239529 : Int) * (74086363335414172140600195341097056677807732437599 : Int) * (61389378115594248003323117957841612337111632596441846329192335256476972171 : Int) = (328101794119023237151468223798851087777440584830482316554528260126521553 : Int) * 852745323600976941700009 * 503931988737871073151312598645140641417140765856133 := rfl
  have hBridge23 : ((q11EdgeS002G034082P04LogY ^ 2) * q11EdgeS002G034082P04LogH3) = N3.frac (328101794119023237151468223798851087777440584830482316554528260126521553) (61389378115594248003323117957841612337111632596441846329192335256476972171) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (61389378115594248003323117957841612337111632596441846329192335256476972171 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (306946890577971240016615589789208061685558162982209231645961676282384860855 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 61389378115594248003323117957841612337111632596441846329192335256476972171 + (328101794119023237151468223798851087777440584830482316554528260126521553 : Int) * 5) * (306946890577971240016615589789208061685558162982209231645961676282384860855 : Int) = (63029887086189364189080459076835867775998835520594257911964976557109579936 : Int) * 5 * 61389378115594248003323117957841612337111632596441846329192335256476972171 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS002G034082P04LogY ^ 2) * q11EdgeS002G034082P04LogH3)) = N3.frac (63029887086189364189080459076835867775998835520594257911964976557109579936) (306946890577971240016615589789208061685558162982209231645961676282384860855) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (306946890577971240016615589789208061685558162982209231645961676282384860855 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (306946890577971240016615589789208061685558162982209231645961676282384860855 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (63029887086189364189080459076835867775998835520594257911964976557109579936 : Int) * 306946890577971240016615589789208061685558162982209231645961676282384860855 = (63029887086189364189080459076835867775998835520594257911964976557109579936 : Int) * 306946890577971240016615589789208061685558162982209231645961676282384860855 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS002G034082P04LogY ^ 2) * q11EdgeS002G034082P04LogH3)) = q11EdgeS002G034082P04LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G034082P04LogY ^ 2) 2 3 q11EdgeS002G034082P04LogH3 q11EdgeS002G034082P04LogH2 q11EdgeS002G034082P04LogH3_exact hBridge32
theorem q11EdgeS002G034082P04LogH1_exact : hsum (q11EdgeS002G034082P04LogY ^ 2) 1 5 = q11EdgeS002G034082P04LogH1 := by
  have hBridge1 : q11EdgeS002G034082P04LogY = N3.frac (-176069521523) (923442106253) := rfl
  have hInt2 : (923442106253 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (923442106253 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (852745323600976941700009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-176069521523 : Int) * (-176069521523 : Int) * (852745323600976941700009 : Int) = (31000476409338160239529 : Int) * 923442106253 * 923442106253 := rfl
  have hBridge6 : (q11EdgeS002G034082P04LogY * q11EdgeS002G034082P04LogY) = N3.frac (31000476409338160239529) (852745323600976941700009) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G034082P04LogY ^ 2) = (q11EdgeS002G034082P04LogY * q11EdgeS002G034082P04LogY) := pow_two q11EdgeS002G034082P04LogY
  have hBridge8 : (q11EdgeS002G034082P04LogY ^ 2) = N3.frac (31000476409338160239529) (852745323600976941700009) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G034082P04LogH1 = N3.frac (89203131705773909774816799879406780751401030711107020268994546700463333197496453468157887871572709) (261747525534225745316555850219391226553475378244630449212590836854607462630784924079104488617247695) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G034082P04LogH2 = N3.frac (63029887086189364189080459076835867775998835520594257911964976557109579936) (306946890577971240016615589789208061685558162982209231645961676282384860855) := rfl
  have hInt19 : (852745323600976941700009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (306946890577971240016615589789208061685558162982209231645961676282384860855 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (261747525534225745316555850219391226553475378244630449212590836854607462630784924079104488617247695 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (31000476409338160239529 : Int) * (63029887086189364189080459076835867775998835520594257911964976557109579936 : Int) * (261747525534225745316555850219391226553475378244630449212590836854607462630784924079104488617247695 : Int) = (1953956527698661335964849806276371900242571296230203864797601082260845653901478775123058332490144 : Int) * 852745323600976941700009 * 306946890577971240016615589789208061685558162982209231645961676282384860855 := rfl
  have hBridge23 : ((q11EdgeS002G034082P04LogY ^ 2) * q11EdgeS002G034082P04LogH2) = N3.frac (1953956527698661335964849806276371900242571296230203864797601082260845653901478775123058332490144) (261747525534225745316555850219391226553475378244630449212590836854607462630784924079104488617247695) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (261747525534225745316555850219391226553475378244630449212590836854607462630784924079104488617247695 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (261747525534225745316555850219391226553475378244630449212590836854607462630784924079104488617247695 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 261747525534225745316555850219391226553475378244630449212590836854607462630784924079104488617247695 + (1953956527698661335964849806276371900242571296230203864797601082260845653901478775123058332490144 : Int) * 3) * (261747525534225745316555850219391226553475378244630449212590836854607462630784924079104488617247695 : Int) = (89203131705773909774816799879406780751401030711107020268994546700463333197496453468157887871572709 : Int) * 3 * 261747525534225745316555850219391226553475378244630449212590836854607462630784924079104488617247695 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS002G034082P04LogY ^ 2) * q11EdgeS002G034082P04LogH2)) = N3.frac (89203131705773909774816799879406780751401030711107020268994546700463333197496453468157887871572709) (261747525534225745316555850219391226553475378244630449212590836854607462630784924079104488617247695) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (261747525534225745316555850219391226553475378244630449212590836854607462630784924079104488617247695 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (261747525534225745316555850219391226553475378244630449212590836854607462630784924079104488617247695 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (89203131705773909774816799879406780751401030711107020268994546700463333197496453468157887871572709 : Int) * 261747525534225745316555850219391226553475378244630449212590836854607462630784924079104488617247695 = (89203131705773909774816799879406780751401030711107020268994546700463333197496453468157887871572709 : Int) * 261747525534225745316555850219391226553475378244630449212590836854607462630784924079104488617247695 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS002G034082P04LogY ^ 2) * q11EdgeS002G034082P04LogH2)) = q11EdgeS002G034082P04LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G034082P04LogY ^ 2) 1 4 q11EdgeS002G034082P04LogH2 q11EdgeS002G034082P04LogH1 q11EdgeS002G034082P04LogH2_exact hBridge32
theorem q11EdgeS002G034082P04LogH0_exact : hsum (q11EdgeS002G034082P04LogY ^ 2) 0 6 = q11EdgeS002G034082P04LogH0 := by
  have hBridge1 : q11EdgeS002G034082P04LogY = N3.frac (-176069521523) (923442106253) := rfl
  have hInt2 : (923442106253 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (923442106253 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (852745323600976941700009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-176069521523 : Int) * (-176069521523 : Int) * (852745323600976941700009 : Int) = (31000476409338160239529 : Int) * 923442106253 * 923442106253 := rfl
  have hBridge6 : (q11EdgeS002G034082P04LogY * q11EdgeS002G034082P04LogY) = N3.frac (31000476409338160239529) (852745323600976941700009) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G034082P04LogY ^ 2) = (q11EdgeS002G034082P04LogY * q11EdgeS002G034082P04LogY) := pow_two q11EdgeS002G034082P04LogY
  have hBridge8 : (q11EdgeS002G034082P04LogY ^ 2) = N3.frac (31000476409338160239529) (852745323600976941700009) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G034082P04LogH0 = N3.frac (225969317943522237109432422714991228459608156967887282509444427647619039703750392391714428081173167813252942285137316143316) (223203978363438308137986158568351033624510400566336004274173571933306760699667673590744286107355290552033178552871936729255) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G034082P04LogH1 = N3.frac (89203131705773909774816799879406780751401030711107020268994546700463333197496453468157887871572709) (261747525534225745316555850219391226553475378244630449212590836854607462630784924079104488617247695) := rfl
  have hInt19 : (852745323600976941700009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (261747525534225745316555850219391226553475378244630449212590836854607462630784924079104488617247695 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (223203978363438308137986158568351033624510400566336004274173571933306760699667673590744286107355290552033178552871936729255 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (31000476409338160239529 : Int) * (89203131705773909774816799879406780751401030711107020268994546700463333197496453468157887871572709 : Int) * (223203978363438308137986158568351033624510400566336004274173571933306760699667673590744286107355290552033178552871936729255 : Int) = (2765339580083928971446264146640194835097756401551278235270855714312279004082718800970141973817877261219763732265379414061 : Int) * 852745323600976941700009 * 261747525534225745316555850219391226553475378244630449212590836854607462630784924079104488617247695 := rfl
  have hBridge23 : ((q11EdgeS002G034082P04LogY ^ 2) * q11EdgeS002G034082P04LogH1) = N3.frac (2765339580083928971446264146640194835097756401551278235270855714312279004082718800970141973817877261219763732265379414061) (223203978363438308137986158568351033624510400566336004274173571933306760699667673590744286107355290552033178552871936729255) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (223203978363438308137986158568351033624510400566336004274173571933306760699667673590744286107355290552033178552871936729255 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (223203978363438308137986158568351033624510400566336004274173571933306760699667673590744286107355290552033178552871936729255 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 223203978363438308137986158568351033624510400566336004274173571933306760699667673590744286107355290552033178552871936729255 + (2765339580083928971446264146640194835097756401551278235270855714312279004082718800970141973817877261219763732265379414061 : Int) * 1) * (223203978363438308137986158568351033624510400566336004274173571933306760699667673590744286107355290552033178552871936729255 : Int) = (225969317943522237109432422714991228459608156967887282509444427647619039703750392391714428081173167813252942285137316143316 : Int) * 1 * 223203978363438308137986158568351033624510400566336004274173571933306760699667673590744286107355290552033178552871936729255 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS002G034082P04LogY ^ 2) * q11EdgeS002G034082P04LogH1)) = N3.frac (225969317943522237109432422714991228459608156967887282509444427647619039703750392391714428081173167813252942285137316143316) (223203978363438308137986158568351033624510400566336004274173571933306760699667673590744286107355290552033178552871936729255) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (223203978363438308137986158568351033624510400566336004274173571933306760699667673590744286107355290552033178552871936729255 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (223203978363438308137986158568351033624510400566336004274173571933306760699667673590744286107355290552033178552871936729255 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (225969317943522237109432422714991228459608156967887282509444427647619039703750392391714428081173167813252942285137316143316 : Int) * 223203978363438308137986158568351033624510400566336004274173571933306760699667673590744286107355290552033178552871936729255 = (225969317943522237109432422714991228459608156967887282509444427647619039703750392391714428081173167813252942285137316143316 : Int) * 223203978363438308137986158568351033624510400566336004274173571933306760699667673590744286107355290552033178552871936729255 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS002G034082P04LogY ^ 2) * q11EdgeS002G034082P04LogH1)) = q11EdgeS002G034082P04LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G034082P04LogY ^ 2) 0 5 q11EdgeS002G034082P04LogH1 q11EdgeS002G034082P04LogH0 q11EdgeS002G034082P04LogH1_exact hBridge32
theorem q11EdgeS002G034082P04LogP0_exact : (q11EdgeS002G034082P04LogY ^ 2) ^ (0 : Nat) = q11EdgeS002G034082P04LogP0 := by
  have hBridge1 : q11EdgeS002G034082P04LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS002G034082P04LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS002G034082P04LogP1_exact : (q11EdgeS002G034082P04LogY ^ 2) ^ (1 : Nat) = q11EdgeS002G034082P04LogP1 := by
  have hBridge1 : q11EdgeS002G034082P04LogP1 = N3.frac (31000476409338160239529) (852745323600976941700009) := rfl
  have hBridge2 : q11EdgeS002G034082P04LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS002G034082P04LogY = N3.frac (-176069521523) (923442106253) := rfl
  have hInt4 : (923442106253 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (923442106253 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (852745323600976941700009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-176069521523 : Int) * (-176069521523 : Int) * (852745323600976941700009 : Int) = (31000476409338160239529 : Int) * 923442106253 * 923442106253 := rfl
  have hBridge8 : (q11EdgeS002G034082P04LogY * q11EdgeS002G034082P04LogY) = N3.frac (31000476409338160239529) (852745323600976941700009) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G034082P04LogY ^ 2) = (q11EdgeS002G034082P04LogY * q11EdgeS002G034082P04LogY) := pow_two q11EdgeS002G034082P04LogY
  have hBridge10 : (q11EdgeS002G034082P04LogY ^ 2) = N3.frac (31000476409338160239529) (852745323600976941700009) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (852745323600976941700009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (852745323600976941700009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (31000476409338160239529 : Int) * (852745323600976941700009 : Int) = (31000476409338160239529 : Int) * 1 * 852745323600976941700009 := rfl
  have hBridge15 : (q11EdgeS002G034082P04LogP0 * (q11EdgeS002G034082P04LogY ^ 2)) = N3.frac (31000476409338160239529) (852745323600976941700009) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (852745323600976941700009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (852745323600976941700009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (31000476409338160239529 : Int) * 852745323600976941700009 = (31000476409338160239529 : Int) * 852745323600976941700009 := rfl
  have hBridge19 : (q11EdgeS002G034082P04LogP0 * (q11EdgeS002G034082P04LogY ^ 2)) = q11EdgeS002G034082P04LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G034082P04LogY ^ 2) 0 q11EdgeS002G034082P04LogP0 q11EdgeS002G034082P04LogP1 q11EdgeS002G034082P04LogP0_exact hBridge19
theorem q11EdgeS002G034082P04LogP2_exact : (q11EdgeS002G034082P04LogY ^ 2) ^ (2 : Nat) = q11EdgeS002G034082P04LogP2 := by
  have hBridge1 : q11EdgeS002G034082P04LogP2 = N3.frac (961029537605931792337075459890320310654141841) (727174586923334881892225972070910016474950600081) := rfl
  have hBridge2 : q11EdgeS002G034082P04LogP1 = N3.frac (31000476409338160239529) (852745323600976941700009) := rfl
  have hBridge3 : q11EdgeS002G034082P04LogY = N3.frac (-176069521523) (923442106253) := rfl
  have hInt4 : (923442106253 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (923442106253 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (852745323600976941700009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-176069521523 : Int) * (-176069521523 : Int) * (852745323600976941700009 : Int) = (31000476409338160239529 : Int) * 923442106253 * 923442106253 := rfl
  have hBridge8 : (q11EdgeS002G034082P04LogY * q11EdgeS002G034082P04LogY) = N3.frac (31000476409338160239529) (852745323600976941700009) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G034082P04LogY ^ 2) = (q11EdgeS002G034082P04LogY * q11EdgeS002G034082P04LogY) := pow_two q11EdgeS002G034082P04LogY
  have hBridge10 : (q11EdgeS002G034082P04LogY ^ 2) = N3.frac (31000476409338160239529) (852745323600976941700009) := hBridge9.trans hBridge8
  have hInt11 : (852745323600976941700009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (852745323600976941700009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (727174586923334881892225972070910016474950600081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (31000476409338160239529 : Int) * (31000476409338160239529 : Int) * (727174586923334881892225972070910016474950600081 : Int) = (961029537605931792337075459890320310654141841 : Int) * 852745323600976941700009 * 852745323600976941700009 := rfl
  have hBridge15 : (q11EdgeS002G034082P04LogP1 * (q11EdgeS002G034082P04LogY ^ 2)) = N3.frac (961029537605931792337075459890320310654141841) (727174586923334881892225972070910016474950600081) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (727174586923334881892225972070910016474950600081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (727174586923334881892225972070910016474950600081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (961029537605931792337075459890320310654141841 : Int) * 727174586923334881892225972070910016474950600081 = (961029537605931792337075459890320310654141841 : Int) * 727174586923334881892225972070910016474950600081 := rfl
  have hBridge19 : (q11EdgeS002G034082P04LogP1 * (q11EdgeS002G034082P04LogY ^ 2)) = q11EdgeS002G034082P04LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G034082P04LogY ^ 2) 1 q11EdgeS002G034082P04LogP1 q11EdgeS002G034082P04LogP2 q11EdgeS002G034082P04LogP1_exact hBridge19
theorem q11EdgeS002G034082P04LogP3_exact : (q11EdgeS002G034082P04LogY ^ 2) ^ (3 : Nat) = q11EdgeS002G034082P04LogP3 := by
  have hBridge1 : q11EdgeS002G034082P04LogP3 = N3.frac (29792373509229848845439860778490642242111134048379667264628501032889) (620094728440345939427506241998400124617289218145877235648407426833100729) := rfl
  have hBridge2 : q11EdgeS002G034082P04LogP2 = N3.frac (961029537605931792337075459890320310654141841) (727174586923334881892225972070910016474950600081) := rfl
  have hBridge3 : q11EdgeS002G034082P04LogY = N3.frac (-176069521523) (923442106253) := rfl
  have hInt4 : (923442106253 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (923442106253 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (852745323600976941700009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-176069521523 : Int) * (-176069521523 : Int) * (852745323600976941700009 : Int) = (31000476409338160239529 : Int) * 923442106253 * 923442106253 := rfl
  have hBridge8 : (q11EdgeS002G034082P04LogY * q11EdgeS002G034082P04LogY) = N3.frac (31000476409338160239529) (852745323600976941700009) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G034082P04LogY ^ 2) = (q11EdgeS002G034082P04LogY * q11EdgeS002G034082P04LogY) := pow_two q11EdgeS002G034082P04LogY
  have hBridge10 : (q11EdgeS002G034082P04LogY ^ 2) = N3.frac (31000476409338160239529) (852745323600976941700009) := hBridge9.trans hBridge8
  have hInt11 : (727174586923334881892225972070910016474950600081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (852745323600976941700009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (620094728440345939427506241998400124617289218145877235648407426833100729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (961029537605931792337075459890320310654141841 : Int) * (31000476409338160239529 : Int) * (620094728440345939427506241998400124617289218145877235648407426833100729 : Int) = (29792373509229848845439860778490642242111134048379667264628501032889 : Int) * 727174586923334881892225972070910016474950600081 * 852745323600976941700009 := rfl
  have hBridge15 : (q11EdgeS002G034082P04LogP2 * (q11EdgeS002G034082P04LogY ^ 2)) = N3.frac (29792373509229848845439860778490642242111134048379667264628501032889) (620094728440345939427506241998400124617289218145877235648407426833100729) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (620094728440345939427506241998400124617289218145877235648407426833100729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (620094728440345939427506241998400124617289218145877235648407426833100729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (29792373509229848845439860778490642242111134048379667264628501032889 : Int) * 620094728440345939427506241998400124617289218145877235648407426833100729 = (29792373509229848845439860778490642242111134048379667264628501032889 : Int) * 620094728440345939427506241998400124617289218145877235648407426833100729 := rfl
  have hBridge19 : (q11EdgeS002G034082P04LogP2 * (q11EdgeS002G034082P04LogY ^ 2)) = q11EdgeS002G034082P04LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G034082P04LogY ^ 2) 2 q11EdgeS002G034082P04LogP2 q11EdgeS002G034082P04LogP3 q11EdgeS002G034082P04LogP2_exact hBridge19
theorem q11EdgeS002G034082P04LogP4_exact : (q11EdgeS002G034082P04LogY ^ 2) ^ (4 : Nat) = q11EdgeS002G034082P04LogP4 := by
  have hBridge1 : q11EdgeS002G034082P04LogP4 = N3.frac (923577772151071069053712891269733936874043885414707886412823302175647671754082968146869281) (528782879867122717811223939837153993037323996453798887298163306776984772991484695109301997206561) := rfl
  have hBridge2 : q11EdgeS002G034082P04LogP3 = N3.frac (29792373509229848845439860778490642242111134048379667264628501032889) (620094728440345939427506241998400124617289218145877235648407426833100729) := rfl
  have hBridge3 : q11EdgeS002G034082P04LogY = N3.frac (-176069521523) (923442106253) := rfl
  have hInt4 : (923442106253 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (923442106253 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (852745323600976941700009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-176069521523 : Int) * (-176069521523 : Int) * (852745323600976941700009 : Int) = (31000476409338160239529 : Int) * 923442106253 * 923442106253 := rfl
  have hBridge8 : (q11EdgeS002G034082P04LogY * q11EdgeS002G034082P04LogY) = N3.frac (31000476409338160239529) (852745323600976941700009) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G034082P04LogY ^ 2) = (q11EdgeS002G034082P04LogY * q11EdgeS002G034082P04LogY) := pow_two q11EdgeS002G034082P04LogY
  have hBridge10 : (q11EdgeS002G034082P04LogY ^ 2) = N3.frac (31000476409338160239529) (852745323600976941700009) := hBridge9.trans hBridge8
  have hInt11 : (620094728440345939427506241998400124617289218145877235648407426833100729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (852745323600976941700009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (528782879867122717811223939837153993037323996453798887298163306776984772991484695109301997206561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (29792373509229848845439860778490642242111134048379667264628501032889 : Int) * (31000476409338160239529 : Int) * (528782879867122717811223939837153993037323996453798887298163306776984772991484695109301997206561 : Int) = (923577772151071069053712891269733936874043885414707886412823302175647671754082968146869281 : Int) * 620094728440345939427506241998400124617289218145877235648407426833100729 * 852745323600976941700009 := rfl
  have hBridge15 : (q11EdgeS002G034082P04LogP3 * (q11EdgeS002G034082P04LogY ^ 2)) = N3.frac (923577772151071069053712891269733936874043885414707886412823302175647671754082968146869281) (528782879867122717811223939837153993037323996453798887298163306776984772991484695109301997206561) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (528782879867122717811223939837153993037323996453798887298163306776984772991484695109301997206561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (528782879867122717811223939837153993037323996453798887298163306776984772991484695109301997206561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (923577772151071069053712891269733936874043885414707886412823302175647671754082968146869281 : Int) * 528782879867122717811223939837153993037323996453798887298163306776984772991484695109301997206561 = (923577772151071069053712891269733936874043885414707886412823302175647671754082968146869281 : Int) * 528782879867122717811223939837153993037323996453798887298163306776984772991484695109301997206561 := rfl
  have hBridge19 : (q11EdgeS002G034082P04LogP3 * (q11EdgeS002G034082P04LogY ^ 2)) = q11EdgeS002G034082P04LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G034082P04LogY ^ 2) 3 q11EdgeS002G034082P04LogP3 q11EdgeS002G034082P04LogP4 q11EdgeS002G034082P04LogP3_exact hBridge19
theorem q11EdgeS002G034082P04LogP5_exact : (q11EdgeS002G034082P04LogY ^ 2) ^ (5 : Nat) = q11EdgeS002G034082P04LogP5 := by
  have hBridge1 : q11EdgeS002G034082P04LogP5 = N3.frac (28631350937758373140936302817951674616449061035270777860161675862550569674949094466976791456939576522314412008649) (450917128006946077046436683976466734594970506194618190452875902895569213534682168870190476984556142529359956672468559049) := rfl
  have hBridge2 : q11EdgeS002G034082P04LogP4 = N3.frac (923577772151071069053712891269733936874043885414707886412823302175647671754082968146869281) (528782879867122717811223939837153993037323996453798887298163306776984772991484695109301997206561) := rfl
  have hBridge3 : q11EdgeS002G034082P04LogY = N3.frac (-176069521523) (923442106253) := rfl
  have hInt4 : (923442106253 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (923442106253 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (852745323600976941700009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-176069521523 : Int) * (-176069521523 : Int) * (852745323600976941700009 : Int) = (31000476409338160239529 : Int) * 923442106253 * 923442106253 := rfl
  have hBridge8 : (q11EdgeS002G034082P04LogY * q11EdgeS002G034082P04LogY) = N3.frac (31000476409338160239529) (852745323600976941700009) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G034082P04LogY ^ 2) = (q11EdgeS002G034082P04LogY * q11EdgeS002G034082P04LogY) := pow_two q11EdgeS002G034082P04LogY
  have hBridge10 : (q11EdgeS002G034082P04LogY ^ 2) = N3.frac (31000476409338160239529) (852745323600976941700009) := hBridge9.trans hBridge8
  have hInt11 : (528782879867122717811223939837153993037323996453798887298163306776984772991484695109301997206561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (852745323600976941700009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (450917128006946077046436683976466734594970506194618190452875902895569213534682168870190476984556142529359956672468559049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (923577772151071069053712891269733936874043885414707886412823302175647671754082968146869281 : Int) * (31000476409338160239529 : Int) * (450917128006946077046436683976466734594970506194618190452875902895569213534682168870190476984556142529359956672468559049 : Int) = (28631350937758373140936302817951674616449061035270777860161675862550569674949094466976791456939576522314412008649 : Int) * 528782879867122717811223939837153993037323996453798887298163306776984772991484695109301997206561 * 852745323600976941700009 := rfl
  have hBridge15 : (q11EdgeS002G034082P04LogP4 * (q11EdgeS002G034082P04LogY ^ 2)) = N3.frac (28631350937758373140936302817951674616449061035270777860161675862550569674949094466976791456939576522314412008649) (450917128006946077046436683976466734594970506194618190452875902895569213534682168870190476984556142529359956672468559049) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (450917128006946077046436683976466734594970506194618190452875902895569213534682168870190476984556142529359956672468559049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (450917128006946077046436683976466734594970506194618190452875902895569213534682168870190476984556142529359956672468559049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (28631350937758373140936302817951674616449061035270777860161675862550569674949094466976791456939576522314412008649 : Int) * 450917128006946077046436683976466734594970506194618190452875902895569213534682168870190476984556142529359956672468559049 = (28631350937758373140936302817951674616449061035270777860161675862550569674949094466976791456939576522314412008649 : Int) * 450917128006946077046436683976466734594970506194618190452875902895569213534682168870190476984556142529359956672468559049 := rfl
  have hBridge19 : (q11EdgeS002G034082P04LogP4 * (q11EdgeS002G034082P04LogY ^ 2)) = q11EdgeS002G034082P04LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G034082P04LogY ^ 2) 4 q11EdgeS002G034082P04LogP4 q11EdgeS002G034082P04LogP5 q11EdgeS002G034082P04LogP4_exact hBridge19
theorem q11EdgeS002G034082P04LogP6_exact : (q11EdgeS002G034082P04LogY ^ 2) ^ (6 : Nat) = q11EdgeS002G034082P04LogP6 := by
  have hBridge1 : q11EdgeS002G034082P04LogP6 = N3.frac (887585519313460458388966317911255490885523455943557949664135840461470084154116359621582642567202601698020759640895294839734539859686321) (384517472239506375264312464070893199724503189339229940894567077925712053920007954109424720219771223066995713619467116818331505273283932660331441) := rfl
  have hBridge2 : q11EdgeS002G034082P04LogP5 = N3.frac (28631350937758373140936302817951674616449061035270777860161675862550569674949094466976791456939576522314412008649) (450917128006946077046436683976466734594970506194618190452875902895569213534682168870190476984556142529359956672468559049) := rfl
  have hBridge3 : q11EdgeS002G034082P04LogY = N3.frac (-176069521523) (923442106253) := rfl
  have hInt4 : (923442106253 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (923442106253 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (852745323600976941700009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-176069521523 : Int) * (-176069521523 : Int) * (852745323600976941700009 : Int) = (31000476409338160239529 : Int) * 923442106253 * 923442106253 := rfl
  have hBridge8 : (q11EdgeS002G034082P04LogY * q11EdgeS002G034082P04LogY) = N3.frac (31000476409338160239529) (852745323600976941700009) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G034082P04LogY ^ 2) = (q11EdgeS002G034082P04LogY * q11EdgeS002G034082P04LogY) := pow_two q11EdgeS002G034082P04LogY
  have hBridge10 : (q11EdgeS002G034082P04LogY ^ 2) = N3.frac (31000476409338160239529) (852745323600976941700009) := hBridge9.trans hBridge8
  have hInt11 : (450917128006946077046436683976466734594970506194618190452875902895569213534682168870190476984556142529359956672468559049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (852745323600976941700009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (384517472239506375264312464070893199724503189339229940894567077925712053920007954109424720219771223066995713619467116818331505273283932660331441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (28631350937758373140936302817951674616449061035270777860161675862550569674949094466976791456939576522314412008649 : Int) * (31000476409338160239529 : Int) * (384517472239506375264312464070893199724503189339229940894567077925712053920007954109424720219771223066995713619467116818331505273283932660331441 : Int) = (887585519313460458388966317911255490885523455943557949664135840461470084154116359621582642567202601698020759640895294839734539859686321 : Int) * 450917128006946077046436683976466734594970506194618190452875902895569213534682168870190476984556142529359956672468559049 * 852745323600976941700009 := rfl
  have hBridge15 : (q11EdgeS002G034082P04LogP5 * (q11EdgeS002G034082P04LogY ^ 2)) = N3.frac (887585519313460458388966317911255490885523455943557949664135840461470084154116359621582642567202601698020759640895294839734539859686321) (384517472239506375264312464070893199724503189339229940894567077925712053920007954109424720219771223066995713619467116818331505273283932660331441) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (384517472239506375264312464070893199724503189339229940894567077925712053920007954109424720219771223066995713619467116818331505273283932660331441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (384517472239506375264312464070893199724503189339229940894567077925712053920007954109424720219771223066995713619467116818331505273283932660331441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (887585519313460458388966317911255490885523455943557949664135840461470084154116359621582642567202601698020759640895294839734539859686321 : Int) * 384517472239506375264312464070893199724503189339229940894567077925712053920007954109424720219771223066995713619467116818331505273283932660331441 = (887585519313460458388966317911255490885523455943557949664135840461470084154116359621582642567202601698020759640895294839734539859686321 : Int) * 384517472239506375264312464070893199724503189339229940894567077925712053920007954109424720219771223066995713619467116818331505273283932660331441 := rfl
  have hBridge19 : (q11EdgeS002G034082P04LogP5 * (q11EdgeS002G034082P04LogY ^ 2)) = q11EdgeS002G034082P04LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G034082P04LogY ^ 2) 5 q11EdgeS002G034082P04LogP5 q11EdgeS002G034082P04LogP6 q11EdgeS002G034082P04LogP5_exact hBridge19
def q11EdgeS002G034082P04LogPositive : QI := ⟨((1099772003509 : Rat) / 1099511627776), ((68735750345 : Rat) / 68719476736)⟩
theorem q11EdgeS002G034082P04LogPositive_exact : logPos q11EdgeS002G034082P04LogArgument q11EdgeS002G034082P04LogK = q11EdgeS002G034082P04LogPositive := by
  refine q11LogPos082_exact q11EdgeS002G034082P04LogArgument q11EdgeS002G034082P04LogK q11EdgeS002G034082P04LogDown q11EdgeS002G034082P04LogUp q11EdgeS002G034082P04LogY q11EdgeS002G034082P04LogH0 q11EdgeS002G034082P04LogP6 q11EdgeS002G034082P04LogPositive
    q11EdgeS002G034082P04LogDown_exact q11EdgeS002G034082P04LogUp_exact q11EdgeS002G034082P04LogY_exact q11EdgeS002G034082P04LogH0_exact q11EdgeS002G034082P04LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G034082P04LogDown = N3.frac (373686292365) (549755813888) := rfl
  have hBridge5 : q11EdgeS002G034082P04LogUp = N3.frac (747372584731) (1099511627776) := rfl
  have hBridge6 : q11EdgeS002G034082P04LogY = N3.frac (-176069521523) (923442106253) := rfl
  have hBridge7 : q11EdgeS002G034082P04LogH0 = N3.frac (225969317943522237109432422714991228459608156967887282509444427647619039703750392391714428081173167813252942285137316143316) (223203978363438308137986158568351033624510400566336004274173571933306760699667673590744286107355290552033178552871936729255) := rfl
  have hBridge8 : q11EdgeS002G034082P04LogP6 = N3.frac (887585519313460458388966317911255490885523455943557949664135840461470084154116359621582642567202601698020759640895294839734539859686321) (384517472239506375264312464070893199724503189339229940894567077925712053920007954109424720219771223066995713619467116818331505273283932660331441) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (549755813888 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 549755813887 rfl
  have hInt11 : (0 : Int) * 549755813888 < (373686292365 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 373686292364 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS002G034082P04LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (923442106253 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 923442106252 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-176069521523 : Int) * 1 < (0 : Int) * 923442106253 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 176069521522 rfl
  have hBridge16 : q11EdgeS002G034082P04LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS002G034082P04LogY) = N3.frac (176069521523) (923442106253) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-176069521523) (923442106253))
  have hInt18 : (923442106253 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (223203978363438308137986158568351033624510400566336004274173571933306760699667673590744286107355290552033178552871936729255 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (206115951903982511193968768826118521555287509024882043833850853757001200343665760457773407088901015982772309494402487775438589003531515 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-176069521523 : Int) * (225969317943522237109432422714991228459608156967887282509444427647619039703750392391714428081173167813252942285137316143316 : Int) * (206115951903982511193968768826118521555287509024882043833850853757001200343665760457773407088901015982772309494402487775438589003531515 : Int) = (-39786309689194618625168321257531182194025188529403792307634607104474876770824071257032658941907754661385629766316061487706031814590268 : Int) * 923442106253 * 223203978363438308137986158568351033624510400566336004274173571933306760699667673590744286107355290552033178552871936729255 := rfl
  have hBridge22 : (q11EdgeS002G034082P04LogY * q11EdgeS002G034082P04LogH0) = N3.frac (-39786309689194618625168321257531182194025188529403792307634607104474876770824071257032658941907754661385629766316061487706031814590268) (206115951903982511193968768826118521555287509024882043833850853757001200343665760457773407088901015982772309494402487775438589003531515) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (206115951903982511193968768826118521555287509024882043833850853757001200343665760457773407088901015982772309494402487775438589003531515 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (206115951903982511193968768826118521555287509024882043833850853757001200343665760457773407088901015982772309494402487775438589003531515 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-39786309689194618625168321257531182194025188529403792307634607104474876770824071257032658941907754661385629766316061487706031814590268 : Int) * (206115951903982511193968768826118521555287509024882043833850853757001200343665760457773407088901015982772309494402487775438589003531515 : Int) = (-79572619378389237250336642515062364388050377058807584615269214208949753541648142514065317883815509322771259532632122975412063629180536 : Int) * 1 * 206115951903982511193968768826118521555287509024882043833850853757001200343665760457773407088901015982772309494402487775438589003531515 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS002G034082P04LogY * q11EdgeS002G034082P04LogH0)) = N3.frac (-79572619378389237250336642515062364388050377058807584615269214208949753541648142514065317883815509322771259532632122975412063629180536) (206115951903982511193968768826118521555287509024882043833850853757001200343665760457773407088901015982772309494402487775438589003531515) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (923442106253 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (384517472239506375264312464070893199724503189339229940894567077925712053920007954109424720219771223066995713619467116818331505273283932660331441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (355079624455929224051098121405546003064609824497434551940759721444311121336682850321320530477890775282784420313683512498193245190749291145959483498118600573 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (176069521523 : Int) * (887585519313460458388966317911255490885523455943557949664135840461470084154116359621582642567202601698020759640895294839734539859686321 : Int) * (355079624455929224051098121405546003064609824497434551940759721444311121336682850321320530477890775282784420313683512498193245190749291145959483498118600573 : Int) = (156276757696264458361925551017197859056420602455375618691587315983326501234193811629438653220809294453571262486093423865774071401431542095338186883 : Int) * 923442106253 * 384517472239506375264312464070893199724503189339229940894567077925712053920007954109424720219771223066995713619467116818331505273283932660331441 := rfl
  have hBridge32 : ((-q11EdgeS002G034082P04LogY) * q11EdgeS002G034082P04LogP6) = N3.frac (156276757696264458361925551017197859056420602455375618691587315983326501234193811629438653220809294453571262486093423865774071401431542095338186883) (355079624455929224051098121405546003064609824497434551940759721444311121336682850321320530477890775282784420313683512498193245190749291145959483498118600573) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (923442106253 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (923442106253 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (852745323600976941700009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-176069521523 : Int) * (-176069521523 : Int) * (852745323600976941700009 : Int) = (31000476409338160239529 : Int) * 923442106253 * 923442106253 := rfl
  have hBridge37 : (q11EdgeS002G034082P04LogY * q11EdgeS002G034082P04LogY) = N3.frac (31000476409338160239529) (852745323600976941700009) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS002G034082P04LogY ^ 2) = (q11EdgeS002G034082P04LogY * q11EdgeS002G034082P04LogY) := pow_two q11EdgeS002G034082P04LogY
  have hBridge39 : (q11EdgeS002G034082P04LogY ^ 2) = N3.frac (31000476409338160239529) (852745323600976941700009) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (852745323600976941700009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (852745323600976941700009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 852745323600976941700009 - (31000476409338160239529 : Int) * 1) * (852745323600976941700009 : Int) = (821744847191638781460480 : Int) * 1 * 852745323600976941700009 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS002G034082P04LogY ^ 2)) = N3.frac (821744847191638781460480) (852745323600976941700009) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (355079624455929224051098121405546003064609824497434551940759721444311121336682850321320530477890775282784420313683512498193245190749291145959483498118600573 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (852745323600976941700009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (342171154345651065079211645020351576290551170194124027157835856457074251009362806331176683856069874467145523091336488697487203707551106588250405442483650560 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (821744847191638781460480 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (156276757696264458361925551017197859056420602455375618691587315983326501234193811629438653220809294453571262486093423865774071401431542095338186883 : Int) * 852745323600976941700009 * (342171154345651065079211645020351576290551170194124027157835856457074251009362806331176683856069874467145523091336488697487203707551106588250405442483650560 : Int) = (156276757696264458361925551017197859056420602455375618691587315983326501234193811629438653220809294453571262486093423865774071401431542095338186883 : Int) * 355079624455929224051098121405546003064609824497434551940759721444311121336682850321320530477890775282784420313683512498193245190749291145959483498118600573 * (821744847191638781460480 : Int) := rfl
  have hBridge50 : (((-q11EdgeS002G034082P04LogY) * q11EdgeS002G034082P04LogP6) / ((1 : Rat) - (q11EdgeS002G034082P04LogY ^ 2))) = N3.frac (156276757696264458361925551017197859056420602455375618691587315983326501234193811629438653220809294453571262486093423865774071401431542095338186883) (342171154345651065079211645020351576290551170194124027157835856457074251009362806331176683856069874467145523091336488697487203707551106588250405442483650560) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (342171154345651065079211645020351576290551170194124027157835856457074251009362806331176683856069874467145523091336488697487203707551106588250405442483650560 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (171085577172825532539605822510175788145275585097062013578917928228537125504681403165588341928034937233572761545668244348743601853775553294125202721241825280 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (156276757696264458361925551017197859056420602455375618691587315983326501234193811629438653220809294453571262486093423865774071401431542095338186883 : Int) * (171085577172825532539605822510175788145275585097062013578917928228537125504681403165588341928034937233572761545668244348743601853775553294125202721241825280 : Int) = (156276757696264458361925551017197859056420602455375618691587315983326501234193811629438653220809294453571262486093423865774071401431542095338186883 : Int) * 1 * 342171154345651065079211645020351576290551170194124027157835856457074251009362806331176683856069874467145523091336488697487203707551106588250405442483650560 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS002G034082P04LogY) * q11EdgeS002G034082P04LogP6) / ((1 : Rat) - (q11EdgeS002G034082P04LogY ^ 2)))) = N3.frac (156276757696264458361925551017197859056420602455375618691587315983326501234193811629438653220809294453571262486093423865774071401431542095338186883) (171085577172825532539605822510175788145275585097062013578917928228537125504681403165588341928034937233572761545668244348743601853775553294125202721241825280) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge61 : (q11EdgeS002G034082P04LogK : Rat) = (2 : Rat) := by simp only [q11EdgeS002G034082P04LogK, Int.cast_ofNat]
  have hBridge62 : (q11EdgeS002G034082P04LogK : Rat) = N3.frac (2) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (2 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS002G034082P04LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((747372584731 : Int) * 549755813888 - (373686292365 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := rfl
  have hBridge71 : (q11EdgeS002G034082P04LogUp - q11EdgeS002G034082P04LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (747372584730 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (373686292365 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 549755813888 * (747372584730 : Int) = (1 : Int) * 1099511627776 * (373686292365 : Int) := rfl
  have hBridge77 : ((q11EdgeS002G034082P04LogUp - q11EdgeS002G034082P04LogDown) / q11EdgeS002G034082P04LogDown) = N3.frac (1) (747372584730) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (206115951903982511193968768826118521555287509024882043833850853757001200343665760457773407088901015982772309494402487775438589003531515 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (171085577172825532539605822510175788145275585097062013578917928228537125504681403165588341928034937233572761545668244348743601853775553294125202721241825280 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (1129164809340648514761398428567160201758818861640609289620858326308345028330897260892883056725030585741580226201410412701707772234918651741226337960196046848 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-79572619378389237250336642515062364388050377058807584615269214208949753541648142514065317883815509322771259532632122975412063629180536 : Int) * 171085577172825532539605822510175788145275585097062013578917928228537125504681403165588341928034937233572761545668244348743601853775553294125202721241825280 - (156276757696264458361925551017197859056420602455375618691587315983326501234193811629438653220809294453571262486093423865774071401431542095338186883 : Int) * 206115951903982511193968768826118521555287509024882043833850853757001200343665760457773407088901015982772309494402487775438589003531515) * (1129164809340648514761398428567160201758818861640609289620858326308345028330897260892883056725030585741580226201410412701707772234918651741226337960196046848 : Int) = (-435922600709645925368796598145832635378646193239854985549903368372528978931551833585438258525029971411850968028833404763770799827120372082823731215443161543 : Int) * 206115951903982511193968768826118521555287509024882043833850853757001200343665760457773407088901015982772309494402487775438589003531515 * 171085577172825532539605822510175788145275585097062013578917928228537125504681403165588341928034937233572761545668244348743601853775553294125202721241825280 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS002G034082P04LogY * q11EdgeS002G034082P04LogH0)) - ((2 : Rat) * (((-q11EdgeS002G034082P04LogY) * q11EdgeS002G034082P04LogP6) / ((1 : Rat) - (q11EdgeS002G034082P04LogY ^ 2))))) = N3.frac (-435922600709645925368796598145832635378646193239854985549903368372528978931551833585438258525029971411850968028833404763770799827120372082823731215443161543) (1129164809340648514761398428567160201758818861640609289620858326308345028330897260892883056725030585741580226201410412701707772234918651741226337960196046848) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (2 : Int) * (693147180559945309417 : Int) * (500000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS002G034082P04LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (1129164809340648514761398428567160201758818861640609289620858326308345028330897260892883056725030585741580226201410412701707772234918651741226337960196046848 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (538427738828968293553065504344539738540086203403763432321957743791744722524117117353860405313983242865362275219636160231450925939044309492695969562624000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-435922600709645925368796598145832635378646193239854985549903368372528978931551833585438258525029971411850968028833404763770799827120372082823731215443161543 : Int) * 500000000000000000000 + (693147180559945309417 : Int) * 1129164809340648514761398428567160201758818861640609289620858326308345028330897260892883056725030585741580226201410412701707772234918651741226337960196046848) * (538427738828968293553065504344539738540086203403763432321957743791744722524117117353860405313983242865362275219636160231450925939044309492695969562624000000000000000000000 : Int) = (538555244090228799097719801805834724216164902301712975404125418475189933329250940993161145580409218888943741362296033256356361100406074896637483932667454693308712694438541 : Int) * 1129164809340648514761398428567160201758818861640609289620858326308345028330897260892883056725030585741580226201410412701707772234918651741226337960196046848 * 500000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS002G034082P04LogY * q11EdgeS002G034082P04LogH0)) - ((2 : Rat) * (((-q11EdgeS002G034082P04LogY) * q11EdgeS002G034082P04LogP6) / ((1 : Rat) - (q11EdgeS002G034082P04LogY ^ 2))))) + ((q11EdgeS002G034082P04LogK : Rat) * L2.lo)) = N3.frac (538555244090228799097719801805834724216164902301712975404125418475189933329250940993161145580409218888943741362296033256356361100406074896637483932667454693308712694438541) (538427738828968293553065504344539738540086203403763432321957743791744722524117117353860405313983242865362275219636160231450925939044309492695969562624000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (206115951903982511193968768826118521555287509024882043833850853757001200343665760457773407088901015982772309494402487775438589003531515 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (171085577172825532539605822510175788145275585097062013578917928228537125504681403165588341928034937233572761545668244348743601853775553294125202721241825280 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (5645824046703242573806992142835801008794094308203046448104291631541725141654486304464415283625152928707901131007052063508538861174593258706131689800980234240 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-79572619378389237250336642515062364388050377058807584615269214208949753541648142514065317883815509322771259532632122975412063629180536 : Int) * 171085577172825532539605822510175788145275585097062013578917928228537125504681403165588341928034937233572761545668244348743601853775553294125202721241825280 + (156276757696264458361925551017197859056420602455375618691587315983326501234193811629438653220809294453571262486093423865774071401431542095338186883 : Int) * 206115951903982511193968768826118521555287509024882043833850853757001200343665760457773407088901015982772309494402487775438589003531515) * (5645824046703242573806992142835801008794094308203046448104291631541725141654486304464415283625152928707901131007052063508538861174593258706131689800980234240 : Int) = (-2179612993233963618890528738842076809758172268475515165694726008217882039758210086470399725082198744485841406208463699736688023994513147919636877784895473437 : Int) * 206115951903982511193968768826118521555287509024882043833850853757001200343665760457773407088901015982772309494402487775438589003531515 * 171085577172825532539605822510175788145275585097062013578917928228537125504681403165588341928034937233572761545668244348743601853775553294125202721241825280 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS002G034082P04LogY * q11EdgeS002G034082P04LogH0)) + ((2 : Rat) * (((-q11EdgeS002G034082P04LogY) * q11EdgeS002G034082P04LogP6) / ((1 : Rat) - (q11EdgeS002G034082P04LogY ^ 2))))) = N3.frac (-2179612993233963618890528738842076809758172268475515165694726008217882039758210086470399725082198744485841406208463699736688023994513147919636877784895473437) (5645824046703242573806992142835801008794094308203046448104291631541725141654486304464415283625152928707901131007052063508538861174593258706131689800980234240) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (5645824046703242573806992142835801008794094308203046448104291631541725141654486304464415283625152928707901131007052063508538861174593258706131689800980234240 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (747372584730 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (5645824046703242573806992142835801008794094308203046448104291631541725141654486304464415283625152928707901131007052063508538861174593258706131689800980234240 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-2179612993233963618890528738842076809758172268475515165694726008217882039758210086470399725082198744485841406208463699736688023994513147919636877784895473437 : Int) * 747372584730 + (1 : Int) * 5645824046703242573806992142835801008794094308203046448104291631541725141654486304464415283625152928707901131007052063508538861174593258706131689800980234240) * (5645824046703242573806992142835801008794094308203046448104291631541725141654486304464415283625152928707901131007052063508538861174593258706131689800980234240 : Int) = (-2179612993226409389364243820930746251681981861130876608620471730001143668561384495972191397385805300027811971087591760590509046031363933781383624789223294749 : Int) * 5645824046703242573806992142835801008794094308203046448104291631541725141654486304464415283625152928707901131007052063508538861174593258706131689800980234240 * 747372584730 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS002G034082P04LogY * q11EdgeS002G034082P04LogH0)) + ((2 : Rat) * (((-q11EdgeS002G034082P04LogY) * q11EdgeS002G034082P04LogP6) / ((1 : Rat) - (q11EdgeS002G034082P04LogY ^ 2))))) + ((q11EdgeS002G034082P04LogUp - q11EdgeS002G034082P04LogDown) / q11EdgeS002G034082P04LogDown)) = N3.frac (-2179612993226409389364243820930746251681981861130876608620471730001143668561384495972191397385805300027811971087591760590509046031363933781383624789223294749) (5645824046703242573806992142835801008794094308203046448104291631541725141654486304464415283625152928707901131007052063508538861174593258706131689800980234240) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (2 : Int) * (693147180559945309418 : Int) * (250000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS002G034082P04LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (250000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (5645824046703242573806992142835801008794094308203046448104291631541725141654486304464415283625152928707901131007052063508538861174593258706131689800980234240 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (538427738828968293553065504344539738540086203403763432321957743791744722524117117353860405313983242865362275219636160231450925939044309492695969562624000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-2179612993226409389364243820930746251681981861130876608620471730001143668561384495972191397385805300027811971087591760590509046031363933781383624789223294749 : Int) * 250000000000000000000 + (346573590279972654709 : Int) * 5645824046703242573806992142835801008794094308203046448104291631541725141654486304464415283625152928707901131007052063508538861174593258706131689800980234240) * (538427738828968293553065504344539738540086203403763432321957743791744722524117117353860405313983242865362275219636160231450925939044309492695969562624000000000000000000000 : Int) = (538555245074594285003465386092698376479697835475280739795703453875380984716330490326550746860874681539278261666387064243691638215870479075233227971281889839965918598407539 : Int) * 5645824046703242573806992142835801008794094308203046448104291631541725141654486304464415283625152928707901131007052063508538861174593258706131689800980234240 * 250000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS002G034082P04LogY * q11EdgeS002G034082P04LogH0)) + ((2 : Rat) * (((-q11EdgeS002G034082P04LogY) * q11EdgeS002G034082P04LogP6) / ((1 : Rat) - (q11EdgeS002G034082P04LogY ^ 2))))) + ((q11EdgeS002G034082P04LogUp - q11EdgeS002G034082P04LogDown) / q11EdgeS002G034082P04LogDown)) + ((q11EdgeS002G034082P04LogK : Rat) * L2.hi)) = N3.frac (538555245074594285003465386092698376479697835475280739795703453875380984716330490326550746860874681539278261666387064243691638215870479075233227971281889839965918598407539) (538427738828968293553065504344539738540086203403763432321957743791744722524117117353860405313983242865362275219636160231450925939044309492695969562624000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (538427738828968293553065504344539738540086203403763432321957743791744722524117117353860405313983242865362275219636160231450925939044309492695969562624000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (1099772003509 : Int) * 538427738828968293553065504344539738540086203403763432321957743791744722524117117353860405313983242865362275219636160231450925939044309492695969562624000000000000000000000 ≤ (538555244090228799097719801805834724216164902301712975404125418475189933329250940993161145580409218888943741362296033256356361100406074896637483932667454693308712694438541 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 193417423915881451771429838641890794870237424340194470228867520588055362553606793326507337486819877139728322717678518243592524693137060087960168290977549945235117300514816 rfl
  have hInt115 : (538555244090228799097719801805834724216164902301712975404125418475189933329250940993161145580409218888943741362296033256356361100406074896637483932667454693308712694438541 : Int) * 1099511627776 < ((1099772003509 : Int)+1) * 538427738828968293553065504344539738540086203403763432321957743791744722524117117353860405313983242865362275219636160231450925939044309492695969562624000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 345010314913086841781635665702648943669848779063568962093090223203689359970510324027353067827163365725633952501957641987858401245907249404735801271646450054764882699485183 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS002G034082P04LogY * q11EdgeS002G034082P04LogH0)) - ((2 : Rat) * (((-q11EdgeS002G034082P04LogY) * q11EdgeS002G034082P04LogP6) / ((1 : Rat) - (q11EdgeS002G034082P04LogY ^ 2))))) + ((q11EdgeS002G034082P04LogK : Rat) * L2.lo))) = N3.frac (1099772003509) 1099511627776 := root129_rdn_cert (1099772003509 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (538427738828968293553065504344539738540086203403763432321957743791744722524117117353860405313983242865362275219636160231450925939044309492695969562624000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((1099772005520 : Int)-1) * 538427738828968293553065504344539738540086203403763432321957743791744722524117117353860405313983242865362275219636160231450925939044309492695969562624000000000000000000000 < (538555245074594285003465386092698376479697835475280739795703453875380984716330490326550746860874681539278261666387064243691638215870479075233227971281889839965918598407539 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 274960112429124500283428540162538607550290746400911471286016991177861031433897123543287405998741248236807124216063434919540327807857725531867135168587298498185647320203263 rfl
  have hInt119 : (538555245074594285003465386092698376479697835475280739795703453875380984716330490326550746860874681539278261666387064243691638215870479075233227971281889839965918598407539 : Int) * 1099511627776 ≤ (1099772005520 : Int) * 538427738828968293553065504344539738540086203403763432321957743791744722524117117353860405313983242865362275219636160231450925939044309492695969562624000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 263467626399843793269636964182001130989795457002851961035940752613883691090219993810572999315241994628555151003572725311910598131186583960828834394036701501814352679796736 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS002G034082P04LogY * q11EdgeS002G034082P04LogH0)) + ((2 : Rat) * (((-q11EdgeS002G034082P04LogY) * q11EdgeS002G034082P04LogP6) / ((1 : Rat) - (q11EdgeS002G034082P04LogY ^ 2))))) + ((q11EdgeS002G034082P04LogUp - q11EdgeS002G034082P04LogDown) / q11EdgeS002G034082P04LogDown)) + ((q11EdgeS002G034082P04LogK : Rat) * L2.hi))) = N3.frac (1099772005520) 1099511627776 := root129_rup_cert (1099772005520 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS002G034082P04LogPositive.lo = N3.frac (1099772003509) (1099511627776) := rfl
  have hBridge122 : q11EdgeS002G034082P04LogPositive.hi = N3.frac (68735750345) (68719476736) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (1099772003509 : Int) * 1099511627776 = (1099772003509 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS002G034082P04LogY * q11EdgeS002G034082P04LogH0)) - ((2 : Rat) * (((-q11EdgeS002G034082P04LogY) * q11EdgeS002G034082P04LogP6) / ((1 : Rat) - (q11EdgeS002G034082P04LogY ^ 2))))) + ((q11EdgeS002G034082P04LogK : Rat) * L2.lo))) = q11EdgeS002G034082P04LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (1099772005520 : Int) * 68719476736 = (68735750345 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS002G034082P04LogY * q11EdgeS002G034082P04LogH0)) + ((2 : Rat) * (((-q11EdgeS002G034082P04LogY) * q11EdgeS002G034082P04LogP6) / ((1 : Rat) - (q11EdgeS002G034082P04LogY ^ 2))))) + ((q11EdgeS002G034082P04LogUp - q11EdgeS002G034082P04LogDown) / q11EdgeS002G034082P04LogDown)) + ((q11EdgeS002G034082P04LogK : Rat) * L2.hi))) = q11EdgeS002G034082P04LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS002G034082P04LogValue : QI := ⟨((1099772003509 : Rat) / 1099511627776), ((68735750345 : Rat) / 68719476736)⟩
theorem q11EdgeS002G034082P04LogValue_exact : logI q11EdgeS002G034082P04LogArgument = q11EdgeS002G034082P04LogValue := by
  refine q11LogI082_exact q11EdgeS002G034082P04LogArgument q11EdgeS002G034082P04LogK q11EdgeS002G034082P04LogPositive q11EdgeS002G034082P04LogValue q11EdgeS002G034082P04LogK_exact q11EdgeS002G034082P04LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G034082P04LogArgument = N3.frac (269652794158548612733557274654518772810921) (99176230402757532787585873131798025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (99176230402757532787585873131798025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 99176230402757532787585873131798024999999 rfl
  have hInt7 : (0 : Int) * 99176230402757532787585873131798025000000 < (269652794158548612733557274654518772810921 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 269652794158548612733557274654518772810920 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS002G034082P04LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS002G034082P04LogPositive.lo = N3.frac (1099772003509) (1099511627776) := rfl
  have hBridge10 : q11EdgeS002G034082P04LogPositive.hi = N3.frac (68735750345) (68719476736) := rfl
  have hBridge11 : q11EdgeS002G034082P04LogValue.lo = N3.frac (1099772003509) (1099511627776) := rfl
  have hBridge12 : q11EdgeS002G034082P04LogValue.hi = N3.frac (68735750345) (68719476736) := rfl
  have hInt13 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1099772003509 : Int) * 1099511627776 = (1099772003509 : Int) * 1099511627776 := rfl
  have hBridge16 : q11EdgeS002G034082P04LogPositive.lo = q11EdgeS002G034082P04LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (68735750345 : Int) * 68719476736 = (68735750345 : Int) * 68719476736 := rfl
  have hBridge20 : q11EdgeS002G034082P04LogPositive.hi = q11EdgeS002G034082P04LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS002G034082P04AtanMagnitude : Rat := ((515444194900518311411 : Rat) / 63008539912500000000)
def q11EdgeS002G034082P04AtanReduced : Rat := ((63008539912500000000 : Rat) / 515444194900518311411)
def q11EdgeS002G034082P04AtanRatio : Rat := ((63008539912500000000 : Rat) / 515444194900518311411)
def q11EdgeS002G034082P04AtanDown : Rat := ((33601417461 : Rat) / 274877906944)
def q11EdgeS002G034082P04AtanUp : Rat := ((134405669845 : Rat) / 1099511627776)
def q11EdgeS002G034082P04AtanIndex : Nat := 0
theorem q11EdgeS002G034082P04AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS002G034082P04AtanArgument = q11EdgeS002G034082P04AtanMagnitude := by
  have hBridge1 : q11EdgeS002G034082P04AtanArgument = N3.frac (515444194900518311411) (63008539912500000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (63008539912500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 63008539912499999999 rfl
  have hInt5 : (0 : Int) * 63008539912500000000 ≤ (515444194900518311411 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 515444194900518311411 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS002G034082P04AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS002G034082P04AtanMagnitude = N3.frac (515444194900518311411) (63008539912500000000) := rfl
  have hInt8 : (63008539912500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (63008539912500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (515444194900518311411 : Int) * 63008539912500000000 = (515444194900518311411 : Int) * 63008539912500000000 := rfl
  have hBridge11 : q11EdgeS002G034082P04AtanArgument = q11EdgeS002G034082P04AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS002G034082P04AtanReduced_exact : q11AtanPArg082 q11EdgeS002G034082P04AtanMagnitude = q11EdgeS002G034082P04AtanReduced := by
  have hBridge1 : q11EdgeS002G034082P04AtanMagnitude = N3.frac (515444194900518311411) (63008539912500000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (63008539912500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 63008539912499999999 rfl
  have hInt5 : (1 : Int) * 63008539912500000000 < (515444194900518311411 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 452435654988018311410 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS002G034082P04AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (63008539912500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (515444194900518311411 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (515444194900518311411 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 63008539912500000000 * (515444194900518311411 : Int) = (63008539912500000000 : Int) * 1 * (515444194900518311411 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS002G034082P04AtanMagnitude) = N3.frac (63008539912500000000) (515444194900518311411) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS002G034082P04AtanReduced = N3.frac (63008539912500000000) (515444194900518311411) := rfl
  have hInt14 : (515444194900518311411 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (515444194900518311411 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (63008539912500000000 : Int) * 515444194900518311411 = (63008539912500000000 : Int) * 515444194900518311411 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS002G034082P04AtanMagnitude) = q11EdgeS002G034082P04AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS002G034082P04AtanIndex_exact : atIdx q11EdgeS002G034082P04AtanReduced = q11EdgeS002G034082P04AtanIndex := by
  have hBridge1 : q11EdgeS002G034082P04AtanReduced = N3.frac (63008539912500000000) (515444194900518311411) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (515444194900518311411 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 515444194900518311410 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (63008539912500000000 : Int) * 8 < (1 : Int) * 515444194900518311411 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 11375875600518311410 rfl
  have hBridge13 : q11EdgeS002G034082P04AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS002G034082P04AtanIndex]
theorem q11EdgeS002G034082P04AtanRatio_exact : (q11EdgeS002G034082P04AtanReduced - (q11EdgeS002G034082P04AtanIndex : Rat) / 4) / (1 + q11EdgeS002G034082P04AtanReduced * ((q11EdgeS002G034082P04AtanIndex : Rat) / 4)) = q11EdgeS002G034082P04AtanRatio := by
  have hBridge1 : q11EdgeS002G034082P04AtanReduced = N3.frac (63008539912500000000) (515444194900518311411) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS002G034082P04AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS002G034082P04AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS002G034082P04AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS002G034082P04AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (515444194900518311411 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (515444194900518311411 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((63008539912500000000 : Int) * 1 - (0 : Int) * 515444194900518311411) * (515444194900518311411 : Int) = (63008539912500000000 : Int) * 515444194900518311411 * 1 := rfl
  have hBridge16 : (q11EdgeS002G034082P04AtanReduced - ((q11EdgeS002G034082P04AtanIndex : Rat) / (4 : Rat))) = N3.frac (63008539912500000000) (515444194900518311411) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (515444194900518311411 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (63008539912500000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 515444194900518311411 * 1 := rfl
  have hBridge22 : (q11EdgeS002G034082P04AtanReduced * ((q11EdgeS002G034082P04AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS002G034082P04AtanReduced * ((q11EdgeS002G034082P04AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (515444194900518311411 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (515444194900518311411 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (63008539912500000000 : Int) * 1 * (515444194900518311411 : Int) = (63008539912500000000 : Int) * 515444194900518311411 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS002G034082P04AtanReduced - ((q11EdgeS002G034082P04AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS002G034082P04AtanReduced * ((q11EdgeS002G034082P04AtanIndex : Rat) / (4 : Rat))))) = N3.frac (63008539912500000000) (515444194900518311411) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS002G034082P04AtanRatio = N3.frac (63008539912500000000) (515444194900518311411) := rfl
  have hInt35 : (515444194900518311411 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (515444194900518311411 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (63008539912500000000 : Int) * 515444194900518311411 = (63008539912500000000 : Int) * 515444194900518311411 := rfl
  have hBridge38 : ((q11EdgeS002G034082P04AtanReduced - ((q11EdgeS002G034082P04AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS002G034082P04AtanReduced * ((q11EdgeS002G034082P04AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS002G034082P04AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS002G034082P04AtanDown_exact : rdn q11EdgeS002G034082P04AtanRatio = q11EdgeS002G034082P04AtanDown := by
  have hBridge1 : q11EdgeS002G034082P04AtanRatio = N3.frac (63008539912500000000) (515444194900518311411) := rfl
  have hInt2 : 0 < (515444194900518311411 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (134405669844 : Int) * 515444194900518311411 ≤ (63008539912500000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 176487021616756210116 rfl
  have hInt4 : (63008539912500000000 : Int) * 1099511627776 < ((134405669844 : Int)+1) * 515444194900518311411 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 338957173283762101294 rfl
  have hBridge5 : (rdn q11EdgeS002G034082P04AtanRatio) = N3.frac (134405669844) 1099511627776 := root129_rdn_cert (134405669844 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS002G034082P04AtanDown = N3.frac (33601417461) (274877906944) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (134405669844 : Int) * 274877906944 = (33601417461 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS002G034082P04AtanRatio) = q11EdgeS002G034082P04AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS002G034082P04AtanUp_exact : rup q11EdgeS002G034082P04AtanRatio = q11EdgeS002G034082P04AtanUp := by
  have hBridge1 : q11EdgeS002G034082P04AtanRatio = N3.frac (63008539912500000000) (515444194900518311411) := rfl
  have hInt2 : 0 < (515444194900518311411 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((134405669845 : Int)-1) * 515444194900518311411 < (63008539912500000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 176487021616756210115 rfl
  have hInt4 : (63008539912500000000 : Int) * 1099511627776 ≤ (134405669845 : Int) * 515444194900518311411 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 338957173283762101295 rfl
  have hBridge5 : (rup q11EdgeS002G034082P04AtanRatio) = N3.frac (134405669845) 1099511627776 := root129_rup_cert (134405669845 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS002G034082P04AtanUp = N3.frac (134405669845) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (134405669845 : Int) * 1099511627776 = (134405669845 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS002G034082P04AtanRatio) = q11EdgeS002G034082P04AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS002G034082P04AtanH0 : Rat := ((943430153188681522181140626165258022220672868784075152882235928080623106380252894452164250701956086092396858332675157 : Rat) / (385 * 2 ^ 380))
def q11EdgeS002G034082P04AtanH1 : Rat := ((12436825097060012684017933779686399543960190610454980030687661807956813578242943464209207894729 : Rat) / (1155 * 2 ^ 304))
def q11EdgeS002G034082P04AtanH2 : Rat := ((32864207082031799698740019561084001298791506056983876401167514989275237 : Rat) / (385 * 2 ^ 228))
def q11EdgeS002G034082P04AtanH3 : Rat := ((62077955923819596720353880448553895420298738775 : Rat) / (77 * 2 ^ 152))
def q11EdgeS002G034082P04AtanH4 : Rat := ((820975003686561996431807 : Rat) / (99 * 2 ^ 76))
def q11EdgeS002G034082P04AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS002G034082P04AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS002G034082P04AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS002G034082P04AtanP1 : Rat := ((1129055255388395686521 : Rat) / (1 * 2 ^ 76))
def q11EdgeS002G034082P04AtanP2 : Rat := ((1274765769720155406922586645018118901083441 : Rat) / (1 * 2 ^ 152))
def q11EdgeS002G034082P04AtanP3 : Rat := ((1439280991691774867886540583073034871376002669602764157899998761 : Rat) / (1 * 2 ^ 228))
def q11EdgeS002G034082P04AtanP4 : Rat := ((1625027767650220283728981986131141076423703905760085123787737689067361519443644400481 : Rat) / (1 * 2 ^ 304))
def q11EdgeS002G034082P04AtanP5 : Rat := ((1834746141217553988683993489337499315890386140477136284215188090375998220139415300272809534550015457616601 : Rat) / (1 * 2 ^ 380))
def q11EdgeS002G034082P04AtanP6 : Rat := ((2071529773045258916279820879773591587780077816149493298458732557864272670375782499132140832478788230514280856760416723801535121 : Rat) / (1 * 2 ^ 456))
theorem q11EdgeS002G034082P04AtanH6_exact : hsum (-q11EdgeS002G034082P04AtanDown ^ 2) 6 0 = q11EdgeS002G034082P04AtanH6 := by
  have hBridge1 : q11EdgeS002G034082P04AtanDown = N3.frac (33601417461) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (33601417461 : Int) * (33601417461 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (1129055255388395686521 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS002G034082P04AtanDown * q11EdgeS002G034082P04AtanDown) = N3.frac (1129055255388395686521) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G034082P04AtanDown ^ 2) = (q11EdgeS002G034082P04AtanDown * q11EdgeS002G034082P04AtanDown) := pow_two q11EdgeS002G034082P04AtanDown
  have hBridge8 : (q11EdgeS002G034082P04AtanDown ^ 2) = N3.frac (1129055255388395686521) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G034082P04AtanDown ^ 2)) = N3.frac (-1129055255388395686521) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1129055255388395686521) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G034082P04AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS002G034082P04AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS002G034082P04AtanH5_exact : hsum (-q11EdgeS002G034082P04AtanDown ^ 2) 5 1 = q11EdgeS002G034082P04AtanH5 := by
  have hBridge1 : q11EdgeS002G034082P04AtanDown = N3.frac (33601417461) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (33601417461 : Int) * (33601417461 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (1129055255388395686521 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS002G034082P04AtanDown * q11EdgeS002G034082P04AtanDown) = N3.frac (1129055255388395686521) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G034082P04AtanDown ^ 2) = (q11EdgeS002G034082P04AtanDown * q11EdgeS002G034082P04AtanDown) := pow_two q11EdgeS002G034082P04AtanDown
  have hBridge8 : (q11EdgeS002G034082P04AtanDown ^ 2) = N3.frac (1129055255388395686521) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G034082P04AtanDown ^ 2)) = N3.frac (-1129055255388395686521) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1129055255388395686521) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G034082P04AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G034082P04AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-1129055255388395686521 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS002G034082P04AtanDown ^ 2)) * q11EdgeS002G034082P04AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS002G034082P04AtanDown ^ 2)) * q11EdgeS002G034082P04AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS002G034082P04AtanDown ^ 2)) * q11EdgeS002G034082P04AtanH6)) = q11EdgeS002G034082P04AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G034082P04AtanDown ^ 2) 5 0 q11EdgeS002G034082P04AtanH6 q11EdgeS002G034082P04AtanH5 q11EdgeS002G034082P04AtanH6_exact hBridge33
private theorem root158SharedFracBridge_f799bcc8cc3145c6 : q11EdgeS002G034082P04AtanH4 = N3.frac (820975003686561996431807) (((99 * 2 ^ 76 : Nat) : Int)) := by simp only [q11EdgeS002G034082P04AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G034082P04AtanH4_exact : hsum (-q11EdgeS002G034082P04AtanDown ^ 2) 4 2 = q11EdgeS002G034082P04AtanH4 := by
  have hBridge1 : q11EdgeS002G034082P04AtanDown = N3.frac (33601417461) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (33601417461 : Int) * (33601417461 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (1129055255388395686521 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS002G034082P04AtanDown * q11EdgeS002G034082P04AtanDown) = N3.frac (1129055255388395686521) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G034082P04AtanDown ^ 2) = (q11EdgeS002G034082P04AtanDown * q11EdgeS002G034082P04AtanDown) := pow_two q11EdgeS002G034082P04AtanDown
  have hBridge8 : (q11EdgeS002G034082P04AtanDown ^ 2) = N3.frac (1129055255388395686521) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G034082P04AtanDown ^ 2)) = N3.frac (-1129055255388395686521) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1129055255388395686521) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G034082P04AtanH4 = N3.frac (820975003686561996431807) (((99 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_f799bcc8cc3145c6
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G034082P04AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-1129055255388395686521 : Int) * (1 : Int) * (((11 * 2 ^ 76 : Nat) : Int) : Int) = (-1129055255388395686521 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS002G034082P04AtanDown ^ 2)) * q11EdgeS002G034082P04AtanH5) = N3.frac (-1129055255388395686521) (((11 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 76 : Nat) : Int) + (-1129055255388395686521 : Int) * 9) * (((99 * 2 ^ 76 : Nat) : Int) : Int) = (820975003686561996431807 : Int) * 9 * ((11 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS002G034082P04AtanDown ^ 2)) * q11EdgeS002G034082P04AtanH5)) = N3.frac (820975003686561996431807) (((99 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (820975003686561996431807 : Int) * ((99 * 2 ^ 76 : Nat) : Int) = (820975003686561996431807 : Int) * ((99 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS002G034082P04AtanDown ^ 2)) * q11EdgeS002G034082P04AtanH5)) = q11EdgeS002G034082P04AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G034082P04AtanDown ^ 2) 4 1 q11EdgeS002G034082P04AtanH5 q11EdgeS002G034082P04AtanH4 q11EdgeS002G034082P04AtanH5_exact hBridge33
private theorem root158SharedFracBridge_bd882d4940f225f6 : q11EdgeS002G034082P04AtanH3 = N3.frac (62077955923819596720353880448553895420298738775) (((77 * 2 ^ 152 : Nat) : Int)) := by simp only [q11EdgeS002G034082P04AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G034082P04AtanH3_exact : hsum (-q11EdgeS002G034082P04AtanDown ^ 2) 3 3 = q11EdgeS002G034082P04AtanH3 := by
  have hBridge1 : q11EdgeS002G034082P04AtanDown = N3.frac (33601417461) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (33601417461 : Int) * (33601417461 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (1129055255388395686521 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS002G034082P04AtanDown * q11EdgeS002G034082P04AtanDown) = N3.frac (1129055255388395686521) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G034082P04AtanDown ^ 2) = (q11EdgeS002G034082P04AtanDown * q11EdgeS002G034082P04AtanDown) := pow_two q11EdgeS002G034082P04AtanDown
  have hBridge8 : (q11EdgeS002G034082P04AtanDown ^ 2) = N3.frac (1129055255388395686521) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G034082P04AtanDown ^ 2)) = N3.frac (-1129055255388395686521) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1129055255388395686521) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G034082P04AtanH3 = N3.frac (62077955923819596720353880448553895420298738775) (((77 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_bd882d4940f225f6
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G034082P04AtanH4 = N3.frac (820975003686561996431807) (((99 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_f799bcc8cc3145c6
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((11 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-1129055255388395686521 : Int) * (820975003686561996431807 : Int) * (((11 * 2 ^ 152 : Nat) : Int) : Int) = (-102991793606091149458671743889127225791730383 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((99 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G034082P04AtanDown ^ 2)) * q11EdgeS002G034082P04AtanH4) = N3.frac (-102991793606091149458671743889127225791730383) (((11 * 2 ^ 152 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((77 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 152 : Nat) : Int) + (-102991793606091149458671743889127225791730383 : Int) * 7) * (((77 * 2 ^ 152 : Nat) : Int) : Int) = (62077955923819596720353880448553895420298738775 : Int) * 7 * ((11 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS002G034082P04AtanDown ^ 2)) * q11EdgeS002G034082P04AtanH4)) = N3.frac (62077955923819596720353880448553895420298738775) (((77 * 2 ^ 152 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((77 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt31 : (((77 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt32 : (62077955923819596720353880448553895420298738775 : Int) * ((77 * 2 ^ 152 : Nat) : Int) = (62077955923819596720353880448553895420298738775 : Int) * ((77 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS002G034082P04AtanDown ^ 2)) * q11EdgeS002G034082P04AtanH4)) = q11EdgeS002G034082P04AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G034082P04AtanDown ^ 2) 3 2 q11EdgeS002G034082P04AtanH4 q11EdgeS002G034082P04AtanH3 q11EdgeS002G034082P04AtanH4_exact hBridge33
private theorem root158SharedFracBridge_6e470d9daa4e0b19 : q11EdgeS002G034082P04AtanH2 = N3.frac (32864207082031799698740019561084001298791506056983876401167514989275237) (((385 * 2 ^ 228 : Nat) : Int)) := by simp only [q11EdgeS002G034082P04AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G034082P04AtanH2_exact : hsum (-q11EdgeS002G034082P04AtanDown ^ 2) 2 4 = q11EdgeS002G034082P04AtanH2 := by
  have hBridge1 : q11EdgeS002G034082P04AtanDown = N3.frac (33601417461) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (33601417461 : Int) * (33601417461 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (1129055255388395686521 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS002G034082P04AtanDown * q11EdgeS002G034082P04AtanDown) = N3.frac (1129055255388395686521) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G034082P04AtanDown ^ 2) = (q11EdgeS002G034082P04AtanDown * q11EdgeS002G034082P04AtanDown) := pow_two q11EdgeS002G034082P04AtanDown
  have hBridge8 : (q11EdgeS002G034082P04AtanDown ^ 2) = N3.frac (1129055255388395686521) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G034082P04AtanDown ^ 2)) = N3.frac (-1129055255388395686521) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1129055255388395686521) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G034082P04AtanH2 = N3.frac (32864207082031799698740019561084001298791506056983876401167514989275237) (((385 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_6e470d9daa4e0b19
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G034082P04AtanH3 = N3.frac (62077955923819596720353880448553895420298738775) (((77 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_bd882d4940f225f6
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((77 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt22 : (((77 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt23 : (-1129055255388395686521 : Int) * (62077955923819596720353880448553895420298738775 : Int) * (((77 * 2 ^ 228 : Nat) : Int) : Int) = (-70089442379557705657948605224836738225891174317221779110426567551775 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((77 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G034082P04AtanDown ^ 2)) * q11EdgeS002G034082P04AtanH3) = N3.frac (-70089442379557705657948605224836738225891174317221779110426567551775) (((77 * 2 ^ 228 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((77 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt27 : (((385 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((77 * 2 ^ 228 : Nat) : Int) + (-70089442379557705657948605224836738225891174317221779110426567551775 : Int) * 5) * (((385 * 2 ^ 228 : Nat) : Int) : Int) = (32864207082031799698740019561084001298791506056983876401167514989275237 : Int) * 5 * ((77 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS002G034082P04AtanDown ^ 2)) * q11EdgeS002G034082P04AtanH3)) = N3.frac (32864207082031799698740019561084001298791506056983876401167514989275237) (((385 * 2 ^ 228 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (32864207082031799698740019561084001298791506056983876401167514989275237 : Int) * ((385 * 2 ^ 228 : Nat) : Int) = (32864207082031799698740019561084001298791506056983876401167514989275237 : Int) * ((385 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS002G034082P04AtanDown ^ 2)) * q11EdgeS002G034082P04AtanH3)) = q11EdgeS002G034082P04AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G034082P04AtanDown ^ 2) 2 3 q11EdgeS002G034082P04AtanH3 q11EdgeS002G034082P04AtanH2 q11EdgeS002G034082P04AtanH3_exact hBridge33
private theorem root158SharedFracBridge_6d89869c4f451df8 : q11EdgeS002G034082P04AtanH1 = N3.frac (12436825097060012684017933779686399543960190610454980030687661807956813578242943464209207894729) (((1155 * 2 ^ 304 : Nat) : Int)) := by simp only [q11EdgeS002G034082P04AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G034082P04AtanH1_exact : hsum (-q11EdgeS002G034082P04AtanDown ^ 2) 1 5 = q11EdgeS002G034082P04AtanH1 := by
  have hBridge1 : q11EdgeS002G034082P04AtanDown = N3.frac (33601417461) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (33601417461 : Int) * (33601417461 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (1129055255388395686521 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS002G034082P04AtanDown * q11EdgeS002G034082P04AtanDown) = N3.frac (1129055255388395686521) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G034082P04AtanDown ^ 2) = (q11EdgeS002G034082P04AtanDown * q11EdgeS002G034082P04AtanDown) := pow_two q11EdgeS002G034082P04AtanDown
  have hBridge8 : (q11EdgeS002G034082P04AtanDown ^ 2) = N3.frac (1129055255388395686521) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G034082P04AtanDown ^ 2)) = N3.frac (-1129055255388395686521) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1129055255388395686521) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G034082P04AtanH1 = N3.frac (12436825097060012684017933779686399543960190610454980030687661807956813578242943464209207894729) (((1155 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_6d89869c4f451df8
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G034082P04AtanH2 = N3.frac (32864207082031799698740019561084001298791506056983876401167514989275237) (((385 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_6e470d9daa4e0b19
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((385 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt22 : (((385 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt23 : (-1129055255388395686521 : Int) * (32864207082031799698740019561084001298791506056983876401167514989275237 : Int) * (((385 * 2 ^ 304 : Nat) : Int) : Int) = (-37105505720140535798563886971789976038951564842395757743654453355391742766403548626839980477 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((385 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G034082P04AtanDown ^ 2)) * q11EdgeS002G034082P04AtanH2) = N3.frac (-37105505720140535798563886971789976038951564842395757743654453355391742766403548626839980477) (((385 * 2 ^ 304 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((385 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt27 : (((1155 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt28 : ((1 : Int) * ((385 * 2 ^ 304 : Nat) : Int) + (-37105505720140535798563886971789976038951564842395757743654453355391742766403548626839980477 : Int) * 3) * (((1155 * 2 ^ 304 : Nat) : Int) : Int) = (12436825097060012684017933779686399543960190610454980030687661807956813578242943464209207894729 : Int) * 3 * ((385 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS002G034082P04AtanDown ^ 2)) * q11EdgeS002G034082P04AtanH2)) = N3.frac (12436825097060012684017933779686399543960190610454980030687661807956813578242943464209207894729) (((1155 * 2 ^ 304 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((1155 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt31 : (((1155 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt32 : (12436825097060012684017933779686399543960190610454980030687661807956813578242943464209207894729 : Int) * ((1155 * 2 ^ 304 : Nat) : Int) = (12436825097060012684017933779686399543960190610454980030687661807956813578242943464209207894729 : Int) * ((1155 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS002G034082P04AtanDown ^ 2)) * q11EdgeS002G034082P04AtanH2)) = q11EdgeS002G034082P04AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G034082P04AtanDown ^ 2) 1 4 q11EdgeS002G034082P04AtanH2 q11EdgeS002G034082P04AtanH1 q11EdgeS002G034082P04AtanH2_exact hBridge33
private theorem root158SharedFracBridge_3f05a4d88b55ab7c : q11EdgeS002G034082P04AtanH0 = N3.frac (943430153188681522181140626165258022220672868784075152882235928080623106380252894452164250701956086092396858332675157) (((385 * 2 ^ 380 : Nat) : Int)) := by simp only [q11EdgeS002G034082P04AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G034082P04AtanH0_exact : hsum (-q11EdgeS002G034082P04AtanDown ^ 2) 0 6 = q11EdgeS002G034082P04AtanH0 := by
  have hBridge1 : q11EdgeS002G034082P04AtanDown = N3.frac (33601417461) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (33601417461 : Int) * (33601417461 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (1129055255388395686521 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS002G034082P04AtanDown * q11EdgeS002G034082P04AtanDown) = N3.frac (1129055255388395686521) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G034082P04AtanDown ^ 2) = (q11EdgeS002G034082P04AtanDown * q11EdgeS002G034082P04AtanDown) := pow_two q11EdgeS002G034082P04AtanDown
  have hBridge8 : (q11EdgeS002G034082P04AtanDown ^ 2) = N3.frac (1129055255388395686521) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G034082P04AtanDown ^ 2)) = N3.frac (-1129055255388395686521) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1129055255388395686521) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G034082P04AtanH0 = N3.frac (943430153188681522181140626165258022220672868784075152882235928080623106380252894452164250701956086092396858332675157) (((385 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_3f05a4d88b55ab7c
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G034082P04AtanH1 = N3.frac (12436825097060012684017933779686399543960190610454980030687661807956813578242943464209207894729) (((1155 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_6d89869c4f451df8
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((1155 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt22 : (((385 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt23 : (-1129055255388395686521 : Int) * (12436825097060012684017933779686399543960190610454980030687661807956813578242943464209207894729 : Int) * (((385 * 2 ^ 380 : Nat) : Int) : Int) = (-4680620912060633864323776244447684964058357411499657565269881959039573746398735884991531056212196514512627684082603 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((1155 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G034082P04AtanDown ^ 2)) * q11EdgeS002G034082P04AtanH1) = N3.frac (-4680620912060633864323776244447684964058357411499657565269881959039573746398735884991531056212196514512627684082603) (((385 * 2 ^ 380 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((385 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt27 : (((385 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((385 * 2 ^ 380 : Nat) : Int) + (-4680620912060633864323776244447684964058357411499657565269881959039573746398735884991531056212196514512627684082603 : Int) * 1) * (((385 * 2 ^ 380 : Nat) : Int) : Int) = (943430153188681522181140626165258022220672868784075152882235928080623106380252894452164250701956086092396858332675157 : Int) * 1 * ((385 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS002G034082P04AtanDown ^ 2)) * q11EdgeS002G034082P04AtanH1)) = N3.frac (943430153188681522181140626165258022220672868784075152882235928080623106380252894452164250701956086092396858332675157) (((385 * 2 ^ 380 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (943430153188681522181140626165258022220672868784075152882235928080623106380252894452164250701956086092396858332675157 : Int) * ((385 * 2 ^ 380 : Nat) : Int) = (943430153188681522181140626165258022220672868784075152882235928080623106380252894452164250701956086092396858332675157 : Int) * ((385 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS002G034082P04AtanDown ^ 2)) * q11EdgeS002G034082P04AtanH1)) = q11EdgeS002G034082P04AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G034082P04AtanDown ^ 2) 0 5 q11EdgeS002G034082P04AtanH1 q11EdgeS002G034082P04AtanH0 q11EdgeS002G034082P04AtanH1_exact hBridge33
theorem q11EdgeS002G034082P04AtanP0_exact : (q11EdgeS002G034082P04AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS002G034082P04AtanP0 := by
  have hBridge1 : q11EdgeS002G034082P04AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS002G034082P04AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_891f8adb724fe7b5 : q11EdgeS002G034082P04AtanP1 = N3.frac (1129055255388395686521) (((1 * 2 ^ 76 : Nat) : Int)) := by simp only [q11EdgeS002G034082P04AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G034082P04AtanP1_exact : (q11EdgeS002G034082P04AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS002G034082P04AtanP1 := by
  have hBridge1 : q11EdgeS002G034082P04AtanP1 = N3.frac (1129055255388395686521) (((1 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_891f8adb724fe7b5
  have hBridge2 : q11EdgeS002G034082P04AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS002G034082P04AtanDown = N3.frac (33601417461) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (33601417461 : Int) * (33601417461 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (1129055255388395686521 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS002G034082P04AtanDown * q11EdgeS002G034082P04AtanDown) = N3.frac (1129055255388395686521) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G034082P04AtanDown ^ 2) = (q11EdgeS002G034082P04AtanDown * q11EdgeS002G034082P04AtanDown) := pow_two q11EdgeS002G034082P04AtanDown
  have hBridge10 : (q11EdgeS002G034082P04AtanDown ^ 2) = N3.frac (1129055255388395686521) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (1129055255388395686521 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (1129055255388395686521 : Int) * 1 * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G034082P04AtanP0 * (q11EdgeS002G034082P04AtanDown ^ 2)) = N3.frac (1129055255388395686521) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1129055255388395686521 : Int) * ((1 * 2 ^ 76 : Nat) : Int) = (1129055255388395686521 : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G034082P04AtanP0 * (q11EdgeS002G034082P04AtanDown ^ 2)) = q11EdgeS002G034082P04AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G034082P04AtanDown ^ 2) 0 q11EdgeS002G034082P04AtanP0 q11EdgeS002G034082P04AtanP1 q11EdgeS002G034082P04AtanP0_exact hBridge19
private theorem root158SharedFracBridge_891627ce525b0e9f : q11EdgeS002G034082P04AtanP2 = N3.frac (1274765769720155406922586645018118901083441) (((1 * 2 ^ 152 : Nat) : Int)) := by simp only [q11EdgeS002G034082P04AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G034082P04AtanP2_exact : (q11EdgeS002G034082P04AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS002G034082P04AtanP2 := by
  have hBridge1 : q11EdgeS002G034082P04AtanP2 = N3.frac (1274765769720155406922586645018118901083441) (((1 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_891627ce525b0e9f
  have hBridge2 : q11EdgeS002G034082P04AtanP1 = N3.frac (1129055255388395686521) (((1 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_891f8adb724fe7b5
  have hBridge3 : q11EdgeS002G034082P04AtanDown = N3.frac (33601417461) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (33601417461 : Int) * (33601417461 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (1129055255388395686521 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS002G034082P04AtanDown * q11EdgeS002G034082P04AtanDown) = N3.frac (1129055255388395686521) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G034082P04AtanDown ^ 2) = (q11EdgeS002G034082P04AtanDown * q11EdgeS002G034082P04AtanDown) := pow_two q11EdgeS002G034082P04AtanDown
  have hBridge10 : (q11EdgeS002G034082P04AtanDown ^ 2) = N3.frac (1129055255388395686521) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1129055255388395686521 : Int) * (1129055255388395686521 : Int) * (((1 * 2 ^ 152 : Nat) : Int) : Int) = (1274765769720155406922586645018118901083441 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G034082P04AtanP1 * (q11EdgeS002G034082P04AtanDown ^ 2)) = N3.frac (1274765769720155406922586645018118901083441) (((1 * 2 ^ 152 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1274765769720155406922586645018118901083441 : Int) * ((1 * 2 ^ 152 : Nat) : Int) = (1274765769720155406922586645018118901083441 : Int) * ((1 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G034082P04AtanP1 * (q11EdgeS002G034082P04AtanDown ^ 2)) = q11EdgeS002G034082P04AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G034082P04AtanDown ^ 2) 1 q11EdgeS002G034082P04AtanP1 q11EdgeS002G034082P04AtanP2 q11EdgeS002G034082P04AtanP1_exact hBridge19
private theorem root158SharedFracBridge_a666ac6226d28157 : q11EdgeS002G034082P04AtanP3 = N3.frac (1439280991691774867886540583073034871376002669602764157899998761) (((1 * 2 ^ 228 : Nat) : Int)) := by simp only [q11EdgeS002G034082P04AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G034082P04AtanP3_exact : (q11EdgeS002G034082P04AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS002G034082P04AtanP3 := by
  have hBridge1 : q11EdgeS002G034082P04AtanP3 = N3.frac (1439280991691774867886540583073034871376002669602764157899998761) (((1 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_a666ac6226d28157
  have hBridge2 : q11EdgeS002G034082P04AtanP2 = N3.frac (1274765769720155406922586645018118901083441) (((1 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_891627ce525b0e9f
  have hBridge3 : q11EdgeS002G034082P04AtanDown = N3.frac (33601417461) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (33601417461 : Int) * (33601417461 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (1129055255388395686521 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS002G034082P04AtanDown * q11EdgeS002G034082P04AtanDown) = N3.frac (1129055255388395686521) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G034082P04AtanDown ^ 2) = (q11EdgeS002G034082P04AtanDown * q11EdgeS002G034082P04AtanDown) := pow_two q11EdgeS002G034082P04AtanDown
  have hBridge10 : (q11EdgeS002G034082P04AtanDown ^ 2) = N3.frac (1129055255388395686521) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1274765769720155406922586645018118901083441 : Int) * (1129055255388395686521 : Int) * (((1 * 2 ^ 228 : Nat) : Int) : Int) = (1439280991691774867886540583073034871376002669602764157899998761 : Int) * ((1 * 2 ^ 152 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G034082P04AtanP2 * (q11EdgeS002G034082P04AtanDown ^ 2)) = N3.frac (1439280991691774867886540583073034871376002669602764157899998761) (((1 * 2 ^ 228 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1439280991691774867886540583073034871376002669602764157899998761 : Int) * ((1 * 2 ^ 228 : Nat) : Int) = (1439280991691774867886540583073034871376002669602764157899998761 : Int) * ((1 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G034082P04AtanP2 * (q11EdgeS002G034082P04AtanDown ^ 2)) = q11EdgeS002G034082P04AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G034082P04AtanDown ^ 2) 2 q11EdgeS002G034082P04AtanP2 q11EdgeS002G034082P04AtanP3 q11EdgeS002G034082P04AtanP2_exact hBridge19
private theorem root158SharedFracBridge_699af0e8219ad41d : q11EdgeS002G034082P04AtanP4 = N3.frac (1625027767650220283728981986131141076423703905760085123787737689067361519443644400481) (((1 * 2 ^ 304 : Nat) : Int)) := by simp only [q11EdgeS002G034082P04AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G034082P04AtanP4_exact : (q11EdgeS002G034082P04AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS002G034082P04AtanP4 := by
  have hBridge1 : q11EdgeS002G034082P04AtanP4 = N3.frac (1625027767650220283728981986131141076423703905760085123787737689067361519443644400481) (((1 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_699af0e8219ad41d
  have hBridge2 : q11EdgeS002G034082P04AtanP3 = N3.frac (1439280991691774867886540583073034871376002669602764157899998761) (((1 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_a666ac6226d28157
  have hBridge3 : q11EdgeS002G034082P04AtanDown = N3.frac (33601417461) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (33601417461 : Int) * (33601417461 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (1129055255388395686521 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS002G034082P04AtanDown * q11EdgeS002G034082P04AtanDown) = N3.frac (1129055255388395686521) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G034082P04AtanDown ^ 2) = (q11EdgeS002G034082P04AtanDown * q11EdgeS002G034082P04AtanDown) := pow_two q11EdgeS002G034082P04AtanDown
  have hBridge10 : (q11EdgeS002G034082P04AtanDown ^ 2) = N3.frac (1129055255388395686521) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1439280991691774867886540583073034871376002669602764157899998761 : Int) * (1129055255388395686521 : Int) * (((1 * 2 ^ 304 : Nat) : Int) : Int) = (1625027767650220283728981986131141076423703905760085123787737689067361519443644400481 : Int) * ((1 * 2 ^ 228 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G034082P04AtanP3 * (q11EdgeS002G034082P04AtanDown ^ 2)) = N3.frac (1625027767650220283728981986131141076423703905760085123787737689067361519443644400481) (((1 * 2 ^ 304 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1625027767650220283728981986131141076423703905760085123787737689067361519443644400481 : Int) * ((1 * 2 ^ 304 : Nat) : Int) = (1625027767650220283728981986131141076423703905760085123787737689067361519443644400481 : Int) * ((1 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G034082P04AtanP3 * (q11EdgeS002G034082P04AtanDown ^ 2)) = q11EdgeS002G034082P04AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G034082P04AtanDown ^ 2) 3 q11EdgeS002G034082P04AtanP3 q11EdgeS002G034082P04AtanP4 q11EdgeS002G034082P04AtanP3_exact hBridge19
private theorem root158SharedFracBridge_003e23f2b027f075 : q11EdgeS002G034082P04AtanP5 = N3.frac (1834746141217553988683993489337499315890386140477136284215188090375998220139415300272809534550015457616601) (((1 * 2 ^ 380 : Nat) : Int)) := by simp only [q11EdgeS002G034082P04AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G034082P04AtanP5_exact : (q11EdgeS002G034082P04AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS002G034082P04AtanP5 := by
  have hBridge1 : q11EdgeS002G034082P04AtanP5 = N3.frac (1834746141217553988683993489337499315890386140477136284215188090375998220139415300272809534550015457616601) (((1 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_003e23f2b027f075
  have hBridge2 : q11EdgeS002G034082P04AtanP4 = N3.frac (1625027767650220283728981986131141076423703905760085123787737689067361519443644400481) (((1 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_699af0e8219ad41d
  have hBridge3 : q11EdgeS002G034082P04AtanDown = N3.frac (33601417461) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (33601417461 : Int) * (33601417461 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (1129055255388395686521 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS002G034082P04AtanDown * q11EdgeS002G034082P04AtanDown) = N3.frac (1129055255388395686521) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G034082P04AtanDown ^ 2) = (q11EdgeS002G034082P04AtanDown * q11EdgeS002G034082P04AtanDown) := pow_two q11EdgeS002G034082P04AtanDown
  have hBridge10 : (q11EdgeS002G034082P04AtanDown ^ 2) = N3.frac (1129055255388395686521) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1625027767650220283728981986131141076423703905760085123787737689067361519443644400481 : Int) * (1129055255388395686521 : Int) * (((1 * 2 ^ 380 : Nat) : Int) : Int) = (1834746141217553988683993489337499315890386140477136284215188090375998220139415300272809534550015457616601 : Int) * ((1 * 2 ^ 304 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G034082P04AtanP4 * (q11EdgeS002G034082P04AtanDown ^ 2)) = N3.frac (1834746141217553988683993489337499315890386140477136284215188090375998220139415300272809534550015457616601) (((1 * 2 ^ 380 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1834746141217553988683993489337499315890386140477136284215188090375998220139415300272809534550015457616601 : Int) * ((1 * 2 ^ 380 : Nat) : Int) = (1834746141217553988683993489337499315890386140477136284215188090375998220139415300272809534550015457616601 : Int) * ((1 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G034082P04AtanP4 * (q11EdgeS002G034082P04AtanDown ^ 2)) = q11EdgeS002G034082P04AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G034082P04AtanDown ^ 2) 4 q11EdgeS002G034082P04AtanP4 q11EdgeS002G034082P04AtanP5 q11EdgeS002G034082P04AtanP4_exact hBridge19
private theorem root158SharedFracBridge_c2e45534f0a8b5ad : q11EdgeS002G034082P04AtanP6 = N3.frac (2071529773045258916279820879773591587780077816149493298458732557864272670375782499132140832478788230514280856760416723801535121) (((1 * 2 ^ 456 : Nat) : Int)) := by simp only [q11EdgeS002G034082P04AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G034082P04AtanP6_exact : (q11EdgeS002G034082P04AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS002G034082P04AtanP6 := by
  have hBridge1 : q11EdgeS002G034082P04AtanP6 = N3.frac (2071529773045258916279820879773591587780077816149493298458732557864272670375782499132140832478788230514280856760416723801535121) (((1 * 2 ^ 456 : Nat) : Int)) := root158SharedFracBridge_c2e45534f0a8b5ad
  have hBridge2 : q11EdgeS002G034082P04AtanP5 = N3.frac (1834746141217553988683993489337499315890386140477136284215188090375998220139415300272809534550015457616601) (((1 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_003e23f2b027f075
  have hBridge3 : q11EdgeS002G034082P04AtanDown = N3.frac (33601417461) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (33601417461 : Int) * (33601417461 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (1129055255388395686521 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS002G034082P04AtanDown * q11EdgeS002G034082P04AtanDown) = N3.frac (1129055255388395686521) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G034082P04AtanDown ^ 2) = (q11EdgeS002G034082P04AtanDown * q11EdgeS002G034082P04AtanDown) := pow_two q11EdgeS002G034082P04AtanDown
  have hBridge10 : (q11EdgeS002G034082P04AtanDown ^ 2) = N3.frac (1129055255388395686521) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1834746141217553988683993489337499315890386140477136284215188090375998220139415300272809534550015457616601 : Int) * (1129055255388395686521 : Int) * (((1 * 2 ^ 456 : Nat) : Int) : Int) = (2071529773045258916279820879773591587780077816149493298458732557864272670375782499132140832478788230514280856760416723801535121 : Int) * ((1 * 2 ^ 380 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G034082P04AtanP5 * (q11EdgeS002G034082P04AtanDown ^ 2)) = N3.frac (2071529773045258916279820879773591587780077816149493298458732557864272670375782499132140832478788230514280856760416723801535121) (((1 * 2 ^ 456 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (2071529773045258916279820879773591587780077816149493298458732557864272670375782499132140832478788230514280856760416723801535121 : Int) * ((1 * 2 ^ 456 : Nat) : Int) = (2071529773045258916279820879773591587780077816149493298458732557864272670375782499132140832478788230514280856760416723801535121 : Int) * ((1 * 2 ^ 456 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G034082P04AtanP5 * (q11EdgeS002G034082P04AtanDown ^ 2)) = q11EdgeS002G034082P04AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G034082P04AtanDown ^ 2) 5 q11EdgeS002G034082P04AtanP5 q11EdgeS002G034082P04AtanP6 q11EdgeS002G034082P04AtanP5_exact hBridge19
def q11EdgeS002G034082P04AtanSeries : QI := ⟨((31137975585325343632832211385274311127331705456359606500406862436103602029555239867798494235417601006179624174443309786991671931850723082417371028177851 : Rat) / (5005 * 2 ^ 494)), ((31137975585611761492247558118626488576537505160224088391201042492739921950386249563289288893150811762966625069449644602251050893891914499726346968579141 : Rat) / (5005 * 2 ^ 494))⟩
def q11EdgeS002G034082P04AtanShifted : QI := ⟨((31137975585325343632832211385274311127331705456359606500406862436103602029555239867798494235417601006179624174443309786991671931850723082417371028177851 : Rat) / (5005 * 2 ^ 494)), ((31137975585611761492247558118626488576537505160224088391201042492739921950386249563289288893150811762966625069449644602251050893891914499726346968579141 : Rat) / (5005 * 2 ^ 494))⟩
def q11EdgeS002G034082P04AtanPositive : QI := ⟨((7075675853334949900050795502209833169950668188168942619215979271163807196697411827830189766968091525614195142188851556950333609836484928999631334208268729363376869007 : Rat) / (95462799072265625 * 2 ^ 494)), ((7075675853340412887200897995644125339475770342546175859163253297684939240085898924556493048260396658113628269634090737190160406141941222071372236283661733173174497649 : Rat) / (95462799072265625 * 2 ^ 494))⟩
def q11EdgeS002G034082P04AtanValue : QI := ⟨((398341672123 : Rat) / 274877906944), ((796683344247 : Rat) / 549755813888)⟩
private theorem root158SharedFracBridge_23d0c51a3ac3c3fa : q11EdgeS002G034082P04AtanSeries.lo = N3.frac (31137975585325343632832211385274311127331705456359606500406862436103602029555239867798494235417601006179624174443309786991671931850723082417371028177851) (((5005 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS002G034082P04AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_cd6b5dee739253c0 : q11EdgeS002G034082P04AtanSeries.hi = N3.frac (31137975585611761492247558118626488576537505160224088391201042492739921950386249563289288893150811762966625069449644602251050893891914499726346968579141) (((5005 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS002G034082P04AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G034082P04AtanSeries_exact : atser q11EdgeS002G034082P04AtanRatio = q11EdgeS002G034082P04AtanSeries := by
  refine q11Atser082_exact q11EdgeS002G034082P04AtanRatio q11EdgeS002G034082P04AtanDown q11EdgeS002G034082P04AtanUp q11EdgeS002G034082P04AtanH0 q11EdgeS002G034082P04AtanP6 q11EdgeS002G034082P04AtanSeries
    q11EdgeS002G034082P04AtanDown_exact q11EdgeS002G034082P04AtanUp_exact q11EdgeS002G034082P04AtanH0_exact q11EdgeS002G034082P04AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G034082P04AtanDown = N3.frac (33601417461) (274877906944) := rfl
  have hBridge5 : q11EdgeS002G034082P04AtanUp = N3.frac (134405669845) (1099511627776) := rfl
  have hBridge6 : q11EdgeS002G034082P04AtanH0 = N3.frac (943430153188681522181140626165258022220672868784075152882235928080623106380252894452164250701956086092396858332675157) (((385 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_3f05a4d88b55ab7c
  have hBridge7 : q11EdgeS002G034082P04AtanP6 = N3.frac (2071529773045258916279820879773591587780077816149493298458732557864272670375782499132140832478788230514280856760416723801535121) (((1 * 2 ^ 456 : Nat) : Int)) := root158SharedFracBridge_c2e45534f0a8b5ad
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (274877906944 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 274877906943 rfl
  have hInt10 : (0 : Int) * 274877906944 ≤ (33601417461 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 33601417461 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS002G034082P04AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((385 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt14 : (((385 * 2 ^ 418 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 418 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt15 : (33601417461 : Int) * (943430153188681522181140626165258022220672868784075152882235928080623106380252894452164250701956086092396858332675157 : Int) * (((385 * 2 ^ 418 : Nat) : Int) : Int) = (31700590422588068126985437440925774379416043328330184680793406790529789462485490113240741882776688738080283054921094367260716377 : Int) * 274877906944 * ((385 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS002G034082P04AtanDown * q11EdgeS002G034082P04AtanH0) = N3.frac (31700590422588068126985437440925774379416043328330184680793406790529789462485490113240741882776688738080283054921094367260716377) (((385 * 2 ^ 418 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (33601417461 : Int) * (2071529773045258916279820879773591587780077816149493298458732557864272670375782499132140832478788230514280856760416723801535121 : Int) * (((1 * 2 ^ 494 : Nat) : Int) : Int) = (69606336686984330092750710471576742104316220959504331905133740557749764574429915497876934314763830760923849790207506396781316513374147781 : Int) * 274877906944 * ((1 * 2 ^ 456 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS002G034082P04AtanDown * q11EdgeS002G034082P04AtanP6) = N3.frac (69606336686984330092750710471576742104316220959504331905133740557749764574429915497876934314763830760923849790207506396781316513374147781) (((1 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (69606336686984330092750710471576742104316220959504331905133740557749764574429915497876934314763830760923849790207506396781316513374147781 : Int) * 1 * (((13 * 2 ^ 494 : Nat) : Int) : Int) = (69606336686984330092750710471576742104316220959504331905133740557749764574429915497876934314763830760923849790207506396781316513374147781 : Int) * ((1 * 2 ^ 494 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS002G034082P04AtanDown * q11EdgeS002G034082P04AtanP6) / (13 : Rat)) = N3.frac (69606336686984330092750710471576742104316220959504331905133740557749764574429915497876934314763830760923849790207506396781316513374147781) (((13 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((385 * 2 ^ 418 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 418 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt30 : (((13 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((5005 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt32 : ((31700590422588068126985437440925774379416043328330184680793406790529789462485490113240741882776688738080283054921094367260716377 : Int) * ((13 * 2 ^ 494 : Nat) : Int) - (69606336686984330092750710471576742104316220959504331905133740557749764574429915497876934314763830760923849790207506396781316513374147781 : Int) * ((385 * 2 ^ 418 : Nat) : Int)) * (((5005 * 2 ^ 494 : Nat) : Int) : Int) = (31137975585325343632832211385274311127331705456359606500406862436103602029555239867798494235417601006179624174443309786991671931850723082417371028177851 : Int) * ((385 * 2 ^ 418 : Nat) : Int) * ((13 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS002G034082P04AtanDown * q11EdgeS002G034082P04AtanH0) - ((q11EdgeS002G034082P04AtanDown * q11EdgeS002G034082P04AtanP6) / (13 : Rat))) = N3.frac (31137975585325343632832211385274311127331705456359606500406862436103602029555239867798494235417601006179624174443309786991671931850723082417371028177851) (((5005 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((385 * 2 ^ 418 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 418 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt35 : (((13 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((5005 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt37 : ((31700590422588068126985437440925774379416043328330184680793406790529789462485490113240741882776688738080283054921094367260716377 : Int) * ((13 * 2 ^ 494 : Nat) : Int) + (69606336686984330092750710471576742104316220959504331905133740557749764574429915497876934314763830760923849790207506396781316513374147781 : Int) * ((385 * 2 ^ 418 : Nat) : Int)) * (((5005 * 2 ^ 494 : Nat) : Int) : Int) = (31137975585378940512081189319445729174394819547779929990545680771670555009784707186520805270350966245601992324129221151330131711776244696132669121969221 : Int) * ((385 * 2 ^ 418 : Nat) : Int) * ((13 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS002G034082P04AtanDown * q11EdgeS002G034082P04AtanH0) + ((q11EdgeS002G034082P04AtanDown * q11EdgeS002G034082P04AtanP6) / (13 : Rat))) = N3.frac (31137975585378940512081189319445729174394819547779929990545680771670555009784707186520805270350966245601992324129221151330131711776244696132669121969221) (((5005 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((134405669845 : Int) * 274877906944 - (33601417461 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 274877906944 := rfl
  have hBridge43 : (q11EdgeS002G034082P04AtanUp - q11EdgeS002G034082P04AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((5005 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((5005 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt47 : ((31137975585378940512081189319445729174394819547779929990545680771670555009784707186520805270350966245601992324129221151330131711776244696132669121969221 : Int) * 1099511627776 + (1 : Int) * ((5005 * 2 ^ 494 : Nat) : Int)) * (((5005 * 2 ^ 494 : Nat) : Int) : Int) = (31137975585611761492247558118626488576537505160224088391201042492739921950386249563289288893150811762966625069449644602251050893891914499726346968579141 : Int) * ((5005 * 2 ^ 494 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS002G034082P04AtanDown * q11EdgeS002G034082P04AtanH0) + ((q11EdgeS002G034082P04AtanDown * q11EdgeS002G034082P04AtanP6) / (13 : Rat))) + (q11EdgeS002G034082P04AtanUp - q11EdgeS002G034082P04AtanDown)) = N3.frac (31137975585611761492247558118626488576537505160224088391201042492739921950386249563289288893150811762966625069449644602251050893891914499726346968579141) (((5005 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS002G034082P04AtanSeries.lo = N3.frac (31137975585325343632832211385274311127331705456359606500406862436103602029555239867798494235417601006179624174443309786991671931850723082417371028177851) (((5005 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_23d0c51a3ac3c3fa
  have hBridge52 : q11EdgeS002G034082P04AtanSeries.hi = N3.frac (31137975585611761492247558118626488576537505160224088391201042492739921950386249563289288893150811762966625069449644602251050893891914499726346968579141) (((5005 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_cd6b5dee739253c0
  have hInt53 : (((5005 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt54 : (((5005 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt55 : (31137975585325343632832211385274311127331705456359606500406862436103602029555239867798494235417601006179624174443309786991671931850723082417371028177851 : Int) * ((5005 * 2 ^ 494 : Nat) : Int) = (31137975585325343632832211385274311127331705456359606500406862436103602029555239867798494235417601006179624174443309786991671931850723082417371028177851 : Int) * ((5005 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS002G034082P04AtanDown * q11EdgeS002G034082P04AtanH0) - ((q11EdgeS002G034082P04AtanDown * q11EdgeS002G034082P04AtanP6) / (13 : Rat))) = q11EdgeS002G034082P04AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((5005 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt58 : (((5005 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt59 : (31137975585611761492247558118626488576537505160224088391201042492739921950386249563289288893150811762966625069449644602251050893891914499726346968579141 : Int) * ((5005 * 2 ^ 494 : Nat) : Int) = (31137975585611761492247558118626488576537505160224088391201042492739921950386249563289288893150811762966625069449644602251050893891914499726346968579141 : Int) * ((5005 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS002G034082P04AtanDown * q11EdgeS002G034082P04AtanH0) + ((q11EdgeS002G034082P04AtanDown * q11EdgeS002G034082P04AtanP6) / (13 : Rat))) + (q11EdgeS002G034082P04AtanUp - q11EdgeS002G034082P04AtanDown)) = q11EdgeS002G034082P04AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_af8465dd87db8f3b : q11EdgeS002G034082P04AtanShifted.lo = N3.frac (31137975585325343632832211385274311127331705456359606500406862436103602029555239867798494235417601006179624174443309786991671931850723082417371028177851) (((5005 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS002G034082P04AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_a5beb328a677fc70 : q11EdgeS002G034082P04AtanShifted.hi = N3.frac (31137975585611761492247558118626488576537505160224088391201042492739921950386249563289288893150811762966625069449644602251050893891914499726346968579141) (((5005 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS002G034082P04AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G034082P04AtanShifted_exact : atanS q11EdgeS002G034082P04AtanReduced = q11EdgeS002G034082P04AtanShifted := by
  refine q11AtanS082_exact q11EdgeS002G034082P04AtanReduced q11EdgeS002G034082P04AtanRatio q11EdgeS002G034082P04AtanIndex q11EdgeS002G034082P04AtanSeries q11EdgeS002G034082P04AtanShifted
    q11EdgeS002G034082P04AtanIndex_exact q11EdgeS002G034082P04AtanRatio_exact q11EdgeS002G034082P04AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G034082P04AtanSeries.lo = N3.frac (31137975585325343632832211385274311127331705456359606500406862436103602029555239867798494235417601006179624174443309786991671931850723082417371028177851) (((5005 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_23d0c51a3ac3c3fa
  have hBridge5 : q11EdgeS002G034082P04AtanSeries.hi = N3.frac (31137975585611761492247558118626488576537505160224088391201042492739921950386249563289288893150811762966625069449644602251050893891914499726346968579141) (((5005 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_cd6b5dee739253c0
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((5005 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt8 : (((5005 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt9 : ((0 : Int) * ((5005 * 2 ^ 494 : Nat) : Int) + (31137975585325343632832211385274311127331705456359606500406862436103602029555239867798494235417601006179624174443309786991671931850723082417371028177851 : Int) * 1) * (((5005 * 2 ^ 494 : Nat) : Int) : Int) = (31137975585325343632832211385274311127331705456359606500406862436103602029555239867798494235417601006179624174443309786991671931850723082417371028177851 : Int) * 1 * ((5005 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS002G034082P04AtanSeries.lo) = N3.frac (31137975585325343632832211385274311127331705456359606500406862436103602029555239867798494235417601006179624174443309786991671931850723082417371028177851) (((5005 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((5005 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt13 : (((5005 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt14 : ((0 : Int) * ((5005 * 2 ^ 494 : Nat) : Int) + (31137975585611761492247558118626488576537505160224088391201042492739921950386249563289288893150811762966625069449644602251050893891914499726346968579141 : Int) * 1) * (((5005 * 2 ^ 494 : Nat) : Int) : Int) = (31137975585611761492247558118626488576537505160224088391201042492739921950386249563289288893150811762966625069449644602251050893891914499726346968579141 : Int) * 1 * ((5005 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS002G034082P04AtanSeries.hi) = N3.frac (31137975585611761492247558118626488576537505160224088391201042492739921950386249563289288893150811762966625069449644602251050893891914499726346968579141) (((5005 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS002G034082P04AtanShifted.lo = N3.frac (31137975585325343632832211385274311127331705456359606500406862436103602029555239867798494235417601006179624174443309786991671931850723082417371028177851) (((5005 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_af8465dd87db8f3b
  have hBridge17 : q11EdgeS002G034082P04AtanShifted.hi = N3.frac (31137975585611761492247558118626488576537505160224088391201042492739921950386249563289288893150811762966625069449644602251050893891914499726346968579141) (((5005 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_a5beb328a677fc70
  have hInt18 : (((5005 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt19 : (((5005 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt20 : (31137975585325343632832211385274311127331705456359606500406862436103602029555239867798494235417601006179624174443309786991671931850723082417371028177851 : Int) * ((5005 * 2 ^ 494 : Nat) : Int) = (31137975585325343632832211385274311127331705456359606500406862436103602029555239867798494235417601006179624174443309786991671931850723082417371028177851 : Int) * ((5005 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS002G034082P04AtanSeries.lo) = q11EdgeS002G034082P04AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((5005 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt23 : (((5005 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt24 : (31137975585611761492247558118626488576537505160224088391201042492739921950386249563289288893150811762966625069449644602251050893891914499726346968579141 : Int) * ((5005 * 2 ^ 494 : Nat) : Int) = (31137975585611761492247558118626488576537505160224088391201042492739921950386249563289288893150811762966625069449644602251050893891914499726346968579141 : Int) * ((5005 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS002G034082P04AtanSeries.hi) = q11EdgeS002G034082P04AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS002G034082P04AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_9c898e55eb22aa0a : q11EdgeS002G034082P04AtanPositive.lo = N3.frac (7075675853334949900050795502209833169950668188168942619215979271163807196697411827830189766968091525614195142188851556950333609836484928999631334208268729363376869007) (((95462799072265625 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS002G034082P04AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_fc9bffbc57634998 : q11EdgeS002G034082P04AtanPositive.hi = N3.frac (7075675853340412887200897995644125339475770342546175859163253297684939240085898924556493048260396658113628269634090737190160406141941222071372236283661733173174497649) (((95462799072265625 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS002G034082P04AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G034082P04AtanPositive_exact : atanP q11EdgeS002G034082P04AtanMagnitude = q11EdgeS002G034082P04AtanPositive := by
  refine q11AtanP082_exact q11EdgeS002G034082P04AtanMagnitude q11EdgeS002G034082P04AtanReduced q11EdgeS002G034082P04AtanShifted q11EdgeS002G034082P04AtanPositive
    q11EdgeS002G034082P04AtanReduced_exact q11EdgeS002G034082P04AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G034082P04AtanMagnitude = N3.frac (515444194900518311411) (63008539912500000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (63008539912500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 63008539912499999999 rfl
  have hInt7 : (1 : Int) * 63008539912500000000 < (515444194900518311411 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 452435654988018311410 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS002G034082P04AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS002G034082P04AtanShifted.lo = N3.frac (31137975585325343632832211385274311127331705456359606500406862436103602029555239867798494235417601006179624174443309786991671931850723082417371028177851) (((5005 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_af8465dd87db8f3b
  have hBridge24 : q11EdgeS002G034082P04AtanShifted.hi = N3.frac (31137975585611761492247558118626488576537505160224088391201042492739921950386249563289288893150811762966625069449644602251050893891914499726346968579141) (((5005 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_a5beb328a677fc70
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((5005 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt32 : (((95462799072265625 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt33 : ((157079632679489661923 : Int) * ((5005 * 2 ^ 494 : Nat) : Int) - (31137975585611761492247558118626488576537505160224088391201042492739921950386249563289288893150811762966625069449644602251050893891914499726346968579141 : Int) * 100000000000000000000) * (((95462799072265625 * 2 ^ 494 : Nat) : Int) : Int) = (7075675853334949900050795502209833169950668188168942619215979271163807196697411827830189766968091525614195142188851556950333609836484928999631334208268729363376869007 : Int) * 100000000000000000000 * ((5005 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS002G034082P04AtanShifted.hi) = N3.frac (7075675853334949900050795502209833169950668188168942619215979271163807196697411827830189766968091525614195142188851556950333609836484928999631334208268729363376869007) (((95462799072265625 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((5005 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt42 : (((95462799072265625 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt43 : ((314159265358979323847 : Int) * ((5005 * 2 ^ 494 : Nat) : Int) - (31137975585325343632832211385274311127331705456359606500406862436103602029555239867798494235417601006179624174443309786991671931850723082417371028177851 : Int) * 200000000000000000000) * (((95462799072265625 * 2 ^ 494 : Nat) : Int) : Int) = (7075675853340412887200897995644125339475770342546175859163253297684939240085898924556493048260396658113628269634090737190160406141941222071372236283661733173174497649 : Int) * 200000000000000000000 * ((5005 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS002G034082P04AtanShifted.lo) = N3.frac (7075675853340412887200897995644125339475770342546175859163253297684939240085898924556493048260396658113628269634090737190160406141941222071372236283661733173174497649) (((95462799072265625 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS002G034082P04AtanPositive.lo = N3.frac (7075675853334949900050795502209833169950668188168942619215979271163807196697411827830189766968091525614195142188851556950333609836484928999631334208268729363376869007) (((95462799072265625 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_9c898e55eb22aa0a
  have hBridge46 : q11EdgeS002G034082P04AtanPositive.hi = N3.frac (7075675853340412887200897995644125339475770342546175859163253297684939240085898924556493048260396658113628269634090737190160406141941222071372236283661733173174497649) (((95462799072265625 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_fc9bffbc57634998
  have hInt47 : (((95462799072265625 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt48 : (((95462799072265625 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt49 : (7075675853334949900050795502209833169950668188168942619215979271163807196697411827830189766968091525614195142188851556950333609836484928999631334208268729363376869007 : Int) * ((95462799072265625 * 2 ^ 494 : Nat) : Int) = (7075675853334949900050795502209833169950668188168942619215979271163807196697411827830189766968091525614195142188851556950333609836484928999631334208268729363376869007 : Int) * ((95462799072265625 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS002G034082P04AtanShifted.hi) = q11EdgeS002G034082P04AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((95462799072265625 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt52 : (((95462799072265625 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt53 : (7075675853340412887200897995644125339475770342546175859163253297684939240085898924556493048260396658113628269634090737190160406141941222071372236283661733173174497649 : Int) * ((95462799072265625 * 2 ^ 494 : Nat) : Int) = (7075675853340412887200897995644125339475770342546175859163253297684939240085898924556493048260396658113628269634090737190160406141941222071372236283661733173174497649 : Int) * ((95462799072265625 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS002G034082P04AtanShifted.lo) = q11EdgeS002G034082P04AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS002G034082P04AtanValue_exact : atanI q11EdgeS002G034082P04AtanArgument = q11EdgeS002G034082P04AtanValue := by
  refine q11AtanI082_exact q11EdgeS002G034082P04AtanArgument q11EdgeS002G034082P04AtanMagnitude q11EdgeS002G034082P04AtanPositive q11EdgeS002G034082P04AtanValue
    q11EdgeS002G034082P04AtanMagnitude_exact q11EdgeS002G034082P04AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G034082P04AtanArgument = N3.frac (515444194900518311411) (63008539912500000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (63008539912500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 63008539912499999999 rfl
  have hInt7 : (0 : Int) * 63008539912500000000 ≤ (515444194900518311411 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 515444194900518311411 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS002G034082P04AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS002G034082P04AtanPositive.lo = N3.frac (7075675853334949900050795502209833169950668188168942619215979271163807196697411827830189766968091525614195142188851556950333609836484928999631334208268729363376869007) (((95462799072265625 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_9c898e55eb22aa0a
  have hBridge10 : q11EdgeS002G034082P04AtanPositive.hi = N3.frac (7075675853340412887200897995644125339475770342546175859163253297684939240085898924556493048260396658113628269634090737190160406141941222071372236283661733173174497649) (((95462799072265625 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_fc9bffbc57634998
  have hInt11 : 0 < ((95462799072265625 * 2 ^ 494) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 95462799072265625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt12 : (1593366688492 : Int) * ((95462799072265625 * 2 ^ 494 : Nat) : Int) ≤ (7075675853334949900050795502209833169950668188168942619215979271163807196697411827830189766968091525614195142188851556950333609836484928999631334208268729363376869007 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 3748796369385052960177734992171162544063187090370657630650114559254683210604807128850192131352760350083132322098138239553282729597729094192900248365709442032894738432 rfl
  have hInt13 : (7075675853334949900050795502209833169950668188168942619215979271163807196697411827830189766968091525614195142188851556950333609836484928999631334208268729363376869007 : Int) * 1099511627776 < ((1593366688492 : Int)+1) * ((95462799072265625 * 2 ^ 494 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 1133813472593553639217544425052211631021729692141273809990535622909374774642982536369224132969982561059034487358936806569128869863157739543969230034290557967105261567 rfl
  have hBridge14 : (rdn q11EdgeS002G034082P04AtanPositive.lo) = N3.frac (1593366688492) 1099511627776 := root129_rdn_cert (1593366688492 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((95462799072265625 * 2 ^ 494) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 95462799072265625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt16 : ((1593366688494 : Int)-1) * ((95462799072265625 * 2 ^ 494 : Nat) : Int) < (7075675853340412887200897995644125339475770342546175859163253297684939240085898924556493048260396658113628269634090737190160406141941222071372236283661733173174497649 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 4872804421335010161957391387863399020974433517500379504185151865399131684867099032383200964761094793514356879784878063546302835869592647490009063798469607343075098623 rfl
  have hInt17 : (7075675853340412887200897995644125339475770342546175859163253297684939240085898924556493048260396658113628269634090737190160406141941222071372236283661733173174497649 : Int) * 1099511627776 ≤ (1593366688494 : Int) * ((95462799072265625 * 2 ^ 494 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 9805420643596437437888029359975154110483265011551936455498316764926300380690632836215299561648117627809929672196982576108763591294186246860414601530392656924901376 rfl
  have hBridge18 : (rup q11EdgeS002G034082P04AtanPositive.hi) = N3.frac (1593366688494) 1099511627776 := root129_rup_cert (1593366688494 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS002G034082P04AtanValue.lo = N3.frac (398341672123) (274877906944) := rfl
  have hBridge20 : q11EdgeS002G034082P04AtanValue.hi = N3.frac (796683344247) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1593366688492 : Int) * 274877906944 = (398341672123 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS002G034082P04AtanPositive.lo) = q11EdgeS002G034082P04AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1593366688494 : Int) * 549755813888 = (796683344247 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS002G034082P04AtanPositive.hi) = q11EdgeS002G034082P04AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS002G034082P04 : EV := ⟨⟨((-580795542283 : Rat) / 1099511627776), ((-145198885159 : Rat) / 274877906944)⟩, ⟨((1099772003509 : Rat) / 2199023255552), ((68735750345 : Rat) / 137438953472)⟩, ⟨((398341672123 : Rat) / 274877906944), ((796683344247 : Rat) / 549755813888)⟩⟩
theorem q11EdgeS002G034082P04AtU_exact : edge q11EdgeS002G034082P04U q11EdgeS002G034082Y = q11EdgeS002G034082P04 := by
  refine q11Edge082_exact q11EdgeS002G034082P04U q11EdgeS002G034082Y q11EdgeS002G034082P04LogArgument q11EdgeS002G034082P04AtanArgument q11EdgeS002G034082P04LogValue q11EdgeS002G034082P04AtanValue q11EdgeS002G034082P04
    q11EdgeS002G034082P04LogArgument_exact q11EdgeS002G034082P04AtanArgument_exact q11EdgeS002G034082P04LogValue_exact q11EdgeS002G034082P04AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G034082P04U = N3.frac (515444194900518311411) (314922578426440445000) := rfl
  have hBridge5 : q11EdgeS002G034082Y = N3.frac (12601707982500000) (62984515685288089) := rfl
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
  have hInt17 : 0 < (314922578426440445000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 314922578426440444999 rfl
  have hInt18 : (0 : Int) * 314922578426440445000 ≤ (515444194900518311411 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 515444194900518311411 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS002G034082P04U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (62984515685288089 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 62984515685288088 rfl
  have hInt22 : (0 : Int) * 62984515685288089 ≤ (12601707982500000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 12601707982500000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS002G034082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS002G034082P04LogValue.lo = N3.frac (1099772003509) (1099511627776) := rfl
  have hBridge25 : q11EdgeS002G034082P04LogValue.hi = N3.frac (68735750345) (68719476736) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (1099772003509 : Int) * (2199023255552 : Int) = (1099772003509 : Int) * 2 * 1099511627776 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G034082P04LogValue.lo) = N3.frac (1099772003509) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (68735750345 : Int) * (137438953472 : Int) = (68735750345 : Int) * 2 * 68719476736 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G034082P04LogValue.hi) = N3.frac (68735750345) (137438953472) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS002G034082P04AtanValue.lo = N3.frac (398341672123) (274877906944) := rfl
  have hBridge37 : q11EdgeS002G034082P04AtanValue.hi = N3.frac (796683344247) (549755813888) := rfl
  have hInt38 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((1099772003509 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-1099251252043 : Int) * 2199023255552 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G034082P04LogValue.lo) - (1 : Rat)) = N3.frac (-1099251252043) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (314922578426440445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (692522073658141108718943600640000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (515444194900518311411 : Int) * (-1099251252043 : Int) * (692522073658141108718943600640000 : Int) = (-566602676602690869648189923962673 : Int) * 314922578426440445000 * 2199023255552 := rfl
  have hBridge47 : (q11EdgeS002G034082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G034082P04LogValue.lo) - (1 : Rat))) = N3.frac (-566602676602690869648189923962673) (692522073658141108718943600640000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (62984515685288089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (541032870045422741186674688 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (12601707982500000 : Int) * (398341672123 : Int) * (541032870045422741186674688 : Int) = (156868294667337713182734375 : Int) * 62984515685288089 * 274877906944 := rfl
  have hBridge52 : (q11EdgeS002G034082Y * q11EdgeS002G034082P04AtanValue.lo) = N3.frac (156868294667337713182734375) (541032870045422741186674688) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (692522073658141108718943600640000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (541032870045422741186674688 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (692522073658141108718943600640000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-566602676602690869648189923962673 : Int) * 541032870045422741186674688 + (156868294667337713182734375 : Int) * 692522073658141108718943600640000) * (692522073658141108718943600640000 : Int) = (-365811259428498596774289923962673 : Int) * 692522073658141108718943600640000 * 541032870045422741186674688 := rfl
  have hBridge57 : ((q11EdgeS002G034082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G034082P04LogValue.lo) - (1 : Rat))) + (q11EdgeS002G034082Y * q11EdgeS002G034082P04AtanValue.lo)) = N3.frac (-365811259428498596774289923962673) (692522073658141108718943600640000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((68735750345 : Int) * 1 - (1 : Int) * 137438953472) * (137438953472 : Int) = (-68703203127 : Int) * 137438953472 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G034082P04LogValue.hi) - (1 : Rat)) = N3.frac (-68703203127) (137438953472) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (314922578426440445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (290487447004253820771368960000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (515444194900518311411 : Int) * (-68703203127 : Int) * (290487447004253820771368960000 : Int) = (-237668907536129443667469630753 : Int) * 314922578426440445000 * 137438953472 := rfl
  have hBridge67 : (q11EdgeS002G034082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G034082P04LogValue.hi) - (1 : Rat))) = N3.frac (-237668907536129443667469630753) (290487447004253820771368960000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (62984515685288089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (1082065740090845482373349376 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (12601707982500000 : Int) * (796683344247 : Int) * (1082065740090845482373349376 : Int) = (313736589335069229739921875 : Int) * 62984515685288089 * 549755813888 := rfl
  have hBridge72 : (q11EdgeS002G034082Y * q11EdgeS002G034082P04AtanValue.hi) = N3.frac (313736589335069229739921875) (1082065740090845482373349376) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (290487447004253820771368960000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (1082065740090845482373349376 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (43282629603633819294933975040000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-237668907536129443667469630753 : Int) * 1082065740090845482373349376 + (313736589335069229739921875 : Int) * 290487447004253820771368960000) * (43282629603633819294933975040000 : Int) = (-22863203649480517916856099982197 : Int) * 290487447004253820771368960000 * 1082065740090845482373349376 := rfl
  have hBridge77 : ((q11EdgeS002G034082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G034082P04LogValue.hi) - (1 : Rat))) + (q11EdgeS002G034082Y * q11EdgeS002G034082P04AtanValue.hi)) = N3.frac (-22863203649480517916856099982197) (43282629603633819294933975040000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (692522073658141108718943600640000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-580795542283 : Int) * 692522073658141108718943600640000 ≤ (-365811259428498596774289923962673 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 210615173122330805847527367114752 rfl
  have hInt80 : (-365811259428498596774289923962673 : Int) * 1099511627776 < ((-580795542283 : Int)+1) * 692522073658141108718943600640000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 481906900535810302871416233525247 rfl
  have hBridge81 : (rdn ((q11EdgeS002G034082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G034082P04LogValue.lo) - (1 : Rat))) + (q11EdgeS002G034082Y * q11EdgeS002G034082P04AtanValue.lo))) = N3.frac (-580795542283) 1099511627776 := root129_rdn_cert (-580795542283 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (43282629603633819294933975040000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-580795540636 : Int)-1) * 43282629603633819294933975040000 < (-22863203649480517916856099982197 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 19017105616357068795835609776127 rfl
  have hInt84 : (-22863203649480517916856099982197 : Int) * 1099511627776 ≤ (-580795540636 : Int) * 43282629603633819294933975040000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 24265523987276750499098365263872 rfl
  have hBridge85 : (rup ((q11EdgeS002G034082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G034082P04LogValue.hi) - (1 : Rat))) + (q11EdgeS002G034082Y * q11EdgeS002G034082P04AtanValue.hi))) = N3.frac (-580795540636) 1099511627776 := root129_rup_cert (-580795540636 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS002G034082P04.g.lo = N3.frac (-580795542283) (1099511627776) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-580795542283 : Int) * 1099511627776 = (-580795542283 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS002G034082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G034082P04LogValue.lo) - (1 : Rat))) + (q11EdgeS002G034082Y * q11EdgeS002G034082P04AtanValue.lo))) = q11EdgeS002G034082P04.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS002G034082P04.g.hi = N3.frac (-145198885159) (274877906944) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-580795540636 : Int) * 274877906944 = (-145198885159 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS002G034082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G034082P04LogValue.hi) - (1 : Rat))) + (q11EdgeS002G034082Y * q11EdgeS002G034082P04AtanValue.hi))) = q11EdgeS002G034082P04.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS002G034082P04.l.lo = N3.frac (1099772003509) (2199023255552) := rfl
  have hInt97 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (1099772003509 : Int) * 2199023255552 = (1099772003509 : Int) * 2199023255552 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G034082P04LogValue.lo) = q11EdgeS002G034082P04.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS002G034082P04.l.hi = N3.frac (68735750345) (137438953472) := rfl
  have hInt102 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (68735750345 : Int) * 137438953472 = (68735750345 : Int) * 137438953472 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G034082P04LogValue.hi) = q11EdgeS002G034082P04.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS002G034082P04.a.lo = N3.frac (398341672123) (274877906944) := rfl
  have hInt107 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (398341672123 : Int) * 274877906944 = (398341672123 : Int) * 274877906944 := rfl
  have hBridge110 : q11EdgeS002G034082P04AtanValue.lo = q11EdgeS002G034082P04.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS002G034082P04.a.hi = N3.frac (796683344247) (549755813888) := rfl
  have hInt112 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (796683344247 : Int) * 549755813888 = (796683344247 : Int) * 549755813888 := rfl
  have hBridge115 : q11EdgeS002G034082P04AtanValue.hi = q11EdgeS002G034082P04.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS002G034082P04_exact : edge (q11EdgeS002G034082X - pinnedEdge 4) q11EdgeS002G034082Y = q11EdgeS002G034082P04 := by
  rw [q11EdgeS002G034082P04U_exact]
  exact q11EdgeS002G034082P04AtU_exact

end Li2Lean.P0.Q11Data
end
