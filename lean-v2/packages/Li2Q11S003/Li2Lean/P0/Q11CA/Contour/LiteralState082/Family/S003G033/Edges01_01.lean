/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S003G033.Coordinates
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
def q11EdgeS003G033082P01U : Rat := ((1255355475666997768343 : Rat) / 652169695988199222500)
def q11EdgeS003G033082P01LogArgument : Rat := ((1664967746994436440244375728824542292965649 : Rat) / 425325312365340197050661978349604506250000)
def q11EdgeS003G033082P01AtanArgument : Rat := ((179336496523856824049 : Rat) / 42630442487500000000)
theorem q11EdgeS003G033082P01U_exact : q11EdgeS003G033082X - pinnedEdge 1 = q11EdgeS003G033082P01U := by
  have hBridge1 : q11EdgeS003G033082X = N3.frac (2999838223325144953561) (1304339391976398445000) := rfl
  have hBridge2 : pinnedEdge 1 = N3.frac (12) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (1304339391976398445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (652169695988199222500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((2999838223325144953561 : Int) * 32 - (12 : Int) * 1304339391976398445000) * (652169695988199222500 : Int) = (1255355475666997768343 : Int) * 1304339391976398445000 * 32 := rfl
  have hBridge7 : (q11EdgeS003G033082X - pinnedEdge 1) = N3.frac (1255355475666997768343) (652169695988199222500) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS003G033082P01U = N3.frac (1255355475666997768343) (652169695988199222500) := rfl
  have hInt9 : (652169695988199222500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (652169695988199222500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1255355475666997768343 : Int) * 652169695988199222500 = (1255355475666997768343 : Int) * 652169695988199222500 := rfl
  have hBridge12 : (q11EdgeS003G033082X - pinnedEdge 1) = q11EdgeS003G033082P01U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS003G033082P01LogArgument_exact : q11EdgeS003G033082P01U ^ 2 + q11EdgeS003G033082Y ^ 2 = q11EdgeS003G033082P01LogArgument := by
  have hBridge1 : q11EdgeS003G033082P01U = N3.frac (1255355475666997768343) (652169695988199222500) := rfl
  have hInt2 : (652169695988199222500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (652169695988199222500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (425325312365340197050661978349604506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1255355475666997768343 : Int) * (1255355475666997768343 : Int) * (425325312365340197050661978349604506250000 : Int) = (1575917370287114226049219478824542292965649 : Int) * 652169695988199222500 * 652169695988199222500 := rfl
  have hBridge6 : (q11EdgeS003G033082P01U * q11EdgeS003G033082P01U) = N3.frac (1575917370287114226049219478824542292965649) (425325312365340197050661978349604506250000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G033082P01U ^ 2) = (q11EdgeS003G033082P01U * q11EdgeS003G033082P01U) := pow_two q11EdgeS003G033082P01U
  have hBridge8 : (q11EdgeS003G033082P01U ^ 2) = N3.frac (1575917370287114226049219478824542292965649) (425325312365340197050661978349604506250000) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G033082Y = N3.frac (119365238965000000) (260867878395279689) := rfl
  have hInt10 : (260867878395279689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (260867878395279689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (68052049978454431528105916535936721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (119365238965000000 : Int) * (119365238965000000 : Int) * (68052049978454431528105916535936721 : Int) = (14248060273171554271225000000000000 : Int) * 260867878395279689 * 260867878395279689 := rfl
  have hBridge14 : (q11EdgeS003G033082Y * q11EdgeS003G033082Y) = N3.frac (14248060273171554271225000000000000) (68052049978454431528105916535936721) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS003G033082Y ^ 2) = (q11EdgeS003G033082Y * q11EdgeS003G033082Y) := pow_two q11EdgeS003G033082Y
  have hBridge16 : (q11EdgeS003G033082Y ^ 2) = N3.frac (14248060273171554271225000000000000) (68052049978454431528105916535936721) := hBridge15.trans hBridge14
  have hInt17 : (425325312365340197050661978349604506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (68052049978454431528105916535936721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (425325312365340197050661978349604506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((1575917370287114226049219478824542292965649 : Int) * 68052049978454431528105916535936721 + (14248060273171554271225000000000000 : Int) * 425325312365340197050661978349604506250000) * (425325312365340197050661978349604506250000 : Int) = (1664967746994436440244375728824542292965649 : Int) * 425325312365340197050661978349604506250000 * 68052049978454431528105916535936721 := rfl
  have hBridge21 : ((q11EdgeS003G033082P01U ^ 2) + (q11EdgeS003G033082Y ^ 2)) = N3.frac (1664967746994436440244375728824542292965649) (425325312365340197050661978349604506250000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS003G033082P01LogArgument = N3.frac (1664967746994436440244375728824542292965649) (425325312365340197050661978349604506250000) := rfl
  have hInt23 : (425325312365340197050661978349604506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (425325312365340197050661978349604506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1664967746994436440244375728824542292965649 : Int) * 425325312365340197050661978349604506250000 = (1664967746994436440244375728824542292965649 : Int) * 425325312365340197050661978349604506250000 := rfl
  have hBridge26 : ((q11EdgeS003G033082P01U ^ 2) + (q11EdgeS003G033082Y ^ 2)) = q11EdgeS003G033082P01LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS003G033082P01AtanArgument_exact : q11EdgeS003G033082P01U / q11EdgeS003G033082Y = q11EdgeS003G033082P01AtanArgument := by
  have hBridge1 : q11EdgeS003G033082P01U = N3.frac (1255355475666997768343) (652169695988199222500) := rfl
  have hBridge2 : q11EdgeS003G033082Y = N3.frac (119365238965000000) (260867878395279689) := rfl
  have hInt3 : (652169695988199222500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (260867878395279689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (42630442487500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (119365238965000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1255355475666997768343 : Int) * 260867878395279689 * (42630442487500000000 : Int) = (179336496523856824049 : Int) * 652169695988199222500 * (119365238965000000 : Int) := rfl
  have hBridge8 : (q11EdgeS003G033082P01U / q11EdgeS003G033082Y) = N3.frac (179336496523856824049) (42630442487500000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS003G033082P01AtanArgument = N3.frac (179336496523856824049) (42630442487500000000) := rfl
  have hInt10 : (42630442487500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (42630442487500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (179336496523856824049 : Int) * 42630442487500000000 = (179336496523856824049 : Int) * 42630442487500000000 := rfl
  have hBridge13 : (q11EdgeS003G033082P01U / q11EdgeS003G033082Y) = q11EdgeS003G033082P01AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS003G033082P01LogK : Int := 2
def q11EdgeS003G033082P01LogDown : Rat := ((1076030125923 : Rat) / 1099511627776)
def q11EdgeS003G033082P01LogUp : Rat := ((269007531481 : Rat) / 274877906944)
def q11EdgeS003G033082P01LogY : Rat := ((-23481501853 : Rat) / 2175541753699)
theorem q11EdgeS003G033082P01LogK_exact : logRed q11EdgeS003G033082P01LogArgument = q11EdgeS003G033082P01LogK := by
  have hBridge1 : q11EdgeS003G033082P01LogArgument = N3.frac (1664967746994436440244375728824542292965649) (425325312365340197050661978349604506250000) := rfl
  have hInt2 : (425325312365340197050661978349604506250000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (-181509175953727087614711710799107635013151 : Int) * 1664967746994436440244375728824542292965649 + (710531245050631040493248947780890818846785 : Int) * 425325312365340197050661978349604506250000 = 1 := rfl
  have hBridge4 : q11EdgeS003G033082P01LogArgument.num = (1664967746994436440244375728824542292965649 : Int) ∧ q11EdgeS003G033082P01LogArgument.den = (425325312365340197050661978349604506250000 : Nat) := N3.canonical hInt2 (-181509175953727087614711710799107635013151) (710531245050631040493248947780890818846785) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 140 ≤ 1664967746994436440244375728824542292965649 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (1664967746994436440244375728824542292965649 : Nat) < 2 ^ (140 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 1664967746994436440244375728824542292965649 = 140 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 138 ≤ 425325312365340197050661978349604506250000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (425325312365340197050661978349604506250000 : Nat) < 2 ^ (138 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 425325312365340197050661978349604506250000 = 138 := N3.log2 hInt8 hInt9
  have hBridge11 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt12 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt13 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge14 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (2 : Int) = (4 : Rat) := hBridge14
  have hBridge16 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge15.trans hBridge11
  have hInt17 : (425325312365340197050661978349604506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1701301249461360788202647913398418025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1664967746994436440244375728824542292965649 : Int) * 1 * (1701301249461360788202647913398418025000000 : Int) = (1664967746994436440244375728824542292965649 : Int) * 425325312365340197050661978349604506250000 * (4 : Int) := rfl
  have hBridge22 : (q11EdgeS003G033082P01LogArgument / pow2z (2 : Int)) = N3.frac (1664967746994436440244375728824542292965649) (1701301249461360788202647913398418025000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (1701301249461360788202647913398418025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1701301249461360788202647913398418024999999 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (1664967746994436440244375728824542292965649 : Int) * 3 ≤ (4 : Int) * 1701301249461360788202647913398418025000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1810301756862133832077464467120045221103053 rfl
  have hBridge42 : (q11EdgeS003G033082P01LogArgument / pow2z (2 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (1701301249461360788202647913398418025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1701301249461360788202647913398418024999999 rfl
  have hInt45 : (2 : Int) * 1701301249461360788202647913398418025000000 ≤ (1664967746994436440244375728824542292965649 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1592300742060587744327831359676790828896947 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS003G033082P01LogArgument / pow2z (2 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (140 : Int) - 138 = 2 := rfl
  have he : (Nat.log2 q11EdgeS003G033082P01LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS003G033082P01LogArgument.den : Int) = 2 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 1664967746994436440244375728824542292965649 : Int) - (Nat.log2 425325312365340197050661978349604506250000 : Int)) = 2
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS003G033082P01LogArgument (2) he hBridge42 hBridge46
theorem q11EdgeS003G033082P01LogDown_exact : rdn (q11EdgeS003G033082P01LogArgument / pow2z q11EdgeS003G033082P01LogK) = q11EdgeS003G033082P01LogDown := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS003G033082P01LogK = pow2z (2 : Int) := by simp only [q11EdgeS003G033082P01LogK]
  have hBridge8 : pow2z q11EdgeS003G033082P01LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G033082P01LogArgument = N3.frac (1664967746994436440244375728824542292965649) (425325312365340197050661978349604506250000) := rfl
  have hInt10 : (425325312365340197050661978349604506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1701301249461360788202647913398418025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1664967746994436440244375728824542292965649 : Int) * 1 * (1701301249461360788202647913398418025000000 : Int) = (1664967746994436440244375728824542292965649 : Int) * 425325312365340197050661978349604506250000 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS003G033082P01LogArgument / pow2z q11EdgeS003G033082P01LogK) = N3.frac (1664967746994436440244375728824542292965649) (1701301249461360788202647913398418025000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (1701301249461360788202647913398418025000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (1076030125923 : Int) * 1701301249461360788202647913398418025000000 ≤ (1664967746994436440244375728824542292965649 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1526857176234745732685913327073244367266624 rfl
  have hInt18 : (1664967746994436440244375728824542292965649 : Int) * 1099511627776 < ((1076030125923 : Int)+1) * 1701301249461360788202647913398418025000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 174444073226615055516734586325173657733375 rfl
  have hBridge19 : (rdn (q11EdgeS003G033082P01LogArgument / pow2z q11EdgeS003G033082P01LogK)) = N3.frac (1076030125923) 1099511627776 := root129_rdn_cert (1076030125923 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS003G033082P01LogDown = N3.frac (1076030125923) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1076030125923 : Int) * 1099511627776 = (1076030125923 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS003G033082P01LogArgument / pow2z q11EdgeS003G033082P01LogK)) = q11EdgeS003G033082P01LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS003G033082P01LogUp_exact : rup (q11EdgeS003G033082P01LogArgument / pow2z q11EdgeS003G033082P01LogK) = q11EdgeS003G033082P01LogUp := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS003G033082P01LogK = pow2z (2 : Int) := by simp only [q11EdgeS003G033082P01LogK]
  have hBridge8 : pow2z q11EdgeS003G033082P01LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G033082P01LogArgument = N3.frac (1664967746994436440244375728824542292965649) (425325312365340197050661978349604506250000) := rfl
  have hInt10 : (425325312365340197050661978349604506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1701301249461360788202647913398418025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1664967746994436440244375728824542292965649 : Int) * 1 * (1701301249461360788202647913398418025000000 : Int) = (1664967746994436440244375728824542292965649 : Int) * 425325312365340197050661978349604506250000 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS003G033082P01LogArgument / pow2z q11EdgeS003G033082P01LogK) = N3.frac (1664967746994436440244375728824542292965649) (1701301249461360788202647913398418025000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (1701301249461360788202647913398418025000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((1076030125924 : Int)-1) * 1701301249461360788202647913398418025000000 < (1664967746994436440244375728824542292965649 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1526857176234745732685913327073244367266623 rfl
  have hInt18 : (1664967746994436440244375728824542292965649 : Int) * 1099511627776 ≤ (1076030125924 : Int) * 1701301249461360788202647913398418025000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 174444073226615055516734586325173657733376 rfl
  have hBridge19 : (rup (q11EdgeS003G033082P01LogArgument / pow2z q11EdgeS003G033082P01LogK)) = N3.frac (1076030125924) 1099511627776 := root129_rup_cert (1076030125924 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS003G033082P01LogUp = N3.frac (269007531481) (274877906944) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1076030125924 : Int) * 274877906944 = (269007531481 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS003G033082P01LogArgument / pow2z q11EdgeS003G033082P01LogK)) = q11EdgeS003G033082P01LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS003G033082P01LogY_exact : logCoordinate q11EdgeS003G033082P01LogDown = q11EdgeS003G033082P01LogY := by
  have hBridge1 : q11EdgeS003G033082P01LogDown = N3.frac (1076030125923) (1099511627776) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((1076030125923 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-23481501853 : Int) * 1099511627776 * 1 := rfl
  have hBridge7 : (q11EdgeS003G033082P01LogDown - (1 : Rat)) = N3.frac (-23481501853) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((1076030125923 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (2175541753699 : Int) * 1099511627776 * 1 := rfl
  have hBridge13 : (q11EdgeS003G033082P01LogDown + (1 : Rat)) = N3.frac (2175541753699) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (2175541753699 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2175541753699 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-23481501853 : Int) * 1099511627776 * (2175541753699 : Int) = (-23481501853 : Int) * 1099511627776 * (2175541753699 : Int) := rfl
  have hBridge19 : ((q11EdgeS003G033082P01LogDown - (1 : Rat)) / (q11EdgeS003G033082P01LogDown + (1 : Rat))) = N3.frac (-23481501853) (2175541753699) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS003G033082P01LogDown = ((q11EdgeS003G033082P01LogDown - (1 : Rat)) / (q11EdgeS003G033082P01LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS003G033082P01LogDown = N3.frac (-23481501853) (2175541753699) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS003G033082P01LogY = N3.frac (-23481501853) (2175541753699) := rfl
  have hInt23 : (2175541753699 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (2175541753699 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-23481501853 : Int) * 2175541753699 = (-23481501853 : Int) * 2175541753699 := rfl
  have hBridge26 : logCoordinate q11EdgeS003G033082P01LogDown = q11EdgeS003G033082P01LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS003G033082P01LogH0 : Rat := ((8229895729112746461884896378256862000468255845732673544808309129541780008071637671045949622031908984195549492409129019482421068 : Rat) / 8229576131544739523116125237824990490942097568530591399144753800341613604349501822684236039248979490698212042613316001697548465)
def q11EdgeS003G033082P01LogH1 : Rat := ((579631160672629366116287990094610220447799179265888758020532866219272575660849006590918015140080611267 : Rat) / 1738771934272394161067517025799511018199364460148457698146224629686792401851227343142870279036671239465)
def q11EdgeS003G033082P01LogH2 : Rat := ((73480806124555807415051888069425261934865950533050603292763395269000358070368 : Rat) / 367373457768336690824800031541396831459784695497621811351089460196806828330465)
def q11EdgeS003G033082P01LogH3 : Rat := ((2217911633809149709150847761307060151923248130232095 : Rat) / 15523974687242756217620304123941493472367321465764293)
def q11EdgeS003G033082P01LogH4 : Rat := ((52067763571328376163911092 : Rat) / 468565210286684317638077499)
def q11EdgeS003G033082P01LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS003G033082P01LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS003G033082P01LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS003G033082P01LogP1 : Rat := ((551380929272442433609 : Rat) / 4732981922087720380182601)
def q11EdgeS003G033082P01LogP2 : Rat := ((304020929165342165358927365152794372764881 : Rat) / 22401117874809172031198130048977624058250103125201)
def q11EdgeS003G033082P01LogP3 : Rat := ((167631342441457759548352213711037856537165865397273889609285529 : Rat) / 106024085936027904999942289045136170695464558585172239928164346377144827801)
def q11EdgeS003G033082P01LogP4 : Rat := ((92428725370557998457923463640128424700948848629950309244729124085743408684506944161 : Rat) / 501810082041094995979081392727131606983943567142412034097034525162133449307713518944551307081290401)
def q11EdgeS003G033082P01LogP5 : Rat := ((50963436486285645313443148210948470113694737153884391107366260527129609658008978222381442730482712707049 : Rat) / 2375058046621858448229761973398265653951543309821238499031674978453568139783406009432679953607209088224592220090423088513001)
def q11EdgeS003G033082P01LogP6 : Rat := ((28100266968725277533692144411554912324075015490189990636118801313434776301149468725187644729570937799825954605733417848809841 : Rat) / 11241106798570230200319851436213159268427410869994041454968514711522833654298151330549329185169027294118321597676962424873713906633787429045942495601)
theorem q11EdgeS003G033082P01LogH6_exact : hsum (q11EdgeS003G033082P01LogY ^ 2) 6 0 = q11EdgeS003G033082P01LogH6 := by
  have hBridge1 : q11EdgeS003G033082P01LogY = N3.frac (-23481501853) (2175541753699) := rfl
  have hInt2 : (2175541753699 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2175541753699 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4732981922087720380182601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-23481501853 : Int) * (-23481501853 : Int) * (4732981922087720380182601 : Int) = (551380929272442433609 : Int) * 2175541753699 * 2175541753699 := rfl
  have hBridge6 : (q11EdgeS003G033082P01LogY * q11EdgeS003G033082P01LogY) = N3.frac (551380929272442433609) (4732981922087720380182601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G033082P01LogY ^ 2) = (q11EdgeS003G033082P01LogY * q11EdgeS003G033082P01LogY) := pow_two q11EdgeS003G033082P01LogY
  have hBridge8 : (q11EdgeS003G033082P01LogY ^ 2) = N3.frac (551380929272442433609) (4732981922087720380182601) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G033082P01LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS003G033082P01LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS003G033082P01LogH5_exact : hsum (q11EdgeS003G033082P01LogY ^ 2) 5 1 = q11EdgeS003G033082P01LogH5 := by
  have hBridge1 : q11EdgeS003G033082P01LogY = N3.frac (-23481501853) (2175541753699) := rfl
  have hInt2 : (2175541753699 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2175541753699 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4732981922087720380182601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-23481501853 : Int) * (-23481501853 : Int) * (4732981922087720380182601 : Int) = (551380929272442433609 : Int) * 2175541753699 * 2175541753699 := rfl
  have hBridge6 : (q11EdgeS003G033082P01LogY * q11EdgeS003G033082P01LogY) = N3.frac (551380929272442433609) (4732981922087720380182601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G033082P01LogY ^ 2) = (q11EdgeS003G033082P01LogY * q11EdgeS003G033082P01LogY) := pow_two q11EdgeS003G033082P01LogY
  have hBridge8 : (q11EdgeS003G033082P01LogY ^ 2) = N3.frac (551380929272442433609) (4732981922087720380182601) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G033082P01LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G033082P01LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (4732981922087720380182601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (551380929272442433609 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 4732981922087720380182601 * 1 := rfl
  have hBridge23 : ((q11EdgeS003G033082P01LogY ^ 2) * q11EdgeS003G033082P01LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS003G033082P01LogY ^ 2) * q11EdgeS003G033082P01LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS003G033082P01LogY ^ 2) * q11EdgeS003G033082P01LogH6)) = q11EdgeS003G033082P01LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G033082P01LogY ^ 2) 5 0 q11EdgeS003G033082P01LogH6 q11EdgeS003G033082P01LogH5 q11EdgeS003G033082P01LogH6_exact hBridge32
theorem q11EdgeS003G033082P01LogH4_exact : hsum (q11EdgeS003G033082P01LogY ^ 2) 4 2 = q11EdgeS003G033082P01LogH4 := by
  have hBridge1 : q11EdgeS003G033082P01LogY = N3.frac (-23481501853) (2175541753699) := rfl
  have hInt2 : (2175541753699 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2175541753699 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4732981922087720380182601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-23481501853 : Int) * (-23481501853 : Int) * (4732981922087720380182601 : Int) = (551380929272442433609 : Int) * 2175541753699 * 2175541753699 := rfl
  have hBridge6 : (q11EdgeS003G033082P01LogY * q11EdgeS003G033082P01LogY) = N3.frac (551380929272442433609) (4732981922087720380182601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G033082P01LogY ^ 2) = (q11EdgeS003G033082P01LogY * q11EdgeS003G033082P01LogY) := pow_two q11EdgeS003G033082P01LogY
  have hBridge8 : (q11EdgeS003G033082P01LogY ^ 2) = N3.frac (551380929272442433609) (4732981922087720380182601) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G033082P01LogH4 = N3.frac (52067763571328376163911092) (468565210286684317638077499) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G033082P01LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (4732981922087720380182601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (52062801142964924182008611 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (551380929272442433609 : Int) * (1 : Int) * (52062801142964924182008611 : Int) = (551380929272442433609 : Int) * 4732981922087720380182601 * 11 := rfl
  have hBridge23 : ((q11EdgeS003G033082P01LogY ^ 2) * q11EdgeS003G033082P01LogH5) = N3.frac (551380929272442433609) (52062801142964924182008611) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (52062801142964924182008611 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (468565210286684317638077499 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 52062801142964924182008611 + (551380929272442433609 : Int) * 9) * (468565210286684317638077499 : Int) = (52067763571328376163911092 : Int) * 9 * 52062801142964924182008611 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS003G033082P01LogY ^ 2) * q11EdgeS003G033082P01LogH5)) = N3.frac (52067763571328376163911092) (468565210286684317638077499) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (468565210286684317638077499 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (468565210286684317638077499 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (52067763571328376163911092 : Int) * 468565210286684317638077499 = (52067763571328376163911092 : Int) * 468565210286684317638077499 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS003G033082P01LogY ^ 2) * q11EdgeS003G033082P01LogH5)) = q11EdgeS003G033082P01LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G033082P01LogY ^ 2) 4 1 q11EdgeS003G033082P01LogH5 q11EdgeS003G033082P01LogH4 q11EdgeS003G033082P01LogH5_exact hBridge32
theorem q11EdgeS003G033082P01LogH3_exact : hsum (q11EdgeS003G033082P01LogY ^ 2) 3 3 = q11EdgeS003G033082P01LogH3 := by
  have hBridge1 : q11EdgeS003G033082P01LogY = N3.frac (-23481501853) (2175541753699) := rfl
  have hInt2 : (2175541753699 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2175541753699 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4732981922087720380182601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-23481501853 : Int) * (-23481501853 : Int) * (4732981922087720380182601 : Int) = (551380929272442433609 : Int) * 2175541753699 * 2175541753699 := rfl
  have hBridge6 : (q11EdgeS003G033082P01LogY * q11EdgeS003G033082P01LogY) = N3.frac (551380929272442433609) (4732981922087720380182601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G033082P01LogY ^ 2) = (q11EdgeS003G033082P01LogY * q11EdgeS003G033082P01LogY) := pow_two q11EdgeS003G033082P01LogY
  have hBridge8 : (q11EdgeS003G033082P01LogY ^ 2) = N3.frac (551380929272442433609) (4732981922087720380182601) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G033082P01LogH3 = N3.frac (2217911633809149709150847761307060151923248130232095) (15523974687242756217620304123941493472367321465764293) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G033082P01LogH4 = N3.frac (52067763571328376163911092) (468565210286684317638077499) := rfl
  have hInt19 : (4732981922087720380182601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (468565210286684317638077499 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (2217710669606108031088614874848784781766760209394899 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (551380929272442433609 : Int) * (52067763571328376163911092 : Int) * (2217710669606108031088614874848784781766760209394899 : Int) = (28709171863096866033269494039338593783988691028 : Int) * 4732981922087720380182601 * 468565210286684317638077499 := rfl
  have hBridge23 : ((q11EdgeS003G033082P01LogY ^ 2) * q11EdgeS003G033082P01LogH4) = N3.frac (28709171863096866033269494039338593783988691028) (2217710669606108031088614874848784781766760209394899) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2217710669606108031088614874848784781766760209394899 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (15523974687242756217620304123941493472367321465764293 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 2217710669606108031088614874848784781766760209394899 + (28709171863096866033269494039338593783988691028 : Int) * 7) * (15523974687242756217620304123941493472367321465764293 : Int) = (2217911633809149709150847761307060151923248130232095 : Int) * 7 * 2217710669606108031088614874848784781766760209394899 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS003G033082P01LogY ^ 2) * q11EdgeS003G033082P01LogH4)) = N3.frac (2217911633809149709150847761307060151923248130232095) (15523974687242756217620304123941493472367321465764293) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (15523974687242756217620304123941493472367321465764293 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (15523974687242756217620304123941493472367321465764293 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (2217911633809149709150847761307060151923248130232095 : Int) * 15523974687242756217620304123941493472367321465764293 = (2217911633809149709150847761307060151923248130232095 : Int) * 15523974687242756217620304123941493472367321465764293 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS003G033082P01LogY ^ 2) * q11EdgeS003G033082P01LogH4)) = q11EdgeS003G033082P01LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G033082P01LogY ^ 2) 3 2 q11EdgeS003G033082P01LogH4 q11EdgeS003G033082P01LogH3 q11EdgeS003G033082P01LogH4_exact hBridge32
theorem q11EdgeS003G033082P01LogH2_exact : hsum (q11EdgeS003G033082P01LogY ^ 2) 2 4 = q11EdgeS003G033082P01LogH2 := by
  have hBridge1 : q11EdgeS003G033082P01LogY = N3.frac (-23481501853) (2175541753699) := rfl
  have hInt2 : (2175541753699 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2175541753699 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4732981922087720380182601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-23481501853 : Int) * (-23481501853 : Int) * (4732981922087720380182601 : Int) = (551380929272442433609 : Int) * 2175541753699 * 2175541753699 := rfl
  have hBridge6 : (q11EdgeS003G033082P01LogY * q11EdgeS003G033082P01LogY) = N3.frac (551380929272442433609) (4732981922087720380182601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G033082P01LogY ^ 2) = (q11EdgeS003G033082P01LogY * q11EdgeS003G033082P01LogY) := pow_two q11EdgeS003G033082P01LogY
  have hBridge8 : (q11EdgeS003G033082P01LogY ^ 2) = N3.frac (551380929272442433609) (4732981922087720380182601) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G033082P01LogH2 = N3.frac (73480806124555807415051888069425261934865950533050603292763395269000358070368) (367373457768336690824800031541396831459784695497621811351089460196806828330465) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G033082P01LogH3 = N3.frac (2217911633809149709150847761307060151923248130232095) (15523974687242756217620304123941493472367321465764293) := rfl
  have hInt19 : (4732981922087720380182601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (15523974687242756217620304123941493472367321465764293 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (73474691553667338164960006308279366291956939099524362270217892039361365666093 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (551380929272442433609 : Int) * (2217911633809149709150847761307060151923248130232095 : Int) * (73474691553667338164960006308279366291956939099524362270217892039361365666093 : Int) = (1222914177693850018376352229179128581802286705248204509100645927798480855 : Int) * 4732981922087720380182601 * 15523974687242756217620304123941493472367321465764293 := rfl
  have hBridge23 : ((q11EdgeS003G033082P01LogY ^ 2) * q11EdgeS003G033082P01LogH3) = N3.frac (1222914177693850018376352229179128581802286705248204509100645927798480855) (73474691553667338164960006308279366291956939099524362270217892039361365666093) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (73474691553667338164960006308279366291956939099524362270217892039361365666093 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (367373457768336690824800031541396831459784695497621811351089460196806828330465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 73474691553667338164960006308279366291956939099524362270217892039361365666093 + (1222914177693850018376352229179128581802286705248204509100645927798480855 : Int) * 5) * (367373457768336690824800031541396831459784695497621811351089460196806828330465 : Int) = (73480806124555807415051888069425261934865950533050603292763395269000358070368 : Int) * 5 * 73474691553667338164960006308279366291956939099524362270217892039361365666093 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS003G033082P01LogY ^ 2) * q11EdgeS003G033082P01LogH3)) = N3.frac (73480806124555807415051888069425261934865950533050603292763395269000358070368) (367373457768336690824800031541396831459784695497621811351089460196806828330465) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (367373457768336690824800031541396831459784695497621811351089460196806828330465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (367373457768336690824800031541396831459784695497621811351089460196806828330465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (73480806124555807415051888069425261934865950533050603292763395269000358070368 : Int) * 367373457768336690824800031541396831459784695497621811351089460196806828330465 = (73480806124555807415051888069425261934865950533050603292763395269000358070368 : Int) * 367373457768336690824800031541396831459784695497621811351089460196806828330465 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS003G033082P01LogY ^ 2) * q11EdgeS003G033082P01LogH3)) = q11EdgeS003G033082P01LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G033082P01LogY ^ 2) 2 3 q11EdgeS003G033082P01LogH3 q11EdgeS003G033082P01LogH2 q11EdgeS003G033082P01LogH3_exact hBridge32
theorem q11EdgeS003G033082P01LogH1_exact : hsum (q11EdgeS003G033082P01LogY ^ 2) 1 5 = q11EdgeS003G033082P01LogH1 := by
  have hBridge1 : q11EdgeS003G033082P01LogY = N3.frac (-23481501853) (2175541753699) := rfl
  have hInt2 : (2175541753699 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2175541753699 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4732981922087720380182601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-23481501853 : Int) * (-23481501853 : Int) * (4732981922087720380182601 : Int) = (551380929272442433609 : Int) * 2175541753699 * 2175541753699 := rfl
  have hBridge6 : (q11EdgeS003G033082P01LogY * q11EdgeS003G033082P01LogY) = N3.frac (551380929272442433609) (4732981922087720380182601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G033082P01LogY ^ 2) = (q11EdgeS003G033082P01LogY * q11EdgeS003G033082P01LogY) := pow_two q11EdgeS003G033082P01LogY
  have hBridge8 : (q11EdgeS003G033082P01LogY ^ 2) = N3.frac (551380929272442433609) (4732981922087720380182601) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G033082P01LogH1 = N3.frac (579631160672629366116287990094610220447799179265888758020532866219272575660849006590918015140080611267) (1738771934272394161067517025799511018199364460148457698146224629686792401851227343142870279036671239465) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G033082P01LogH2 = N3.frac (73480806124555807415051888069425261934865950533050603292763395269000358070368) (367373457768336690824800031541396831459784695497621811351089460196806828330465) := rfl
  have hInt19 : (4732981922087720380182601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (367373457768336690824800031541396831459784695497621811351089460196806828330465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1738771934272394161067517025799511018199364460148457698146224629686792401851227343142870279036671239465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (551380929272442433609 : Int) * (73480806124555807415051888069425261934865950533050603292763395269000358070368 : Int) * (1738771934272394161067517025799511018199364460148457698146224629686792401851227343142870279036671239465 : Int) = (40515915164645760448981494773214381344359216402858638457989657008441710439892209961255461190198112 : Int) * 4732981922087720380182601 * 367373457768336690824800031541396831459784695497621811351089460196806828330465 := rfl
  have hBridge23 : ((q11EdgeS003G033082P01LogY ^ 2) * q11EdgeS003G033082P01LogH2) = N3.frac (40515915164645760448981494773214381344359216402858638457989657008441710439892209961255461190198112) (1738771934272394161067517025799511018199364460148457698146224629686792401851227343142870279036671239465) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1738771934272394161067517025799511018199364460148457698146224629686792401851227343142870279036671239465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1738771934272394161067517025799511018199364460148457698146224629686792401851227343142870279036671239465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1738771934272394161067517025799511018199364460148457698146224629686792401851227343142870279036671239465 + (40515915164645760448981494773214381344359216402858638457989657008441710439892209961255461190198112 : Int) * 3) * (1738771934272394161067517025799511018199364460148457698146224629686792401851227343142870279036671239465 : Int) = (579631160672629366116287990094610220447799179265888758020532866219272575660849006590918015140080611267 : Int) * 3 * 1738771934272394161067517025799511018199364460148457698146224629686792401851227343142870279036671239465 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS003G033082P01LogY ^ 2) * q11EdgeS003G033082P01LogH2)) = N3.frac (579631160672629366116287990094610220447799179265888758020532866219272575660849006590918015140080611267) (1738771934272394161067517025799511018199364460148457698146224629686792401851227343142870279036671239465) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1738771934272394161067517025799511018199364460148457698146224629686792401851227343142870279036671239465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1738771934272394161067517025799511018199364460148457698146224629686792401851227343142870279036671239465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (579631160672629366116287990094610220447799179265888758020532866219272575660849006590918015140080611267 : Int) * 1738771934272394161067517025799511018199364460148457698146224629686792401851227343142870279036671239465 = (579631160672629366116287990094610220447799179265888758020532866219272575660849006590918015140080611267 : Int) * 1738771934272394161067517025799511018199364460148457698146224629686792401851227343142870279036671239465 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS003G033082P01LogY ^ 2) * q11EdgeS003G033082P01LogH2)) = q11EdgeS003G033082P01LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G033082P01LogY ^ 2) 1 4 q11EdgeS003G033082P01LogH2 q11EdgeS003G033082P01LogH1 q11EdgeS003G033082P01LogH2_exact hBridge32
theorem q11EdgeS003G033082P01LogH0_exact : hsum (q11EdgeS003G033082P01LogY ^ 2) 0 6 = q11EdgeS003G033082P01LogH0 := by
  have hBridge1 : q11EdgeS003G033082P01LogY = N3.frac (-23481501853) (2175541753699) := rfl
  have hInt2 : (2175541753699 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2175541753699 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4732981922087720380182601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-23481501853 : Int) * (-23481501853 : Int) * (4732981922087720380182601 : Int) = (551380929272442433609 : Int) * 2175541753699 * 2175541753699 := rfl
  have hBridge6 : (q11EdgeS003G033082P01LogY * q11EdgeS003G033082P01LogY) = N3.frac (551380929272442433609) (4732981922087720380182601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G033082P01LogY ^ 2) = (q11EdgeS003G033082P01LogY * q11EdgeS003G033082P01LogY) := pow_two q11EdgeS003G033082P01LogY
  have hBridge8 : (q11EdgeS003G033082P01LogY ^ 2) = N3.frac (551380929272442433609) (4732981922087720380182601) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G033082P01LogH0 = N3.frac (8229895729112746461884896378256862000468255845732673544808309129541780008071637671045949622031908984195549492409129019482421068) (8229576131544739523116125237824990490942097568530591399144753800341613604349501822684236039248979490698212042613316001697548465) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G033082P01LogH1 = N3.frac (579631160672629366116287990094610220447799179265888758020532866219272575660849006590918015140080611267) (1738771934272394161067517025799511018199364460148457698146224629686792401851227343142870279036671239465) := rfl
  have hInt19 : (4732981922087720380182601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1738771934272394161067517025799511018199364460148457698146224629686792401851227343142870279036671239465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (8229576131544739523116125237824990490942097568530591399144753800341613604349501822684236039248979490698212042613316001697548465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (551380929272442433609 : Int) * (579631160672629366116287990094610220447799179265888758020532866219272575660849006590918015140080611267 : Int) * (8229576131544739523116125237824990490942097568530591399144753800341613604349501822684236039248979490698212042613316001697548465 : Int) = (319597568006938768771140431871509526158277202082145663555329200166403722135848361713582782929493497337449795813017784872603 : Int) * 4732981922087720380182601 * 1738771934272394161067517025799511018199364460148457698146224629686792401851227343142870279036671239465 := rfl
  have hBridge23 : ((q11EdgeS003G033082P01LogY ^ 2) * q11EdgeS003G033082P01LogH1) = N3.frac (319597568006938768771140431871509526158277202082145663555329200166403722135848361713582782929493497337449795813017784872603) (8229576131544739523116125237824990490942097568530591399144753800341613604349501822684236039248979490698212042613316001697548465) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (8229576131544739523116125237824990490942097568530591399144753800341613604349501822684236039248979490698212042613316001697548465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (8229576131544739523116125237824990490942097568530591399144753800341613604349501822684236039248979490698212042613316001697548465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 8229576131544739523116125237824990490942097568530591399144753800341613604349501822684236039248979490698212042613316001697548465 + (319597568006938768771140431871509526158277202082145663555329200166403722135848361713582782929493497337449795813017784872603 : Int) * 1) * (8229576131544739523116125237824990490942097568530591399144753800341613604349501822684236039248979490698212042613316001697548465 : Int) = (8229895729112746461884896378256862000468255845732673544808309129541780008071637671045949622031908984195549492409129019482421068 : Int) * 1 * 8229576131544739523116125237824990490942097568530591399144753800341613604349501822684236039248979490698212042613316001697548465 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS003G033082P01LogY ^ 2) * q11EdgeS003G033082P01LogH1)) = N3.frac (8229895729112746461884896378256862000468255845732673544808309129541780008071637671045949622031908984195549492409129019482421068) (8229576131544739523116125237824990490942097568530591399144753800341613604349501822684236039248979490698212042613316001697548465) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (8229576131544739523116125237824990490942097568530591399144753800341613604349501822684236039248979490698212042613316001697548465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (8229576131544739523116125237824990490942097568530591399144753800341613604349501822684236039248979490698212042613316001697548465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (8229895729112746461884896378256862000468255845732673544808309129541780008071637671045949622031908984195549492409129019482421068 : Int) * 8229576131544739523116125237824990490942097568530591399144753800341613604349501822684236039248979490698212042613316001697548465 = (8229895729112746461884896378256862000468255845732673544808309129541780008071637671045949622031908984195549492409129019482421068 : Int) * 8229576131544739523116125237824990490942097568530591399144753800341613604349501822684236039248979490698212042613316001697548465 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS003G033082P01LogY ^ 2) * q11EdgeS003G033082P01LogH1)) = q11EdgeS003G033082P01LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G033082P01LogY ^ 2) 0 5 q11EdgeS003G033082P01LogH1 q11EdgeS003G033082P01LogH0 q11EdgeS003G033082P01LogH1_exact hBridge32
theorem q11EdgeS003G033082P01LogP0_exact : (q11EdgeS003G033082P01LogY ^ 2) ^ (0 : Nat) = q11EdgeS003G033082P01LogP0 := by
  have hBridge1 : q11EdgeS003G033082P01LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS003G033082P01LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS003G033082P01LogP1_exact : (q11EdgeS003G033082P01LogY ^ 2) ^ (1 : Nat) = q11EdgeS003G033082P01LogP1 := by
  have hBridge1 : q11EdgeS003G033082P01LogP1 = N3.frac (551380929272442433609) (4732981922087720380182601) := rfl
  have hBridge2 : q11EdgeS003G033082P01LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS003G033082P01LogY = N3.frac (-23481501853) (2175541753699) := rfl
  have hInt4 : (2175541753699 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2175541753699 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4732981922087720380182601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-23481501853 : Int) * (-23481501853 : Int) * (4732981922087720380182601 : Int) = (551380929272442433609 : Int) * 2175541753699 * 2175541753699 := rfl
  have hBridge8 : (q11EdgeS003G033082P01LogY * q11EdgeS003G033082P01LogY) = N3.frac (551380929272442433609) (4732981922087720380182601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G033082P01LogY ^ 2) = (q11EdgeS003G033082P01LogY * q11EdgeS003G033082P01LogY) := pow_two q11EdgeS003G033082P01LogY
  have hBridge10 : (q11EdgeS003G033082P01LogY ^ 2) = N3.frac (551380929272442433609) (4732981922087720380182601) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4732981922087720380182601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4732981922087720380182601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (551380929272442433609 : Int) * (4732981922087720380182601 : Int) = (551380929272442433609 : Int) * 1 * 4732981922087720380182601 := rfl
  have hBridge15 : (q11EdgeS003G033082P01LogP0 * (q11EdgeS003G033082P01LogY ^ 2)) = N3.frac (551380929272442433609) (4732981922087720380182601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (4732981922087720380182601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (4732981922087720380182601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (551380929272442433609 : Int) * 4732981922087720380182601 = (551380929272442433609 : Int) * 4732981922087720380182601 := rfl
  have hBridge19 : (q11EdgeS003G033082P01LogP0 * (q11EdgeS003G033082P01LogY ^ 2)) = q11EdgeS003G033082P01LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G033082P01LogY ^ 2) 0 q11EdgeS003G033082P01LogP0 q11EdgeS003G033082P01LogP1 q11EdgeS003G033082P01LogP0_exact hBridge19
theorem q11EdgeS003G033082P01LogP2_exact : (q11EdgeS003G033082P01LogY ^ 2) ^ (2 : Nat) = q11EdgeS003G033082P01LogP2 := by
  have hBridge1 : q11EdgeS003G033082P01LogP2 = N3.frac (304020929165342165358927365152794372764881) (22401117874809172031198130048977624058250103125201) := rfl
  have hBridge2 : q11EdgeS003G033082P01LogP1 = N3.frac (551380929272442433609) (4732981922087720380182601) := rfl
  have hBridge3 : q11EdgeS003G033082P01LogY = N3.frac (-23481501853) (2175541753699) := rfl
  have hInt4 : (2175541753699 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2175541753699 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4732981922087720380182601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-23481501853 : Int) * (-23481501853 : Int) * (4732981922087720380182601 : Int) = (551380929272442433609 : Int) * 2175541753699 * 2175541753699 := rfl
  have hBridge8 : (q11EdgeS003G033082P01LogY * q11EdgeS003G033082P01LogY) = N3.frac (551380929272442433609) (4732981922087720380182601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G033082P01LogY ^ 2) = (q11EdgeS003G033082P01LogY * q11EdgeS003G033082P01LogY) := pow_two q11EdgeS003G033082P01LogY
  have hBridge10 : (q11EdgeS003G033082P01LogY ^ 2) = N3.frac (551380929272442433609) (4732981922087720380182601) := hBridge9.trans hBridge8
  have hInt11 : (4732981922087720380182601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4732981922087720380182601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (22401117874809172031198130048977624058250103125201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (551380929272442433609 : Int) * (551380929272442433609 : Int) * (22401117874809172031198130048977624058250103125201 : Int) = (304020929165342165358927365152794372764881 : Int) * 4732981922087720380182601 * 4732981922087720380182601 := rfl
  have hBridge15 : (q11EdgeS003G033082P01LogP1 * (q11EdgeS003G033082P01LogY ^ 2)) = N3.frac (304020929165342165358927365152794372764881) (22401117874809172031198130048977624058250103125201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (22401117874809172031198130048977624058250103125201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (22401117874809172031198130048977624058250103125201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (304020929165342165358927365152794372764881 : Int) * 22401117874809172031198130048977624058250103125201 = (304020929165342165358927365152794372764881 : Int) * 22401117874809172031198130048977624058250103125201 := rfl
  have hBridge19 : (q11EdgeS003G033082P01LogP1 * (q11EdgeS003G033082P01LogY ^ 2)) = q11EdgeS003G033082P01LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G033082P01LogY ^ 2) 1 q11EdgeS003G033082P01LogP1 q11EdgeS003G033082P01LogP2 q11EdgeS003G033082P01LogP1_exact hBridge19
theorem q11EdgeS003G033082P01LogP3_exact : (q11EdgeS003G033082P01LogY ^ 2) ^ (3 : Nat) = q11EdgeS003G033082P01LogP3 := by
  have hBridge1 : q11EdgeS003G033082P01LogP3 = N3.frac (167631342441457759548352213711037856537165865397273889609285529) (106024085936027904999942289045136170695464558585172239928164346377144827801) := rfl
  have hBridge2 : q11EdgeS003G033082P01LogP2 = N3.frac (304020929165342165358927365152794372764881) (22401117874809172031198130048977624058250103125201) := rfl
  have hBridge3 : q11EdgeS003G033082P01LogY = N3.frac (-23481501853) (2175541753699) := rfl
  have hInt4 : (2175541753699 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2175541753699 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4732981922087720380182601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-23481501853 : Int) * (-23481501853 : Int) * (4732981922087720380182601 : Int) = (551380929272442433609 : Int) * 2175541753699 * 2175541753699 := rfl
  have hBridge8 : (q11EdgeS003G033082P01LogY * q11EdgeS003G033082P01LogY) = N3.frac (551380929272442433609) (4732981922087720380182601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G033082P01LogY ^ 2) = (q11EdgeS003G033082P01LogY * q11EdgeS003G033082P01LogY) := pow_two q11EdgeS003G033082P01LogY
  have hBridge10 : (q11EdgeS003G033082P01LogY ^ 2) = N3.frac (551380929272442433609) (4732981922087720380182601) := hBridge9.trans hBridge8
  have hInt11 : (22401117874809172031198130048977624058250103125201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4732981922087720380182601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (106024085936027904999942289045136170695464558585172239928164346377144827801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (304020929165342165358927365152794372764881 : Int) * (551380929272442433609 : Int) * (106024085936027904999942289045136170695464558585172239928164346377144827801 : Int) = (167631342441457759548352213711037856537165865397273889609285529 : Int) * 22401117874809172031198130048977624058250103125201 * 4732981922087720380182601 := rfl
  have hBridge15 : (q11EdgeS003G033082P01LogP2 * (q11EdgeS003G033082P01LogY ^ 2)) = N3.frac (167631342441457759548352213711037856537165865397273889609285529) (106024085936027904999942289045136170695464558585172239928164346377144827801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (106024085936027904999942289045136170695464558585172239928164346377144827801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (106024085936027904999942289045136170695464558585172239928164346377144827801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (167631342441457759548352213711037856537165865397273889609285529 : Int) * 106024085936027904999942289045136170695464558585172239928164346377144827801 = (167631342441457759548352213711037856537165865397273889609285529 : Int) * 106024085936027904999942289045136170695464558585172239928164346377144827801 := rfl
  have hBridge19 : (q11EdgeS003G033082P01LogP2 * (q11EdgeS003G033082P01LogY ^ 2)) = q11EdgeS003G033082P01LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G033082P01LogY ^ 2) 2 q11EdgeS003G033082P01LogP2 q11EdgeS003G033082P01LogP3 q11EdgeS003G033082P01LogP2_exact hBridge19
theorem q11EdgeS003G033082P01LogP4_exact : (q11EdgeS003G033082P01LogY ^ 2) ^ (4 : Nat) = q11EdgeS003G033082P01LogP4 := by
  have hBridge1 : q11EdgeS003G033082P01LogP4 = N3.frac (92428725370557998457923463640128424700948848629950309244729124085743408684506944161) (501810082041094995979081392727131606983943567142412034097034525162133449307713518944551307081290401) := rfl
  have hBridge2 : q11EdgeS003G033082P01LogP3 = N3.frac (167631342441457759548352213711037856537165865397273889609285529) (106024085936027904999942289045136170695464558585172239928164346377144827801) := rfl
  have hBridge3 : q11EdgeS003G033082P01LogY = N3.frac (-23481501853) (2175541753699) := rfl
  have hInt4 : (2175541753699 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2175541753699 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4732981922087720380182601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-23481501853 : Int) * (-23481501853 : Int) * (4732981922087720380182601 : Int) = (551380929272442433609 : Int) * 2175541753699 * 2175541753699 := rfl
  have hBridge8 : (q11EdgeS003G033082P01LogY * q11EdgeS003G033082P01LogY) = N3.frac (551380929272442433609) (4732981922087720380182601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G033082P01LogY ^ 2) = (q11EdgeS003G033082P01LogY * q11EdgeS003G033082P01LogY) := pow_two q11EdgeS003G033082P01LogY
  have hBridge10 : (q11EdgeS003G033082P01LogY ^ 2) = N3.frac (551380929272442433609) (4732981922087720380182601) := hBridge9.trans hBridge8
  have hInt11 : (106024085936027904999942289045136170695464558585172239928164346377144827801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4732981922087720380182601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (501810082041094995979081392727131606983943567142412034097034525162133449307713518944551307081290401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (167631342441457759548352213711037856537165865397273889609285529 : Int) * (551380929272442433609 : Int) * (501810082041094995979081392727131606983943567142412034097034525162133449307713518944551307081290401 : Int) = (92428725370557998457923463640128424700948848629950309244729124085743408684506944161 : Int) * 106024085936027904999942289045136170695464558585172239928164346377144827801 * 4732981922087720380182601 := rfl
  have hBridge15 : (q11EdgeS003G033082P01LogP3 * (q11EdgeS003G033082P01LogY ^ 2)) = N3.frac (92428725370557998457923463640128424700948848629950309244729124085743408684506944161) (501810082041094995979081392727131606983943567142412034097034525162133449307713518944551307081290401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (501810082041094995979081392727131606983943567142412034097034525162133449307713518944551307081290401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (501810082041094995979081392727131606983943567142412034097034525162133449307713518944551307081290401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (92428725370557998457923463640128424700948848629950309244729124085743408684506944161 : Int) * 501810082041094995979081392727131606983943567142412034097034525162133449307713518944551307081290401 = (92428725370557998457923463640128424700948848629950309244729124085743408684506944161 : Int) * 501810082041094995979081392727131606983943567142412034097034525162133449307713518944551307081290401 := rfl
  have hBridge19 : (q11EdgeS003G033082P01LogP3 * (q11EdgeS003G033082P01LogY ^ 2)) = q11EdgeS003G033082P01LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G033082P01LogY ^ 2) 3 q11EdgeS003G033082P01LogP3 q11EdgeS003G033082P01LogP4 q11EdgeS003G033082P01LogP3_exact hBridge19
theorem q11EdgeS003G033082P01LogP5_exact : (q11EdgeS003G033082P01LogY ^ 2) ^ (5 : Nat) = q11EdgeS003G033082P01LogP5 := by
  have hBridge1 : q11EdgeS003G033082P01LogP5 = N3.frac (50963436486285645313443148210948470113694737153884391107366260527129609658008978222381442730482712707049) (2375058046621858448229761973398265653951543309821238499031674978453568139783406009432679953607209088224592220090423088513001) := rfl
  have hBridge2 : q11EdgeS003G033082P01LogP4 = N3.frac (92428725370557998457923463640128424700948848629950309244729124085743408684506944161) (501810082041094995979081392727131606983943567142412034097034525162133449307713518944551307081290401) := rfl
  have hBridge3 : q11EdgeS003G033082P01LogY = N3.frac (-23481501853) (2175541753699) := rfl
  have hInt4 : (2175541753699 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2175541753699 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4732981922087720380182601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-23481501853 : Int) * (-23481501853 : Int) * (4732981922087720380182601 : Int) = (551380929272442433609 : Int) * 2175541753699 * 2175541753699 := rfl
  have hBridge8 : (q11EdgeS003G033082P01LogY * q11EdgeS003G033082P01LogY) = N3.frac (551380929272442433609) (4732981922087720380182601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G033082P01LogY ^ 2) = (q11EdgeS003G033082P01LogY * q11EdgeS003G033082P01LogY) := pow_two q11EdgeS003G033082P01LogY
  have hBridge10 : (q11EdgeS003G033082P01LogY ^ 2) = N3.frac (551380929272442433609) (4732981922087720380182601) := hBridge9.trans hBridge8
  have hInt11 : (501810082041094995979081392727131606983943567142412034097034525162133449307713518944551307081290401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4732981922087720380182601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2375058046621858448229761973398265653951543309821238499031674978453568139783406009432679953607209088224592220090423088513001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (92428725370557998457923463640128424700948848629950309244729124085743408684506944161 : Int) * (551380929272442433609 : Int) * (2375058046621858448229761973398265653951543309821238499031674978453568139783406009432679953607209088224592220090423088513001 : Int) = (50963436486285645313443148210948470113694737153884391107366260527129609658008978222381442730482712707049 : Int) * 501810082041094995979081392727131606983943567142412034097034525162133449307713518944551307081290401 * 4732981922087720380182601 := rfl
  have hBridge15 : (q11EdgeS003G033082P01LogP4 * (q11EdgeS003G033082P01LogY ^ 2)) = N3.frac (50963436486285645313443148210948470113694737153884391107366260527129609658008978222381442730482712707049) (2375058046621858448229761973398265653951543309821238499031674978453568139783406009432679953607209088224592220090423088513001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (2375058046621858448229761973398265653951543309821238499031674978453568139783406009432679953607209088224592220090423088513001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2375058046621858448229761973398265653951543309821238499031674978453568139783406009432679953607209088224592220090423088513001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (50963436486285645313443148210948470113694737153884391107366260527129609658008978222381442730482712707049 : Int) * 2375058046621858448229761973398265653951543309821238499031674978453568139783406009432679953607209088224592220090423088513001 = (50963436486285645313443148210948470113694737153884391107366260527129609658008978222381442730482712707049 : Int) * 2375058046621858448229761973398265653951543309821238499031674978453568139783406009432679953607209088224592220090423088513001 := rfl
  have hBridge19 : (q11EdgeS003G033082P01LogP4 * (q11EdgeS003G033082P01LogY ^ 2)) = q11EdgeS003G033082P01LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G033082P01LogY ^ 2) 4 q11EdgeS003G033082P01LogP4 q11EdgeS003G033082P01LogP5 q11EdgeS003G033082P01LogP4_exact hBridge19
theorem q11EdgeS003G033082P01LogP6_exact : (q11EdgeS003G033082P01LogY ^ 2) ^ (6 : Nat) = q11EdgeS003G033082P01LogP6 := by
  have hBridge1 : q11EdgeS003G033082P01LogP6 = N3.frac (28100266968725277533692144411554912324075015490189990636118801313434776301149468725187644729570937799825954605733417848809841) (11241106798570230200319851436213159268427410869994041454968514711522833654298151330549329185169027294118321597676962424873713906633787429045942495601) := rfl
  have hBridge2 : q11EdgeS003G033082P01LogP5 = N3.frac (50963436486285645313443148210948470113694737153884391107366260527129609658008978222381442730482712707049) (2375058046621858448229761973398265653951543309821238499031674978453568139783406009432679953607209088224592220090423088513001) := rfl
  have hBridge3 : q11EdgeS003G033082P01LogY = N3.frac (-23481501853) (2175541753699) := rfl
  have hInt4 : (2175541753699 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2175541753699 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4732981922087720380182601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-23481501853 : Int) * (-23481501853 : Int) * (4732981922087720380182601 : Int) = (551380929272442433609 : Int) * 2175541753699 * 2175541753699 := rfl
  have hBridge8 : (q11EdgeS003G033082P01LogY * q11EdgeS003G033082P01LogY) = N3.frac (551380929272442433609) (4732981922087720380182601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G033082P01LogY ^ 2) = (q11EdgeS003G033082P01LogY * q11EdgeS003G033082P01LogY) := pow_two q11EdgeS003G033082P01LogY
  have hBridge10 : (q11EdgeS003G033082P01LogY ^ 2) = N3.frac (551380929272442433609) (4732981922087720380182601) := hBridge9.trans hBridge8
  have hInt11 : (2375058046621858448229761973398265653951543309821238499031674978453568139783406009432679953607209088224592220090423088513001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4732981922087720380182601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (11241106798570230200319851436213159268427410869994041454968514711522833654298151330549329185169027294118321597676962424873713906633787429045942495601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (50963436486285645313443148210948470113694737153884391107366260527129609658008978222381442730482712707049 : Int) * (551380929272442433609 : Int) * (11241106798570230200319851436213159268427410869994041454968514711522833654298151330549329185169027294118321597676962424873713906633787429045942495601 : Int) = (28100266968725277533692144411554912324075015490189990636118801313434776301149468725187644729570937799825954605733417848809841 : Int) * 2375058046621858448229761973398265653951543309821238499031674978453568139783406009432679953607209088224592220090423088513001 * 4732981922087720380182601 := rfl
  have hBridge15 : (q11EdgeS003G033082P01LogP5 * (q11EdgeS003G033082P01LogY ^ 2)) = N3.frac (28100266968725277533692144411554912324075015490189990636118801313434776301149468725187644729570937799825954605733417848809841) (11241106798570230200319851436213159268427410869994041454968514711522833654298151330549329185169027294118321597676962424873713906633787429045942495601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (11241106798570230200319851436213159268427410869994041454968514711522833654298151330549329185169027294118321597676962424873713906633787429045942495601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (11241106798570230200319851436213159268427410869994041454968514711522833654298151330549329185169027294118321597676962424873713906633787429045942495601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (28100266968725277533692144411554912324075015490189990636118801313434776301149468725187644729570937799825954605733417848809841 : Int) * 11241106798570230200319851436213159268427410869994041454968514711522833654298151330549329185169027294118321597676962424873713906633787429045942495601 = (28100266968725277533692144411554912324075015490189990636118801313434776301149468725187644729570937799825954605733417848809841 : Int) * 11241106798570230200319851436213159268427410869994041454968514711522833654298151330549329185169027294118321597676962424873713906633787429045942495601 := rfl
  have hBridge19 : (q11EdgeS003G033082P01LogP5 * (q11EdgeS003G033082P01LogY ^ 2)) = q11EdgeS003G033082P01LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G033082P01LogY ^ 2) 5 q11EdgeS003G033082P01LogP5 q11EdgeS003G033082P01LogP6 q11EdgeS003G033082P01LogP5_exact hBridge19
def q11EdgeS003G033082P01LogPositive : QI := ⟨((1500510900621 : Rat) / 1099511627776), ((1500510900623 : Rat) / 1099511627776)⟩
theorem q11EdgeS003G033082P01LogPositive_exact : logPos q11EdgeS003G033082P01LogArgument q11EdgeS003G033082P01LogK = q11EdgeS003G033082P01LogPositive := by
  refine q11LogPos082_exact q11EdgeS003G033082P01LogArgument q11EdgeS003G033082P01LogK q11EdgeS003G033082P01LogDown q11EdgeS003G033082P01LogUp q11EdgeS003G033082P01LogY q11EdgeS003G033082P01LogH0 q11EdgeS003G033082P01LogP6 q11EdgeS003G033082P01LogPositive
    q11EdgeS003G033082P01LogDown_exact q11EdgeS003G033082P01LogUp_exact q11EdgeS003G033082P01LogY_exact q11EdgeS003G033082P01LogH0_exact q11EdgeS003G033082P01LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G033082P01LogDown = N3.frac (1076030125923) (1099511627776) := rfl
  have hBridge5 : q11EdgeS003G033082P01LogUp = N3.frac (269007531481) (274877906944) := rfl
  have hBridge6 : q11EdgeS003G033082P01LogY = N3.frac (-23481501853) (2175541753699) := rfl
  have hBridge7 : q11EdgeS003G033082P01LogH0 = N3.frac (8229895729112746461884896378256862000468255845732673544808309129541780008071637671045949622031908984195549492409129019482421068) (8229576131544739523116125237824990490942097568530591399144753800341613604349501822684236039248979490698212042613316001697548465) := rfl
  have hBridge8 : q11EdgeS003G033082P01LogP6 = N3.frac (28100266968725277533692144411554912324075015490189990636118801313434776301149468725187644729570937799825954605733417848809841) (11241106798570230200319851436213159268427410869994041454968514711522833654298151330549329185169027294118321597676962424873713906633787429045942495601) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt11 : (0 : Int) * 1099511627776 < (1076030125923 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1076030125922 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS003G033082P01LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (2175541753699 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2175541753698 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-23481501853 : Int) * 1 < (0 : Int) * 2175541753699 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 23481501852 rfl
  have hBridge16 : q11EdgeS003G033082P01LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS003G033082P01LogY) = N3.frac (23481501853) (2175541753699) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-23481501853) (2175541753699))
  have hInt18 : (2175541753699 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (8229576131544739523116125237824990490942097568530591399144753800341613604349501822684236039248979490698212042613316001697548465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (17903786489420274935998212049123493261112169918906606647024983771550788966093951529439459812349782636089672085150734413262743448535145522035 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-23481501853 : Int) * (8229895729112746461884896378256862000468255845732673544808309129541780008071637671045949622031908984195549492409129019482421068 : Int) * (17903786489420274935998212049123493261112169918906606647024983771550788966093951529439459812349782636089672085150734413262743448535145522035 : Int) = (-193250311813157742090669388178751493973960636509249855985060389355132124300452514929410070497886920437515143120358172505092543409168239004 : Int) * 2175541753699 * 8229576131544739523116125237824990490942097568530591399144753800341613604349501822684236039248979490698212042613316001697548465 := rfl
  have hBridge22 : (q11EdgeS003G033082P01LogY * q11EdgeS003G033082P01LogH0) = N3.frac (-193250311813157742090669388178751493973960636509249855985060389355132124300452514929410070497886920437515143120358172505092543409168239004) (17903786489420274935998212049123493261112169918906606647024983771550788966093951529439459812349782636089672085150734413262743448535145522035) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (17903786489420274935998212049123493261112169918906606647024983771550788966093951529439459812349782636089672085150734413262743448535145522035 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (17903786489420274935998212049123493261112169918906606647024983771550788966093951529439459812349782636089672085150734413262743448535145522035 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-193250311813157742090669388178751493973960636509249855985060389355132124300452514929410070497886920437515143120358172505092543409168239004 : Int) * (17903786489420274935998212049123493261112169918906606647024983771550788966093951529439459812349782636089672085150734413262743448535145522035 : Int) = (-386500623626315484181338776357502987947921273018499711970120778710264248600905029858820140995773840875030286240716345010185086818336478008 : Int) * 1 * 17903786489420274935998212049123493261112169918906606647024983771550788966093951529439459812349782636089672085150734413262743448535145522035 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS003G033082P01LogY * q11EdgeS003G033082P01LogH0)) = N3.frac (-386500623626315484181338776357502987947921273018499711970120778710264248600905029858820140995773840875030286240716345010185086818336478008) (17903786489420274935998212049123493261112169918906606647024983771550788966093951529439459812349782636089672085150734413262743448535145522035) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (2175541753699 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (11241106798570230200319851436213159268427410869994041454968514711522833654298151330549329185169027294118321597676962424873713906633787429045942495601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (24455497198079230155817981664262320350415765325988852244622708032335666611153656854676977848530668341184170036616606358301087091045274253152990267320108132978099 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (23481501853 : Int) * (28100266968725277533692144411554912324075015490189990636118801313434776301149468725187644729570937799825954605733417848809841 : Int) * (24455497198079230155817981664262320350415765325988852244622708032335666611153656854676977848530668341184170036616606358301087091045274253152990267320108132978099 : Int) = (659836470895917297455331358931470268349020012743899968444076281769557533510081735900459227490125659841560896152023135640851555286135373 : Int) * 2175541753699 * 11241106798570230200319851436213159268427410869994041454968514711522833654298151330549329185169027294118321597676962424873713906633787429045942495601 := rfl
  have hBridge32 : ((-q11EdgeS003G033082P01LogY) * q11EdgeS003G033082P01LogP6) = N3.frac (659836470895917297455331358931470268349020012743899968444076281769557533510081735900459227490125659841560896152023135640851555286135373) (24455497198079230155817981664262320350415765325988852244622708032335666611153656854676977848530668341184170036616606358301087091045274253152990267320108132978099) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (2175541753699 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (2175541753699 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (4732981922087720380182601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-23481501853 : Int) * (-23481501853 : Int) * (4732981922087720380182601 : Int) = (551380929272442433609 : Int) * 2175541753699 * 2175541753699 := rfl
  have hBridge37 : (q11EdgeS003G033082P01LogY * q11EdgeS003G033082P01LogY) = N3.frac (551380929272442433609) (4732981922087720380182601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS003G033082P01LogY ^ 2) = (q11EdgeS003G033082P01LogY * q11EdgeS003G033082P01LogY) := pow_two q11EdgeS003G033082P01LogY
  have hBridge39 : (q11EdgeS003G033082P01LogY ^ 2) = N3.frac (551380929272442433609) (4732981922087720380182601) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (4732981922087720380182601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (4732981922087720380182601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 4732981922087720380182601 - (551380929272442433609 : Int) * 1) * (4732981922087720380182601 : Int) = (4732430541158447937748992 : Int) * 1 * 4732981922087720380182601 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS003G033082P01LogY ^ 2)) = N3.frac (4732430541158447937748992) (4732981922087720380182601) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (24455497198079230155817981664262320350415765325988852244622708032335666611153656854676977848530668341184170036616606358301087091045274253152990267320108132978099 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (4732981922087720380182601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (24452648191893939549460798488465167702519553695690865147741926545832500325430899896310037034290493056086985008744821590468404164361613387704753446436210535825408 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (4732430541158447937748992 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (659836470895917297455331358931470268349020012743899968444076281769557533510081735900459227490125659841560896152023135640851555286135373 : Int) * 4732981922087720380182601 * (24452648191893939549460798488465167702519553695690865147741926545832500325430899896310037034290493056086985008744821590468404164361613387704753446436210535825408 : Int) = (659836470895917297455331358931470268349020012743899968444076281769557533510081735900459227490125659841560896152023135640851555286135373 : Int) * 24455497198079230155817981664262320350415765325988852244622708032335666611153656854676977848530668341184170036616606358301087091045274253152990267320108132978099 * (4732430541158447937748992 : Int) := rfl
  have hBridge50 : (((-q11EdgeS003G033082P01LogY) * q11EdgeS003G033082P01LogP6) / ((1 : Rat) - (q11EdgeS003G033082P01LogY ^ 2))) = N3.frac (659836470895917297455331358931470268349020012743899968444076281769557533510081735900459227490125659841560896152023135640851555286135373) (24452648191893939549460798488465167702519553695690865147741926545832500325430899896310037034290493056086985008744821590468404164361613387704753446436210535825408) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (24452648191893939549460798488465167702519553695690865147741926545832500325430899896310037034290493056086985008744821590468404164361613387704753446436210535825408 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (12226324095946969774730399244232583851259776847845432573870963272916250162715449948155018517145246528043492504372410795234202082180806693852376723218105267912704 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (659836470895917297455331358931470268349020012743899968444076281769557533510081735900459227490125659841560896152023135640851555286135373 : Int) * (12226324095946969774730399244232583851259776847845432573870963272916250162715449948155018517145246528043492504372410795234202082180806693852376723218105267912704 : Int) = (659836470895917297455331358931470268349020012743899968444076281769557533510081735900459227490125659841560896152023135640851555286135373 : Int) * 1 * 24452648191893939549460798488465167702519553695690865147741926545832500325430899896310037034290493056086985008744821590468404164361613387704753446436210535825408 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS003G033082P01LogY) * q11EdgeS003G033082P01LogP6) / ((1 : Rat) - (q11EdgeS003G033082P01LogY ^ 2)))) = N3.frac (659836470895917297455331358931470268349020012743899968444076281769557533510081735900459227490125659841560896152023135640851555286135373) (12226324095946969774730399244232583851259776847845432573870963272916250162715449948155018517145246528043492504372410795234202082180806693852376723218105267912704) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge61 : (q11EdgeS003G033082P01LogK : Rat) = (2 : Rat) := by simp only [q11EdgeS003G033082P01LogK, Int.cast_ofNat]
  have hBridge62 : (q11EdgeS003G033082P01LogK : Rat) = N3.frac (2) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (2 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS003G033082P01LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((269007531481 : Int) * 1099511627776 - (1076030125923 : Int) * 274877906944) * (1099511627776 : Int) = (1 : Int) * 274877906944 * 1099511627776 := rfl
  have hBridge71 : (q11EdgeS003G033082P01LogUp - q11EdgeS003G033082P01LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (1076030125923 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (1076030125923 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 1099511627776 * (1076030125923 : Int) = (1 : Int) * 1099511627776 * (1076030125923 : Int) := rfl
  have hBridge77 : ((q11EdgeS003G033082P01LogUp - q11EdgeS003G033082P01LogDown) / q11EdgeS003G033082P01LogDown) = N3.frac (1) (1076030125923) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (17903786489420274935998212049123493261112169918906606647024983771550788966093951529439459812349782636089672085150734413262743448535145522035 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (12226324095946969774730399244232583851259776847845432573870963272916250162715449948155018517145246528043492504372410795234202082180806693852376723218105267912704 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (14121404330818750089813611127088634348205042259261474622820962580218268937936344690119046387302759739890233842550134468495503404918831731399495115316911584439173120 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-386500623626315484181338776357502987947921273018499711970120778710264248600905029858820140995773840875030286240716345010185086818336478008 : Int) * 12226324095946969774730399244232583851259776847845432573870963272916250162715449948155018517145246528043492504372410795234202082180806693852376723218105267912704 - (659836470895917297455331358931470268349020012743899968444076281769557533510081735900459227490125659841560896152023135640851555286135373 : Int) * 17903786489420274935998212049123493261112169918906606647024983771550788966093951529439459812349782636089672085150734413262743448535145522035) * (14121404330818750089813611127088634348205042259261474622820962580218268937936344690119046387302759739890233842550134468495503404918831731399495115316911584439173120 : Int) = (-304847892570993632565543933773228288918378155172651259518891167275546235796920065699409465818362669011857364489651013284491206226648848089360648447955179625050471 : Int) * 17903786489420274935998212049123493261112169918906606647024983771550788966093951529439459812349782636089672085150734413262743448535145522035 * 12226324095946969774730399244232583851259776847845432573870963272916250162715449948155018517145246528043492504372410795234202082180806693852376723218105267912704 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS003G033082P01LogY * q11EdgeS003G033082P01LogH0)) - ((2 : Rat) * (((-q11EdgeS003G033082P01LogY) * q11EdgeS003G033082P01LogP6) / ((1 : Rat) - (q11EdgeS003G033082P01LogY ^ 2))))) = N3.frac (-304847892570993632565543933773228288918378155172651259518891167275546235796920065699409465818362669011857364489651013284491206226648848089360648447955179625050471) (14121404330818750089813611127088634348205042259261474622820962580218268937936344690119046387302759739890233842550134468495503404918831731399495115316911584439173120) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (2 : Int) * (693147180559945309417 : Int) * (500000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS003G033082P01LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (14121404330818750089813611127088634348205042259261474622820962580218268937936344690119046387302759739890233842550134468495503404918831731399495115316911584439173120 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (1346722062188982972127305138310302195377830720831057989389511354467226880830416172992615355234409307469390281920445868348646488658793614520978461772624166912000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-304847892570993632565543933773228288918378155172651259518891167275546235796920065699409465818362669011857364489651013284491206226648848089360648447955179625050471 : Int) * 500000000000000000000 + (693147180559945309417 : Int) * 14121404330818750089813611127088634348205042259261474622820962580218268937936344690119046387302759739890233842550134468495503404918831731399495115316911584439173120) * (1346722062188982972127305138310302195377830720831057989389511354467226880830416172992615355234409307469390281920445868348646488658793614520978461772624166912000000000000000000000 : Int) = (1837880640252784922984914428607439687054831218088386706182898600637287338693200987331995512332456359352062270711939169959913507458349878694505585096428414923577813591275427836233 : Int) * 14121404330818750089813611127088634348205042259261474622820962580218268937936344690119046387302759739890233842550134468495503404918831731399495115316911584439173120 * 500000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS003G033082P01LogY * q11EdgeS003G033082P01LogH0)) - ((2 : Rat) * (((-q11EdgeS003G033082P01LogY) * q11EdgeS003G033082P01LogP6) / ((1 : Rat) - (q11EdgeS003G033082P01LogY ^ 2))))) + ((q11EdgeS003G033082P01LogK : Rat) * L2.lo)) = N3.frac (1837880640252784922984914428607439687054831218088386706182898600637287338693200987331995512332456359352062270711939169959913507458349878694505585096428414923577813591275427836233) (1346722062188982972127305138310302195377830720831057989389511354467226880830416172992615355234409307469390281920445868348646488658793614520978461772624166912000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (17903786489420274935998212049123493261112169918906606647024983771550788966093951529439459812349782636089672085150734413262743448535145522035 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (12226324095946969774730399244232583851259776847845432573870963272916250162715449948155018517145246528043492504372410795234202082180806693852376723218105267912704 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (14121404330818750089813611127088634348205042259261474622820962580218268937936344690119046387302759739890233842550134468495503404918831731399495115316911584439173120 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-386500623626315484181338776357502987947921273018499711970120778710264248600905029858820140995773840875030286240716345010185086818336478008 : Int) * 12226324095946969774730399244232583851259776847845432573870963272916250162715449948155018517145246528043492504372410795234202082180806693852376723218105267912704 + (659836470895917297455331358931470268349020012743899968444076281769557533510081735900459227490125659841560896152023135640851555286135373 : Int) * 17903786489420274935998212049123493261112169918906606647024983771550788966093951529439459812349782636089672085150734413262743448535145522035) * (14121404330818750089813611127088634348205042259261474622820962580218268937936344690119046387302759739890233842550134468495503404918831731399495115316911584439173120 : Int) = (-304847892570993632565542409550980519349421033357212127822571281039316797387992959883198578140460260723047434428835511094216972220978736915917318080862468652338841 : Int) * 17903786489420274935998212049123493261112169918906606647024983771550788966093951529439459812349782636089672085150734413262743448535145522035 * 12226324095946969774730399244232583851259776847845432573870963272916250162715449948155018517145246528043492504372410795234202082180806693852376723218105267912704 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS003G033082P01LogY * q11EdgeS003G033082P01LogH0)) + ((2 : Rat) * (((-q11EdgeS003G033082P01LogY) * q11EdgeS003G033082P01LogP6) / ((1 : Rat) - (q11EdgeS003G033082P01LogY ^ 2))))) = N3.frac (-304847892570993632565542409550980519349421033357212127822571281039316797387992959883198578140460260723047434428835511094216972220978736915917318080862468652338841) (14121404330818750089813611127088634348205042259261474622820962580218268937936344690119046387302759739890233842550134468495503404918831731399495115316911584439173120) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (14121404330818750089813611127088634348205042259261474622820962580218268937936344690119046387302759739890233842550134468495503404918831731399495115316911584439173120 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (1076030125923 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (14121404330818750089813611127088634348205042259261474622820962580218268937936344690119046387302759739890233842550134468495503404918831731399495115316911584439173120 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-304847892570993632565542409550980519349421033357212127822571281039316797387992959883198578140460260723047434428835511094216972220978736915917318080862468652338841 : Int) * 1076030125923 + (1 : Int) * 14121404330818750089813611127088634348205042259261474622820962580218268937936344690119046387302759739890233842550134468495503404918831731399495115316911584439173120) * (14121404330818750089813611127088634348205042259261474622820962580218268937936344690119046387302759739890233842550134468495503404918831731399495115316911584439173120 : Int) = (-304847892557870018281318114152675953783049440990832922124130944377589476471727765419220564328005577227632204419711020695652870838946484027734413057077308568309401 : Int) * 14121404330818750089813611127088634348205042259261474622820962580218268937936344690119046387302759739890233842550134468495503404918831731399495115316911584439173120 * 1076030125923 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS003G033082P01LogY * q11EdgeS003G033082P01LogH0)) + ((2 : Rat) * (((-q11EdgeS003G033082P01LogY) * q11EdgeS003G033082P01LogP6) / ((1 : Rat) - (q11EdgeS003G033082P01LogY ^ 2))))) + ((q11EdgeS003G033082P01LogUp - q11EdgeS003G033082P01LogDown) / q11EdgeS003G033082P01LogDown)) = N3.frac (-304847892557870018281318114152675953783049440990832922124130944377589476471727765419220564328005577227632204419711020695652870838946484027734413057077308568309401) (14121404330818750089813611127088634348205042259261474622820962580218268937936344690119046387302759739890233842550134468495503404918831731399495115316911584439173120) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (2 : Int) * (693147180559945309418 : Int) * (250000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS003G033082P01LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (250000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (14121404330818750089813611127088634348205042259261474622820962580218268937936344690119046387302759739890233842550134468495503404918831731399495115316911584439173120 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (1346722062188982972127305138310302195377830720831057989389511354467226880830416172992615355234409307469390281920445868348646488658793614520978461772624166912000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-304847892557870018281318114152675953783049440990832922124130944377589476471727765419220564328005577227632204419711020695652870838946484027734413057077308568309401 : Int) * 250000000000000000000 + (346573590279972654709 : Int) * 14121404330818750089813611127088634348205042259261474622820962580218268937936344690119046387302759739890233842550134468495503404918831731399495115316911584439173120) * (1346722062188982972127305138310302195377830720831057989389511354467226880830416172992615355234409307469390281920445868348646488658793614520978461772624166912000000000000000000000 : Int) = (1837880640254036488375736708373731289696409504873130549842411149791233233751912442242333479190960633831400273188111189162014147094656892492133724802154612597331557738636594138807 : Int) * 14121404330818750089813611127088634348205042259261474622820962580218268937936344690119046387302759739890233842550134468495503404918831731399495115316911584439173120 * 250000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS003G033082P01LogY * q11EdgeS003G033082P01LogH0)) + ((2 : Rat) * (((-q11EdgeS003G033082P01LogY) * q11EdgeS003G033082P01LogP6) / ((1 : Rat) - (q11EdgeS003G033082P01LogY ^ 2))))) + ((q11EdgeS003G033082P01LogUp - q11EdgeS003G033082P01LogDown) / q11EdgeS003G033082P01LogDown)) + ((q11EdgeS003G033082P01LogK : Rat) * L2.hi)) = N3.frac (1837880640254036488375736708373731289696409504873130549842411149791233233751912442242333479190960633831400273188111189162014147094656892492133724802154612597331557738636594138807) (1346722062188982972127305138310302195377830720831057989389511354467226880830416172992615355234409307469390281920445868348646488658793614520978461772624166912000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (1346722062188982972127305138310302195377830720831057989389511354467226880830416172992615355234409307469390281920445868348646488658793614520978461772624166912000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (1500510900621 : Int) * 1346722062188982972127305138310302195377830720831057989389511354467226880830416172992615355234409307469390281920445868348646488658793614520978461772624166912000000000000000000000 ≤ (1837880640252784922984914428607439687054831218088386706182898600637287338693200987331995512332456359352062270711939169959913507458349878694505585096428414923577813591275427836233 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 975408577598086738562433868339229673810473109784739497932174144408034137939337625968817627829073618805683770412880529944122750090682524313783600807624011190342012167367382007808 rfl
  have hInt115 : (1837880640252784922984914428607439687054831218088386706182898600637287338693200987331995512332456359352062270711939169959913507458349878694505585096428414923577813591275427836233 : Int) * 1099511627776 < ((1500510900621 : Int)+1) * 1346722062188982972127305138310302195377830720831057989389511354467226880830416172992615355234409307469390281920445868348646488658793614520978461772624166912000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 371313484590896233564871269971072521567357611046318491457337210059192742891078547023797727405335688663706511507565338404523738568111090207194860965000155721657987832632617992191 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS003G033082P01LogY * q11EdgeS003G033082P01LogH0)) - ((2 : Rat) * (((-q11EdgeS003G033082P01LogY) * q11EdgeS003G033082P01LogP6) / ((1 : Rat) - (q11EdgeS003G033082P01LogY ^ 2))))) + ((q11EdgeS003G033082P01LogK : Rat) * L2.lo))) = N3.frac (1500510900621) 1099511627776 := root129_rdn_cert (1500510900621 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (1346722062188982972127305138310302195377830720831057989389511354467226880830416172992615355234409307469390281920445868348646488658793614520978461772624166912000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((1500510900623 : Int)-1) * 1346722062188982972127305138310302195377830720831057989389511354467226880830416172992615355234409307469390281920445868348646488658793614520978461772624166912000000000000000000000 < (1837880640254036488375736708373731289696409504873130549842411149791233233751912442242333479190960633831400273188111189162014147094656892492133724802154612597331557738636594138807 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1004797215540214203397677605550451078863695254219181135496925479377914134671847523864578174025486292808508974778837666682185631347696245578554371471123663918051188480345460703231 rfl
  have hInt119 : (1837880640254036488375736708373731289696409504873130549842411149791233233751912442242333479190960633831400273188111189162014147094656892492133724802154612597331557738636594138807 : Int) * 1099511627776 ≤ (1500510900623 : Int) * 1346722062188982972127305138310302195377830720831057989389511354467226880830416172992615355234409307469390281920445868348646488658793614520978461772624166912000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 341924846648768768729627532759851116514135466611876853892585875089312746158568649128037181208923014660881307141608201666460857311097368942424090301500502993948811519654539296768 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS003G033082P01LogY * q11EdgeS003G033082P01LogH0)) + ((2 : Rat) * (((-q11EdgeS003G033082P01LogY) * q11EdgeS003G033082P01LogP6) / ((1 : Rat) - (q11EdgeS003G033082P01LogY ^ 2))))) + ((q11EdgeS003G033082P01LogUp - q11EdgeS003G033082P01LogDown) / q11EdgeS003G033082P01LogDown)) + ((q11EdgeS003G033082P01LogK : Rat) * L2.hi))) = N3.frac (1500510900623) 1099511627776 := root129_rup_cert (1500510900623 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS003G033082P01LogPositive.lo = N3.frac (1500510900621) (1099511627776) := rfl
  have hBridge122 : q11EdgeS003G033082P01LogPositive.hi = N3.frac (1500510900623) (1099511627776) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (1500510900621 : Int) * 1099511627776 = (1500510900621 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS003G033082P01LogY * q11EdgeS003G033082P01LogH0)) - ((2 : Rat) * (((-q11EdgeS003G033082P01LogY) * q11EdgeS003G033082P01LogP6) / ((1 : Rat) - (q11EdgeS003G033082P01LogY ^ 2))))) + ((q11EdgeS003G033082P01LogK : Rat) * L2.lo))) = q11EdgeS003G033082P01LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (1500510900623 : Int) * 1099511627776 = (1500510900623 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS003G033082P01LogY * q11EdgeS003G033082P01LogH0)) + ((2 : Rat) * (((-q11EdgeS003G033082P01LogY) * q11EdgeS003G033082P01LogP6) / ((1 : Rat) - (q11EdgeS003G033082P01LogY ^ 2))))) + ((q11EdgeS003G033082P01LogUp - q11EdgeS003G033082P01LogDown) / q11EdgeS003G033082P01LogDown)) + ((q11EdgeS003G033082P01LogK : Rat) * L2.hi))) = q11EdgeS003G033082P01LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS003G033082P01LogValue : QI := ⟨((1500510900621 : Rat) / 1099511627776), ((1500510900623 : Rat) / 1099511627776)⟩
theorem q11EdgeS003G033082P01LogValue_exact : logI q11EdgeS003G033082P01LogArgument = q11EdgeS003G033082P01LogValue := by
  refine q11LogI082_exact q11EdgeS003G033082P01LogArgument q11EdgeS003G033082P01LogK q11EdgeS003G033082P01LogPositive q11EdgeS003G033082P01LogValue q11EdgeS003G033082P01LogK_exact q11EdgeS003G033082P01LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G033082P01LogArgument = N3.frac (1664967746994436440244375728824542292965649) (425325312365340197050661978349604506250000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (425325312365340197050661978349604506250000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 425325312365340197050661978349604506249999 rfl
  have hInt7 : (0 : Int) * 425325312365340197050661978349604506250000 < (1664967746994436440244375728824542292965649 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1664967746994436440244375728824542292965648 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS003G033082P01LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS003G033082P01LogPositive.lo = N3.frac (1500510900621) (1099511627776) := rfl
  have hBridge10 : q11EdgeS003G033082P01LogPositive.hi = N3.frac (1500510900623) (1099511627776) := rfl
  have hBridge11 : q11EdgeS003G033082P01LogValue.lo = N3.frac (1500510900621) (1099511627776) := rfl
  have hBridge12 : q11EdgeS003G033082P01LogValue.hi = N3.frac (1500510900623) (1099511627776) := rfl
  have hInt13 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1500510900621 : Int) * 1099511627776 = (1500510900621 : Int) * 1099511627776 := rfl
  have hBridge16 : q11EdgeS003G033082P01LogPositive.lo = q11EdgeS003G033082P01LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1500510900623 : Int) * 1099511627776 = (1500510900623 : Int) * 1099511627776 := rfl
  have hBridge20 : q11EdgeS003G033082P01LogPositive.hi = q11EdgeS003G033082P01LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS003G033082P01AtanMagnitude : Rat := ((179336496523856824049 : Rat) / 42630442487500000000)
def q11EdgeS003G033082P01AtanReduced : Rat := ((42630442487500000000 : Rat) / 179336496523856824049)
def q11EdgeS003G033082P01AtanRatio : Rat := ((-8814726573856824049 : Rat) / 759976428582927296196)
def q11EdgeS003G033082P01AtanDown : Rat := ((-12752888115 : Rat) / 1099511627776)
def q11EdgeS003G033082P01AtanUp : Rat := ((-6376444057 : Rat) / 549755813888)
def q11EdgeS003G033082P01AtanIndex : Nat := 1
theorem q11EdgeS003G033082P01AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS003G033082P01AtanArgument = q11EdgeS003G033082P01AtanMagnitude := by
  have hBridge1 : q11EdgeS003G033082P01AtanArgument = N3.frac (179336496523856824049) (42630442487500000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (42630442487500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 42630442487499999999 rfl
  have hInt5 : (0 : Int) * 42630442487500000000 ≤ (179336496523856824049 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 179336496523856824049 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS003G033082P01AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS003G033082P01AtanMagnitude = N3.frac (179336496523856824049) (42630442487500000000) := rfl
  have hInt8 : (42630442487500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (42630442487500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (179336496523856824049 : Int) * 42630442487500000000 = (179336496523856824049 : Int) * 42630442487500000000 := rfl
  have hBridge11 : q11EdgeS003G033082P01AtanArgument = q11EdgeS003G033082P01AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS003G033082P01AtanReduced_exact : q11AtanPArg082 q11EdgeS003G033082P01AtanMagnitude = q11EdgeS003G033082P01AtanReduced := by
  have hBridge1 : q11EdgeS003G033082P01AtanMagnitude = N3.frac (179336496523856824049) (42630442487500000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (42630442487500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 42630442487499999999 rfl
  have hInt5 : (1 : Int) * 42630442487500000000 < (179336496523856824049 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 136706054036356824048 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS003G033082P01AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (42630442487500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (179336496523856824049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (179336496523856824049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 42630442487500000000 * (179336496523856824049 : Int) = (42630442487500000000 : Int) * 1 * (179336496523856824049 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS003G033082P01AtanMagnitude) = N3.frac (42630442487500000000) (179336496523856824049) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS003G033082P01AtanReduced = N3.frac (42630442487500000000) (179336496523856824049) := rfl
  have hInt14 : (179336496523856824049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (179336496523856824049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (42630442487500000000 : Int) * 179336496523856824049 = (42630442487500000000 : Int) * 179336496523856824049 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS003G033082P01AtanMagnitude) = q11EdgeS003G033082P01AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS003G033082P01AtanIndex_exact : atIdx q11EdgeS003G033082P01AtanReduced = q11EdgeS003G033082P01AtanIndex := by
  have hBridge1 : q11EdgeS003G033082P01AtanReduced = N3.frac (42630442487500000000) (179336496523856824049) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt11 : 0 < (179336496523856824049 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 179336496523856824048 rfl
  have hInt12 : (1 : Int) * 179336496523856824049 ≤ (42630442487500000000 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 161707043376143175951 rfl
  have hBridge13 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS003G033082P01AtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt10 hInt11 hInt12
  have hBridge14 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge15 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3 : Int) * 1 * (8 : Int) = (3 : Int) * 1 * (8 : Int) := rfl
  have hBridge21 : ((3 : Rat) / (8 : Rat)) = N3.frac (3) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge14 hBridge15).trans (N3.div hInt16 hInt19 hInt17 hInt18 hInt20)
  have hInt22 : 0 < (179336496523856824049 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 179336496523856824048 rfl
  have hInt23 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt24 : (42630442487500000000 : Int) * 8 < (3 : Int) * 179336496523856824049 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 196965949671570472146 rfl
  have hBridge25 : q11EdgeS003G033082P01AtanReduced < ((3 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge21] using N3.lt hInt22 hInt23 hInt24
  simp only [atIdx, if_neg (not_lt_of_ge hBridge13), if_pos hBridge25, q11EdgeS003G033082P01AtanIndex]
theorem q11EdgeS003G033082P01AtanRatio_exact : (q11EdgeS003G033082P01AtanReduced - (q11EdgeS003G033082P01AtanIndex : Rat) / 4) / (1 + q11EdgeS003G033082P01AtanReduced * ((q11EdgeS003G033082P01AtanIndex : Rat) / 4)) = q11EdgeS003G033082P01AtanRatio := by
  have hBridge1 : q11EdgeS003G033082P01AtanReduced = N3.frac (42630442487500000000) (179336496523856824049) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (q11EdgeS003G033082P01AtanIndex : Rat) = (1 : Rat) := by simp only [q11EdgeS003G033082P01AtanIndex, Nat.cast_one]
  have hBridge4 : (q11EdgeS003G033082P01AtanIndex : Rat) = N3.frac (1) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) * 1 * (4 : Int) = (1 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS003G033082P01AtanIndex : Rat) / (4 : Rat)) = N3.frac (1) (4) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (179336496523856824049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (717345986095427296196 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((42630442487500000000 : Int) * 4 - (1 : Int) * 179336496523856824049) * (717345986095427296196 : Int) = (-8814726573856824049 : Int) * 179336496523856824049 * 4 := rfl
  have hBridge16 : (q11EdgeS003G033082P01AtanReduced - ((q11EdgeS003G033082P01AtanIndex : Rat) / (4 : Rat))) = N3.frac (-8814726573856824049) (717345986095427296196) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (179336496523856824049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (179336496523856824049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (42630442487500000000 : Int) * (1 : Int) * (179336496523856824049 : Int) = (10657610621875000000 : Int) * 179336496523856824049 * 4 := rfl
  have hBridge22 : (q11EdgeS003G033082P01AtanReduced * ((q11EdgeS003G033082P01AtanIndex : Rat) / (4 : Rat))) = N3.frac (10657610621875000000) (179336496523856824049) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (179336496523856824049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (179336496523856824049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 179336496523856824049 + (10657610621875000000 : Int) * 1) * (179336496523856824049 : Int) = (189994107145731824049 : Int) * 1 * 179336496523856824049 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS003G033082P01AtanReduced * ((q11EdgeS003G033082P01AtanIndex : Rat) / (4 : Rat)))) = N3.frac (189994107145731824049) (179336496523856824049) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (717345986095427296196 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (179336496523856824049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (759976428582927296196 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (189994107145731824049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (-8814726573856824049 : Int) * 179336496523856824049 * (759976428582927296196 : Int) = (-8814726573856824049 : Int) * 717345986095427296196 * (189994107145731824049 : Int) := rfl
  have hBridge33 : ((q11EdgeS003G033082P01AtanReduced - ((q11EdgeS003G033082P01AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS003G033082P01AtanReduced * ((q11EdgeS003G033082P01AtanIndex : Rat) / (4 : Rat))))) = N3.frac (-8814726573856824049) (759976428582927296196) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS003G033082P01AtanRatio = N3.frac (-8814726573856824049) (759976428582927296196) := rfl
  have hInt35 : (759976428582927296196 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (759976428582927296196 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (-8814726573856824049 : Int) * 759976428582927296196 = (-8814726573856824049 : Int) * 759976428582927296196 := rfl
  have hBridge38 : ((q11EdgeS003G033082P01AtanReduced - ((q11EdgeS003G033082P01AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS003G033082P01AtanReduced * ((q11EdgeS003G033082P01AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS003G033082P01AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS003G033082P01AtanDown_exact : rdn q11EdgeS003G033082P01AtanRatio = q11EdgeS003G033082P01AtanDown := by
  have hBridge1 : q11EdgeS003G033082P01AtanRatio = N3.frac (-8814726573856824049) (759976428582927296196) := rfl
  have hInt2 : 0 < (759976428582927296196 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (-12752888115 : Int) * 759976428582927296196 ≤ (-8814726573856824049 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 133679711085439925516 rfl
  have hInt4 : (-8814726573856824049 : Int) * 1099511627776 < ((-12752888115 : Int)+1) * 759976428582927296196 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 626296717497487370679 rfl
  have hBridge5 : (rdn q11EdgeS003G033082P01AtanRatio) = N3.frac (-12752888115) 1099511627776 := root129_rdn_cert (-12752888115 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS003G033082P01AtanDown = N3.frac (-12752888115) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (-12752888115 : Int) * 1099511627776 = (-12752888115 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS003G033082P01AtanRatio) = q11EdgeS003G033082P01AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS003G033082P01AtanUp_exact : rup q11EdgeS003G033082P01AtanRatio = q11EdgeS003G033082P01AtanUp := by
  have hBridge1 : q11EdgeS003G033082P01AtanRatio = N3.frac (-8814726573856824049) (759976428582927296196) := rfl
  have hInt2 : 0 < (759976428582927296196 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((-12752888114 : Int)-1) * 759976428582927296196 < (-8814726573856824049 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 133679711085439925515 rfl
  have hInt4 : (-8814726573856824049 : Int) * 1099511627776 ≤ (-12752888114 : Int) * 759976428582927296196 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 626296717497487370680 rfl
  have hBridge5 : (rup q11EdgeS003G033082P01AtanRatio) = N3.frac (-12752888114) 1099511627776 := root129_rup_cert (-12752888114 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS003G033082P01AtanUp = N3.frac (-6376444057) (549755813888) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (-12752888114 : Int) * 549755813888 = (-6376444057 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS003G033082P01AtanRatio) = q11EdgeS003G033082P01AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS003G033082P01AtanH0 : Rat := ((18074938638351485411635566682026886604286747415951149920184129301508356964448242246471971247523465426303413594938212755107 : Rat) / (7 * 2 ^ 400))
def q11EdgeS003G033082P01AtanH1 : Rat := ((14950702483909664528437622223761642338022331794223193821941820388860408515724410377506975632679487 : Rat) / (21 * 2 ^ 320))
def q11EdgeS003G033082P01AtanH2 : Rat := ((12366741112752787171824376283288315311515293627820579413646978456497359807 : Rat) / (35 * 2 ^ 240))
def q11EdgeS003G033082P01AtanH3 : Rat := ((1461348731348474409833924399765867839239729791301 : Rat) / (7 * 2 ^ 160))
def q11EdgeS003G033082P01AtanH4 : Rat := ((1208792753669405231589901 : Rat) / (9 * 2 ^ 80))
def q11EdgeS003G033082P01AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS003G033082P01AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS003G033082P01AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS003G033082P01AtanP1 : Rat := ((162636155273708253225 : Rat) / (1 * 2 ^ 80))
def q11EdgeS003G033082P01AtanP2 : Rat := ((26450519002213740867476907633480722900625 : Rat) / (1 * 2 ^ 160))
def q11EdgeS003G033082P01AtanP3 : Rat := ((4301810715514204655843401729729354640562774288715324010765625 : Rat) / (1 * 2 ^ 240))
def q11EdgeS003G033082P01AtanP4 : Rat := ((699629955486470189757449503469591205958701857124504868214313020448435313625390625 : Rat) / (1 * 2 ^ 320))
def q11EdgeS003G033082P01AtanP5 : Rat := ((113785126074635159204358230610499263184741744721866324847269334434118336944567577499857584977041015625 : Rat) / (1 * 2 ^ 400))
def q11EdgeS003G033082P01AtanP6 : Rat := ((18505575432112833421684472274089574902250930701001096917701742037670611574729792790280925958707546328877819990898681640625 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS003G033082P01AtanH6_exact : hsum (-q11EdgeS003G033082P01AtanDown ^ 2) 6 0 = q11EdgeS003G033082P01AtanH6 := by
  have hBridge1 : q11EdgeS003G033082P01AtanDown = N3.frac (-12752888115) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-12752888115 : Int) * (-12752888115 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (162636155273708253225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G033082P01AtanDown * q11EdgeS003G033082P01AtanDown) = N3.frac (162636155273708253225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G033082P01AtanDown ^ 2) = (q11EdgeS003G033082P01AtanDown * q11EdgeS003G033082P01AtanDown) := pow_two q11EdgeS003G033082P01AtanDown
  have hBridge8 : (q11EdgeS003G033082P01AtanDown ^ 2) = N3.frac (162636155273708253225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G033082P01AtanDown ^ 2)) = N3.frac (-162636155273708253225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (162636155273708253225) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G033082P01AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS003G033082P01AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS003G033082P01AtanH5_exact : hsum (-q11EdgeS003G033082P01AtanDown ^ 2) 5 1 = q11EdgeS003G033082P01AtanH5 := by
  have hBridge1 : q11EdgeS003G033082P01AtanDown = N3.frac (-12752888115) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-12752888115 : Int) * (-12752888115 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (162636155273708253225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G033082P01AtanDown * q11EdgeS003G033082P01AtanDown) = N3.frac (162636155273708253225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G033082P01AtanDown ^ 2) = (q11EdgeS003G033082P01AtanDown * q11EdgeS003G033082P01AtanDown) := pow_two q11EdgeS003G033082P01AtanDown
  have hBridge8 : (q11EdgeS003G033082P01AtanDown ^ 2) = N3.frac (162636155273708253225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G033082P01AtanDown ^ 2)) = N3.frac (-162636155273708253225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (162636155273708253225) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G033082P01AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G033082P01AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-162636155273708253225 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS003G033082P01AtanDown ^ 2)) * q11EdgeS003G033082P01AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS003G033082P01AtanDown ^ 2)) * q11EdgeS003G033082P01AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS003G033082P01AtanDown ^ 2)) * q11EdgeS003G033082P01AtanH6)) = q11EdgeS003G033082P01AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G033082P01AtanDown ^ 2) 5 0 q11EdgeS003G033082P01AtanH6 q11EdgeS003G033082P01AtanH5 q11EdgeS003G033082P01AtanH6_exact hBridge33
private theorem root158SharedFracBridge_c9a3f046980f4c01 : q11EdgeS003G033082P01AtanH4 = N3.frac (1208792753669405231589901) (((9 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS003G033082P01AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G033082P01AtanH4_exact : hsum (-q11EdgeS003G033082P01AtanDown ^ 2) 4 2 = q11EdgeS003G033082P01AtanH4 := by
  have hBridge1 : q11EdgeS003G033082P01AtanDown = N3.frac (-12752888115) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-12752888115 : Int) * (-12752888115 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (162636155273708253225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G033082P01AtanDown * q11EdgeS003G033082P01AtanDown) = N3.frac (162636155273708253225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G033082P01AtanDown ^ 2) = (q11EdgeS003G033082P01AtanDown * q11EdgeS003G033082P01AtanDown) := pow_two q11EdgeS003G033082P01AtanDown
  have hBridge8 : (q11EdgeS003G033082P01AtanDown ^ 2) = N3.frac (162636155273708253225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G033082P01AtanDown ^ 2)) = N3.frac (-162636155273708253225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (162636155273708253225) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G033082P01AtanH4 = N3.frac (1208792753669405231589901) (((9 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_c9a3f046980f4c01
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G033082P01AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt23 : (-162636155273708253225 : Int) * (1 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (-14785105024882568475 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS003G033082P01AtanDown ^ 2)) * q11EdgeS003G033082P01AtanH5) = N3.frac (-14785105024882568475) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt27 : (((9 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt28 : ((1 : Int) * ((1 * 2 ^ 80 : Nat) : Int) + (-14785105024882568475 : Int) * 9) * (((9 * 2 ^ 80 : Nat) : Int) : Int) = (1208792753669405231589901 : Int) * 9 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS003G033082P01AtanDown ^ 2)) * q11EdgeS003G033082P01AtanH5)) = N3.frac (1208792753669405231589901) (((9 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((9 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt31 : (((9 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt32 : (1208792753669405231589901 : Int) * ((9 * 2 ^ 80 : Nat) : Int) = (1208792753669405231589901 : Int) * ((9 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS003G033082P01AtanDown ^ 2)) * q11EdgeS003G033082P01AtanH5)) = q11EdgeS003G033082P01AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G033082P01AtanDown ^ 2) 4 1 q11EdgeS003G033082P01AtanH5 q11EdgeS003G033082P01AtanH4 q11EdgeS003G033082P01AtanH5_exact hBridge33
private theorem root158SharedFracBridge_6e718e4804d8aa82 : q11EdgeS003G033082P01AtanH3 = N3.frac (1461348731348474409833924399765867839239729791301) (((7 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS003G033082P01AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G033082P01AtanH3_exact : hsum (-q11EdgeS003G033082P01AtanDown ^ 2) 3 3 = q11EdgeS003G033082P01AtanH3 := by
  have hBridge1 : q11EdgeS003G033082P01AtanDown = N3.frac (-12752888115) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-12752888115 : Int) * (-12752888115 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (162636155273708253225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G033082P01AtanDown * q11EdgeS003G033082P01AtanDown) = N3.frac (162636155273708253225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G033082P01AtanDown ^ 2) = (q11EdgeS003G033082P01AtanDown * q11EdgeS003G033082P01AtanDown) := pow_two q11EdgeS003G033082P01AtanDown
  have hBridge8 : (q11EdgeS003G033082P01AtanDown ^ 2) = N3.frac (162636155273708253225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G033082P01AtanDown ^ 2)) = N3.frac (-162636155273708253225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (162636155273708253225) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G033082P01AtanH3 = N3.frac (1461348731348474409833924399765867839239729791301) (((7 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_6e718e4804d8aa82
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G033082P01AtanH4 = N3.frac (1208792753669405231589901) (((9 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_c9a3f046980f4c01
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((9 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt22 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt23 : (-162636155273708253225 : Int) * (1208792753669405231589901 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (-21843711775501195680061850059311488028964525 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((9 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G033082P01AtanDown ^ 2)) * q11EdgeS003G033082P01AtanH4) = N3.frac (-21843711775501195680061850059311488028964525) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt27 : (((7 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 7 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6)
  have hInt28 : ((1 : Int) * ((1 * 2 ^ 160 : Nat) : Int) + (-21843711775501195680061850059311488028964525 : Int) * 7) * (((7 * 2 ^ 160 : Nat) : Int) : Int) = (1461348731348474409833924399765867839239729791301 : Int) * 7 * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS003G033082P01AtanDown ^ 2)) * q11EdgeS003G033082P01AtanH4)) = N3.frac (1461348731348474409833924399765867839239729791301) (((7 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((7 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 7 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6)
  have hInt31 : (((7 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 7 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6)
  have hInt32 : (1461348731348474409833924399765867839239729791301 : Int) * ((7 * 2 ^ 160 : Nat) : Int) = (1461348731348474409833924399765867839239729791301 : Int) * ((7 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS003G033082P01AtanDown ^ 2)) * q11EdgeS003G033082P01AtanH4)) = q11EdgeS003G033082P01AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G033082P01AtanDown ^ 2) 3 2 q11EdgeS003G033082P01AtanH4 q11EdgeS003G033082P01AtanH3 q11EdgeS003G033082P01AtanH4_exact hBridge33
private theorem root158SharedFracBridge_8998ef9c200aeb26 : q11EdgeS003G033082P01AtanH2 = N3.frac (12366741112752787171824376283288315311515293627820579413646978456497359807) (((35 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS003G033082P01AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G033082P01AtanH2_exact : hsum (-q11EdgeS003G033082P01AtanDown ^ 2) 2 4 = q11EdgeS003G033082P01AtanH2 := by
  have hBridge1 : q11EdgeS003G033082P01AtanDown = N3.frac (-12752888115) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-12752888115 : Int) * (-12752888115 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (162636155273708253225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G033082P01AtanDown * q11EdgeS003G033082P01AtanDown) = N3.frac (162636155273708253225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G033082P01AtanDown ^ 2) = (q11EdgeS003G033082P01AtanDown * q11EdgeS003G033082P01AtanDown) := pow_two q11EdgeS003G033082P01AtanDown
  have hBridge8 : (q11EdgeS003G033082P01AtanDown ^ 2) = N3.frac (162636155273708253225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G033082P01AtanDown ^ 2)) = N3.frac (-162636155273708253225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (162636155273708253225) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G033082P01AtanH2 = N3.frac (12366741112752787171824376283288315311515293627820579413646978456497359807) (((35 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_8998ef9c200aeb26
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G033082P01AtanH3 = N3.frac (1461348731348474409833924399765867839239729791301) (((7 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_6e718e4804d8aa82
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((7 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 7 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6)
  have hInt22 : (((7 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 7 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6)
  have hInt23 : (-162636155273708253225 : Int) * (1461348731348474409833924399765867839239729791301 : Int) * (((7 * 2 ^ 240 : Nat) : Int) : Int) = (-237668139180627051741244382422859855418730061750658640852990510195725 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((7 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G033082P01AtanDown ^ 2)) * q11EdgeS003G033082P01AtanH3) = N3.frac (-237668139180627051741244382422859855418730061750658640852990510195725) (((7 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((7 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 7 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6)
  have hInt27 : (((35 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 35 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 34)
  have hInt28 : ((1 : Int) * ((7 * 2 ^ 240 : Nat) : Int) + (-237668139180627051741244382422859855418730061750658640852990510195725 : Int) * 5) * (((35 * 2 ^ 240 : Nat) : Int) : Int) = (12366741112752787171824376283288315311515293627820579413646978456497359807 : Int) * 5 * ((7 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS003G033082P01AtanDown ^ 2)) * q11EdgeS003G033082P01AtanH3)) = N3.frac (12366741112752787171824376283288315311515293627820579413646978456497359807) (((35 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((35 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 35 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 34)
  have hInt31 : (((35 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 35 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 34)
  have hInt32 : (12366741112752787171824376283288315311515293627820579413646978456497359807 : Int) * ((35 * 2 ^ 240 : Nat) : Int) = (12366741112752787171824376283288315311515293627820579413646978456497359807 : Int) * ((35 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS003G033082P01AtanDown ^ 2)) * q11EdgeS003G033082P01AtanH3)) = q11EdgeS003G033082P01AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G033082P01AtanDown ^ 2) 2 3 q11EdgeS003G033082P01AtanH3 q11EdgeS003G033082P01AtanH2 q11EdgeS003G033082P01AtanH3_exact hBridge33
private theorem root158SharedFracBridge_382daebd0696d4f1 : q11EdgeS003G033082P01AtanH1 = N3.frac (14950702483909664528437622223761642338022331794223193821941820388860408515724410377506975632679487) (((21 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS003G033082P01AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G033082P01AtanH1_exact : hsum (-q11EdgeS003G033082P01AtanDown ^ 2) 1 5 = q11EdgeS003G033082P01AtanH1 := by
  have hBridge1 : q11EdgeS003G033082P01AtanDown = N3.frac (-12752888115) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-12752888115 : Int) * (-12752888115 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (162636155273708253225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G033082P01AtanDown * q11EdgeS003G033082P01AtanDown) = N3.frac (162636155273708253225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G033082P01AtanDown ^ 2) = (q11EdgeS003G033082P01AtanDown * q11EdgeS003G033082P01AtanDown) := pow_two q11EdgeS003G033082P01AtanDown
  have hBridge8 : (q11EdgeS003G033082P01AtanDown ^ 2) = N3.frac (162636155273708253225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G033082P01AtanDown ^ 2)) = N3.frac (-162636155273708253225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (162636155273708253225) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G033082P01AtanH1 = N3.frac (14950702483909664528437622223761642338022331794223193821941820388860408515724410377506975632679487) (((21 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_382daebd0696d4f1
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G033082P01AtanH2 = N3.frac (12366741112752787171824376283288315311515293627820579413646978456497359807) (((35 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_8998ef9c200aeb26
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((35 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 35 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 34)
  have hInt22 : (((7 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 7 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6)
  have hInt23 : (-162636155273708253225 : Int) * (12366741112752787171824376283288315311515293627820579413646978456497359807 : Int) * (((7 * 2 ^ 320 : Nat) : Int) : Int) = (-402255845568682775843239808407488065533287424458522562490288631709854913357824217919658625515 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((35 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G033082P01AtanDown ^ 2)) * q11EdgeS003G033082P01AtanH2) = N3.frac (-402255845568682775843239808407488065533287424458522562490288631709854913357824217919658625515) (((7 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((7 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 7 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6)
  have hInt27 : (((21 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 21 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 20)
  have hInt28 : ((1 : Int) * ((7 * 2 ^ 320 : Nat) : Int) + (-402255845568682775843239808407488065533287424458522562490288631709854913357824217919658625515 : Int) * 3) * (((21 * 2 ^ 320 : Nat) : Int) : Int) = (14950702483909664528437622223761642338022331794223193821941820388860408515724410377506975632679487 : Int) * 3 * ((7 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS003G033082P01AtanDown ^ 2)) * q11EdgeS003G033082P01AtanH2)) = N3.frac (14950702483909664528437622223761642338022331794223193821941820388860408515724410377506975632679487) (((21 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((21 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 21 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 20)
  have hInt31 : (((21 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 21 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 20)
  have hInt32 : (14950702483909664528437622223761642338022331794223193821941820388860408515724410377506975632679487 : Int) * ((21 * 2 ^ 320 : Nat) : Int) = (14950702483909664528437622223761642338022331794223193821941820388860408515724410377506975632679487 : Int) * ((21 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS003G033082P01AtanDown ^ 2)) * q11EdgeS003G033082P01AtanH2)) = q11EdgeS003G033082P01AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G033082P01AtanDown ^ 2) 1 4 q11EdgeS003G033082P01AtanH2 q11EdgeS003G033082P01AtanH1 q11EdgeS003G033082P01AtanH2_exact hBridge33
private theorem root158SharedFracBridge_7d4094fc98aa84bf : q11EdgeS003G033082P01AtanH0 = N3.frac (18074938638351485411635566682026886604286747415951149920184129301508356964448242246471971247523465426303413594938212755107) (((7 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS003G033082P01AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G033082P01AtanH0_exact : hsum (-q11EdgeS003G033082P01AtanDown ^ 2) 0 6 = q11EdgeS003G033082P01AtanH0 := by
  have hBridge1 : q11EdgeS003G033082P01AtanDown = N3.frac (-12752888115) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-12752888115 : Int) * (-12752888115 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (162636155273708253225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G033082P01AtanDown * q11EdgeS003G033082P01AtanDown) = N3.frac (162636155273708253225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G033082P01AtanDown ^ 2) = (q11EdgeS003G033082P01AtanDown * q11EdgeS003G033082P01AtanDown) := pow_two q11EdgeS003G033082P01AtanDown
  have hBridge8 : (q11EdgeS003G033082P01AtanDown ^ 2) = N3.frac (162636155273708253225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G033082P01AtanDown ^ 2)) = N3.frac (-162636155273708253225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (162636155273708253225) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G033082P01AtanH0 = N3.frac (18074938638351485411635566682026886604286747415951149920184129301508356964448242246471971247523465426303413594938212755107) (((7 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_7d4094fc98aa84bf
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G033082P01AtanH1 = N3.frac (14950702483909664528437622223761642338022331794223193821941820388860408515724410377506975632679487) (((21 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_382daebd0696d4f1
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((21 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 21 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 20)
  have hInt22 : (((7 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 7 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6)
  have hInt23 : (-162636155273708253225 : Int) * (14950702483909664528437622223761642338022331794223193821941820388860408515724410377506975632679487 : Int) * (((7 * 2 ^ 400 : Nat) : Int) : Int) = (-810508256874715955867521994196516021193133853414669630486194276176389669646115935546225437499393747908608871019698525 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((21 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G033082P01AtanDown ^ 2)) * q11EdgeS003G033082P01AtanH1) = N3.frac (-810508256874715955867521994196516021193133853414669630486194276176389669646115935546225437499393747908608871019698525) (((7 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((7 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 7 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6)
  have hInt27 : (((7 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 7 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6)
  have hInt28 : ((1 : Int) * ((7 * 2 ^ 400 : Nat) : Int) + (-810508256874715955867521994196516021193133853414669630486194276176389669646115935546225437499393747908608871019698525 : Int) * 1) * (((7 * 2 ^ 400 : Nat) : Int) : Int) = (18074938638351485411635566682026886604286747415951149920184129301508356964448242246471971247523465426303413594938212755107 : Int) * 1 * ((7 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS003G033082P01AtanDown ^ 2)) * q11EdgeS003G033082P01AtanH1)) = N3.frac (18074938638351485411635566682026886604286747415951149920184129301508356964448242246471971247523465426303413594938212755107) (((7 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((7 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 7 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6)
  have hInt31 : (((7 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 7 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6)
  have hInt32 : (18074938638351485411635566682026886604286747415951149920184129301508356964448242246471971247523465426303413594938212755107 : Int) * ((7 * 2 ^ 400 : Nat) : Int) = (18074938638351485411635566682026886604286747415951149920184129301508356964448242246471971247523465426303413594938212755107 : Int) * ((7 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS003G033082P01AtanDown ^ 2)) * q11EdgeS003G033082P01AtanH1)) = q11EdgeS003G033082P01AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G033082P01AtanDown ^ 2) 0 5 q11EdgeS003G033082P01AtanH1 q11EdgeS003G033082P01AtanH0 q11EdgeS003G033082P01AtanH1_exact hBridge33
theorem q11EdgeS003G033082P01AtanP0_exact : (q11EdgeS003G033082P01AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS003G033082P01AtanP0 := by
  have hBridge1 : q11EdgeS003G033082P01AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS003G033082P01AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_4fbb58c011c5e2b0 : q11EdgeS003G033082P01AtanP1 = N3.frac (162636155273708253225) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS003G033082P01AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G033082P01AtanP1_exact : (q11EdgeS003G033082P01AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS003G033082P01AtanP1 := by
  have hBridge1 : q11EdgeS003G033082P01AtanP1 = N3.frac (162636155273708253225) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_4fbb58c011c5e2b0
  have hBridge2 : q11EdgeS003G033082P01AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS003G033082P01AtanDown = N3.frac (-12752888115) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-12752888115 : Int) * (-12752888115 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (162636155273708253225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G033082P01AtanDown * q11EdgeS003G033082P01AtanDown) = N3.frac (162636155273708253225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G033082P01AtanDown ^ 2) = (q11EdgeS003G033082P01AtanDown * q11EdgeS003G033082P01AtanDown) := pow_two q11EdgeS003G033082P01AtanDown
  have hBridge10 : (q11EdgeS003G033082P01AtanDown ^ 2) = N3.frac (162636155273708253225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (162636155273708253225 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (162636155273708253225 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G033082P01AtanP0 * (q11EdgeS003G033082P01AtanDown ^ 2)) = N3.frac (162636155273708253225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (162636155273708253225 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (162636155273708253225 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G033082P01AtanP0 * (q11EdgeS003G033082P01AtanDown ^ 2)) = q11EdgeS003G033082P01AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G033082P01AtanDown ^ 2) 0 q11EdgeS003G033082P01AtanP0 q11EdgeS003G033082P01AtanP1 q11EdgeS003G033082P01AtanP0_exact hBridge19
private theorem root158SharedFracBridge_baed816f9c3ff965 : q11EdgeS003G033082P01AtanP2 = N3.frac (26450519002213740867476907633480722900625) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS003G033082P01AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G033082P01AtanP2_exact : (q11EdgeS003G033082P01AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS003G033082P01AtanP2 := by
  have hBridge1 : q11EdgeS003G033082P01AtanP2 = N3.frac (26450519002213740867476907633480722900625) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_baed816f9c3ff965
  have hBridge2 : q11EdgeS003G033082P01AtanP1 = N3.frac (162636155273708253225) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_4fbb58c011c5e2b0
  have hBridge3 : q11EdgeS003G033082P01AtanDown = N3.frac (-12752888115) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-12752888115 : Int) * (-12752888115 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (162636155273708253225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G033082P01AtanDown * q11EdgeS003G033082P01AtanDown) = N3.frac (162636155273708253225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G033082P01AtanDown ^ 2) = (q11EdgeS003G033082P01AtanDown * q11EdgeS003G033082P01AtanDown) := pow_two q11EdgeS003G033082P01AtanDown
  have hBridge10 : (q11EdgeS003G033082P01AtanDown ^ 2) = N3.frac (162636155273708253225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (162636155273708253225 : Int) * (162636155273708253225 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (26450519002213740867476907633480722900625 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G033082P01AtanP1 * (q11EdgeS003G033082P01AtanDown ^ 2)) = N3.frac (26450519002213740867476907633480722900625) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (26450519002213740867476907633480722900625 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (26450519002213740867476907633480722900625 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G033082P01AtanP1 * (q11EdgeS003G033082P01AtanDown ^ 2)) = q11EdgeS003G033082P01AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G033082P01AtanDown ^ 2) 1 q11EdgeS003G033082P01AtanP1 q11EdgeS003G033082P01AtanP2 q11EdgeS003G033082P01AtanP1_exact hBridge19
private theorem root158SharedFracBridge_38d1642501d3f1bb : q11EdgeS003G033082P01AtanP3 = N3.frac (4301810715514204655843401729729354640562774288715324010765625) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS003G033082P01AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G033082P01AtanP3_exact : (q11EdgeS003G033082P01AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS003G033082P01AtanP3 := by
  have hBridge1 : q11EdgeS003G033082P01AtanP3 = N3.frac (4301810715514204655843401729729354640562774288715324010765625) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_38d1642501d3f1bb
  have hBridge2 : q11EdgeS003G033082P01AtanP2 = N3.frac (26450519002213740867476907633480722900625) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_baed816f9c3ff965
  have hBridge3 : q11EdgeS003G033082P01AtanDown = N3.frac (-12752888115) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-12752888115 : Int) * (-12752888115 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (162636155273708253225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G033082P01AtanDown * q11EdgeS003G033082P01AtanDown) = N3.frac (162636155273708253225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G033082P01AtanDown ^ 2) = (q11EdgeS003G033082P01AtanDown * q11EdgeS003G033082P01AtanDown) := pow_two q11EdgeS003G033082P01AtanDown
  have hBridge10 : (q11EdgeS003G033082P01AtanDown ^ 2) = N3.frac (162636155273708253225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (26450519002213740867476907633480722900625 : Int) * (162636155273708253225 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (4301810715514204655843401729729354640562774288715324010765625 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G033082P01AtanP2 * (q11EdgeS003G033082P01AtanDown ^ 2)) = N3.frac (4301810715514204655843401729729354640562774288715324010765625) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (4301810715514204655843401729729354640562774288715324010765625 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (4301810715514204655843401729729354640562774288715324010765625 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G033082P01AtanP2 * (q11EdgeS003G033082P01AtanDown ^ 2)) = q11EdgeS003G033082P01AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G033082P01AtanDown ^ 2) 2 q11EdgeS003G033082P01AtanP2 q11EdgeS003G033082P01AtanP3 q11EdgeS003G033082P01AtanP2_exact hBridge19
private theorem root158SharedFracBridge_3c68dc9f14d17942 : q11EdgeS003G033082P01AtanP4 = N3.frac (699629955486470189757449503469591205958701857124504868214313020448435313625390625) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS003G033082P01AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G033082P01AtanP4_exact : (q11EdgeS003G033082P01AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS003G033082P01AtanP4 := by
  have hBridge1 : q11EdgeS003G033082P01AtanP4 = N3.frac (699629955486470189757449503469591205958701857124504868214313020448435313625390625) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_3c68dc9f14d17942
  have hBridge2 : q11EdgeS003G033082P01AtanP3 = N3.frac (4301810715514204655843401729729354640562774288715324010765625) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_38d1642501d3f1bb
  have hBridge3 : q11EdgeS003G033082P01AtanDown = N3.frac (-12752888115) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-12752888115 : Int) * (-12752888115 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (162636155273708253225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G033082P01AtanDown * q11EdgeS003G033082P01AtanDown) = N3.frac (162636155273708253225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G033082P01AtanDown ^ 2) = (q11EdgeS003G033082P01AtanDown * q11EdgeS003G033082P01AtanDown) := pow_two q11EdgeS003G033082P01AtanDown
  have hBridge10 : (q11EdgeS003G033082P01AtanDown ^ 2) = N3.frac (162636155273708253225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (4301810715514204655843401729729354640562774288715324010765625 : Int) * (162636155273708253225 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (699629955486470189757449503469591205958701857124504868214313020448435313625390625 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G033082P01AtanP3 * (q11EdgeS003G033082P01AtanDown ^ 2)) = N3.frac (699629955486470189757449503469591205958701857124504868214313020448435313625390625) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (699629955486470189757449503469591205958701857124504868214313020448435313625390625 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (699629955486470189757449503469591205958701857124504868214313020448435313625390625 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G033082P01AtanP3 * (q11EdgeS003G033082P01AtanDown ^ 2)) = q11EdgeS003G033082P01AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G033082P01AtanDown ^ 2) 3 q11EdgeS003G033082P01AtanP3 q11EdgeS003G033082P01AtanP4 q11EdgeS003G033082P01AtanP3_exact hBridge19
private theorem root158SharedFracBridge_9714807b7d570c42 : q11EdgeS003G033082P01AtanP5 = N3.frac (113785126074635159204358230610499263184741744721866324847269334434118336944567577499857584977041015625) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS003G033082P01AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G033082P01AtanP5_exact : (q11EdgeS003G033082P01AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS003G033082P01AtanP5 := by
  have hBridge1 : q11EdgeS003G033082P01AtanP5 = N3.frac (113785126074635159204358230610499263184741744721866324847269334434118336944567577499857584977041015625) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_9714807b7d570c42
  have hBridge2 : q11EdgeS003G033082P01AtanP4 = N3.frac (699629955486470189757449503469591205958701857124504868214313020448435313625390625) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_3c68dc9f14d17942
  have hBridge3 : q11EdgeS003G033082P01AtanDown = N3.frac (-12752888115) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-12752888115 : Int) * (-12752888115 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (162636155273708253225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G033082P01AtanDown * q11EdgeS003G033082P01AtanDown) = N3.frac (162636155273708253225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G033082P01AtanDown ^ 2) = (q11EdgeS003G033082P01AtanDown * q11EdgeS003G033082P01AtanDown) := pow_two q11EdgeS003G033082P01AtanDown
  have hBridge10 : (q11EdgeS003G033082P01AtanDown ^ 2) = N3.frac (162636155273708253225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (699629955486470189757449503469591205958701857124504868214313020448435313625390625 : Int) * (162636155273708253225 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (113785126074635159204358230610499263184741744721866324847269334434118336944567577499857584977041015625 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G033082P01AtanP4 * (q11EdgeS003G033082P01AtanDown ^ 2)) = N3.frac (113785126074635159204358230610499263184741744721866324847269334434118336944567577499857584977041015625) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (113785126074635159204358230610499263184741744721866324847269334434118336944567577499857584977041015625 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (113785126074635159204358230610499263184741744721866324847269334434118336944567577499857584977041015625 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G033082P01AtanP4 * (q11EdgeS003G033082P01AtanDown ^ 2)) = q11EdgeS003G033082P01AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G033082P01AtanDown ^ 2) 4 q11EdgeS003G033082P01AtanP4 q11EdgeS003G033082P01AtanP5 q11EdgeS003G033082P01AtanP4_exact hBridge19
private theorem root158SharedFracBridge_e03c9dd98cd820c3 : q11EdgeS003G033082P01AtanP6 = N3.frac (18505575432112833421684472274089574902250930701001096917701742037670611574729792790280925958707546328877819990898681640625) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS003G033082P01AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G033082P01AtanP6_exact : (q11EdgeS003G033082P01AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS003G033082P01AtanP6 := by
  have hBridge1 : q11EdgeS003G033082P01AtanP6 = N3.frac (18505575432112833421684472274089574902250930701001096917701742037670611574729792790280925958707546328877819990898681640625) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_e03c9dd98cd820c3
  have hBridge2 : q11EdgeS003G033082P01AtanP5 = N3.frac (113785126074635159204358230610499263184741744721866324847269334434118336944567577499857584977041015625) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_9714807b7d570c42
  have hBridge3 : q11EdgeS003G033082P01AtanDown = N3.frac (-12752888115) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-12752888115 : Int) * (-12752888115 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (162636155273708253225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G033082P01AtanDown * q11EdgeS003G033082P01AtanDown) = N3.frac (162636155273708253225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G033082P01AtanDown ^ 2) = (q11EdgeS003G033082P01AtanDown * q11EdgeS003G033082P01AtanDown) := pow_two q11EdgeS003G033082P01AtanDown
  have hBridge10 : (q11EdgeS003G033082P01AtanDown ^ 2) = N3.frac (162636155273708253225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (113785126074635159204358230610499263184741744721866324847269334434118336944567577499857584977041015625 : Int) * (162636155273708253225 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (18505575432112833421684472274089574902250930701001096917701742037670611574729792790280925958707546328877819990898681640625 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G033082P01AtanP5 * (q11EdgeS003G033082P01AtanDown ^ 2)) = N3.frac (18505575432112833421684472274089574902250930701001096917701742037670611574729792790280925958707546328877819990898681640625) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (18505575432112833421684472274089574902250930701001096917701742037670611574729792790280925958707546328877819990898681640625 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (18505575432112833421684472274089574902250930701001096917701742037670611574729792790280925958707546328877819990898681640625 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G033082P01AtanP5 * (q11EdgeS003G033082P01AtanDown ^ 2)) = q11EdgeS003G033082P01AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G033082P01AtanDown ^ 2) 5 q11EdgeS003G033082P01AtanP5 q11EdgeS003G033082P01AtanP6 q11EdgeS003G033082P01AtanP5_exact hBridge19
def q11EdgeS003G033082P01AtanSeries : QI := ⟨((-3622666762675036274769763396952997566452656434822947960563709362123613472092985839584067897848923855757113652429128903241985494826049756779787905255261354965 : Rat) / (91 * 2 ^ 520)), ((-3622666762390957156691004799903810366553080747754169109605725958940897805969972239247961168342031094236212520845270272559660755132918104416098976758697542699 : Rat) / (91 * 2 ^ 520))⟩
def q11EdgeS003G033082P01AtanShifted : QI := ⟨((34759521778925686444859121765178889565596935982182175043341375821438604296082971859868490787317957241441704442781255712253378482725778563079579940944386122686217280786822951 : Rat) / (43392181396484375 * 2 ^ 520)), ((34759521779061145924526525550942187926403843950600861735450246335114177863653615177626093078041795791181567866550277221035411785047096431524531489236802708061499681191987417 : Rat) / (43392181396484375 * 2 ^ 520))⟩
def q11EdgeS003G033082P01AtanPositive : QI := ⟨((199193740629630742257018612104263857093085376392145871172507150904003167128111047980036593262361106749087895022316925752805287361010803522082577318627994707529257083779184423 : Rat) / (43392181396484375 * 2 ^ 520)), ((199193740629766201737430712253323527729320285016592836671745307483153537935289140084036065991767008760063702392090090457339147383971141306682125792784600219824171724210931929 : Rat) / (43392181396484375 * 2 ^ 520))⟩
def q11EdgeS003G033082P01AtanValue : QI := ⟨((735252126897 : Rat) / 549755813888), ((367626063449 : Rat) / 274877906944)⟩
private theorem root158SharedFracBridge_2160922e363a5bcc : q11EdgeS003G033082P01AtanSeries.lo = N3.frac (-3622666762675036274769763396952997566452656434822947960563709362123613472092985839584067897848923855757113652429128903241985494826049756779787905255261354965) (((91 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G033082P01AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_d141d769b0723506 : q11EdgeS003G033082P01AtanSeries.hi = N3.frac (-3622666762390957156691004799903810366553080747754169109605725958940897805969972239247961168342031094236212520845270272559660755132918104416098976758697542699) (((91 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G033082P01AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G033082P01AtanSeries_exact : atser q11EdgeS003G033082P01AtanRatio = q11EdgeS003G033082P01AtanSeries := by
  refine q11Atser082_exact q11EdgeS003G033082P01AtanRatio q11EdgeS003G033082P01AtanDown q11EdgeS003G033082P01AtanUp q11EdgeS003G033082P01AtanH0 q11EdgeS003G033082P01AtanP6 q11EdgeS003G033082P01AtanSeries
    q11EdgeS003G033082P01AtanDown_exact q11EdgeS003G033082P01AtanUp_exact q11EdgeS003G033082P01AtanH0_exact q11EdgeS003G033082P01AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G033082P01AtanDown = N3.frac (-12752888115) (1099511627776) := rfl
  have hBridge5 : q11EdgeS003G033082P01AtanUp = N3.frac (-6376444057) (549755813888) := rfl
  have hBridge6 : q11EdgeS003G033082P01AtanH0 = N3.frac (18074938638351485411635566682026886604286747415951149920184129301508356964448242246471971247523465426303413594938212755107) (((7 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_7d4094fc98aa84bf
  have hBridge7 : q11EdgeS003G033082P01AtanP6 = N3.frac (18505575432112833421684472274089574902250930701001096917701742037670611574729792790280925958707546328877819990898681640625) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_e03c9dd98cd820c3
  have hInt8 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : (-12752888115 : Int) * 1 < (0 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 12752888114 rfl
  have hBridge11 : q11EdgeS003G033082P01AtanDown < (0 : Rat) := by simpa only [hBridge4, hBridge1] using N3.lt hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((7 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 7 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6)
  have hInt14 : (((7 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 7 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6)
  have hInt15 : (-12752888115 : Int) * (18074938638351485411635566682026886604286747415951149920184129301508356964448242246471971247523465426303413594938212755107 : Int) * (((7 * 2 ^ 440 : Nat) : Int) : Int) = (-230507670140386941498643101050510666286261169172890381237699381180829177105089466077673302803163725418718211618816957603945465853305 : Int) * 1099511627776 * ((7 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS003G033082P01AtanDown * q11EdgeS003G033082P01AtanH0) = N3.frac (-230507670140386941498643101050510666286261169172890381237699381180829177105089466077673302803163725418718211618816957603945465853305) (((7 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (-q11EdgeS003G033082P01AtanDown) = N3.frac (12752888115) (1099511627776) := (congrArg (fun a : Rat => -a) hBridge4).trans (N3.neg (-12752888115) (1099511627776))
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (12752888115 : Int) * (18505575432112833421684472274089574902250930701001096917701742037670611574729792790280925958707546328877819990898681640625 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (235999532989427742682374689744283962216318180884485507483721679147005424636153008811586308169996448338357831849041205263895263671875 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge22 : ((-q11EdgeS003G033082P01AtanDown) * q11EdgeS003G033082P01AtanP6) = N3.frac (235999532989427742682374689744283962216318180884485507483721679147005424636153008811586308169996448338357831849041205263895263671875) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hBridge23 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt24 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt27 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (235999532989427742682374689744283962216318180884485507483721679147005424636153008811586308169996448338357831849041205263895263671875 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (235999532989427742682374689744283962216318180884485507483721679147005424636153008811586308169996448338357831849041205263895263671875 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge29 : (((-q11EdgeS003G033082P01AtanDown) * q11EdgeS003G033082P01AtanP6) / (13 : Rat)) = N3.frac (235999532989427742682374689744283962216318180884485507483721679147005424636153008811586308169996448338357831849041205263895263671875) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge22 hBridge23).trans (N3.div hInt24 hInt27 hInt25 hInt26 hInt28)
  have hInt30 : (((7 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 7 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6)
  have hInt31 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt32 : (((91 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 91 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 90)
  have hInt33 : ((-230507670140386941498643101050510666286261169172890381237699381180829177105089466077673302803163725418718211618816957603945465853305 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (235999532989427742682374689744283962216318180884485507483721679147005424636153008811586308169996448338357831849041205263895263671875 : Int) * ((7 * 2 ^ 440 : Nat) : Int)) * (((91 * 2 ^ 520 : Nat) : Int) : Int) = (-3622666762675036274769763396952997566452656434822947960563709362123613472092985839584067897848923855757113652429128903241985494826049756779787905255261354965 : Int) * ((7 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((q11EdgeS003G033082P01AtanDown * q11EdgeS003G033082P01AtanH0) - (((-q11EdgeS003G033082P01AtanDown) * q11EdgeS003G033082P01AtanP6) / (13 : Rat))) = N3.frac (-3622666762675036274769763396952997566452656434822947960563709362123613472092985839584067897848923855757113652429128903241985494826049756779787905255261354965) (((91 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge29).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (((7 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 7 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6)
  have hInt36 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt37 : (((91 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 91 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 90)
  have hInt38 : ((-230507670140386941498643101050510666286261169172890381237699381180829177105089466077673302803163725418718211618816957603945465853305 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (235999532989427742682374689744283962216318180884485507483721679147005424636153008811586308169996448338357831849041205263895263671875 : Int) * ((7 * 2 ^ 440 : Nat) : Int)) * (((91 * 2 ^ 520 : Nat) : Int) : Int) = (-3622666762675036274769760092959535714464258881577291540588238333669081089295881067480559839772978949614990290220814523291708757816403870202914210721569948715 : Int) * ((7 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge39 : ((q11EdgeS003G033082P01AtanDown * q11EdgeS003G033082P01AtanH0) + (((-q11EdgeS003G033082P01AtanDown) * q11EdgeS003G033082P01AtanP6) / (13 : Rat))) = N3.frac (-3622666762675036274769760092959535714464258881577291540588238333669081089295881067480559839772978949614990290220814523291708757816403870202914210721569948715) (((91 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge29).trans (N3.add hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((-6376444057 : Int) * 1099511627776 - (-12752888115 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := rfl
  have hBridge44 : (q11EdgeS003G033082P01AtanUp - q11EdgeS003G033082P01AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (((91 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 91 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 90)
  have hInt46 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (((91 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 91 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 90)
  have hInt48 : ((-3622666762675036274769760092959535714464258881577291540588238333669081089295881067480559839772978949614990290220814523291708757816403870202914210721569948715 : Int) * 1099511627776 + (1 : Int) * ((91 * 2 ^ 520 : Nat) : Int)) * (((91 * 2 ^ 520 : Nat) : Int) : Int) = (-3622666762390957156691004799903810366553080747754169109605725958940897805969972239247961168342031094236212520845270272559660755132918104416098976758697542699 : Int) * ((91 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge49 : (((q11EdgeS003G033082P01AtanDown * q11EdgeS003G033082P01AtanH0) + (((-q11EdgeS003G033082P01AtanDown) * q11EdgeS003G033082P01AtanP6) / (13 : Rat))) + (q11EdgeS003G033082P01AtanUp - q11EdgeS003G033082P01AtanDown)) = N3.frac (-3622666762390957156691004799903810366553080747754169109605725958940897805969972239247961168342031094236212520845270272559660755132918104416098976758697542699) (((91 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge39 hBridge44).trans (N3.add hInt45 hInt46 hInt47 hInt48)
  have hInt50 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge51 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt50
  have hBridge52 : q11EdgeS003G033082P01AtanSeries.lo = N3.frac (-3622666762675036274769763396952997566452656434822947960563709362123613472092985839584067897848923855757113652429128903241985494826049756779787905255261354965) (((91 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_2160922e363a5bcc
  have hBridge53 : q11EdgeS003G033082P01AtanSeries.hi = N3.frac (-3622666762390957156691004799903810366553080747754169109605725958940897805969972239247961168342031094236212520845270272559660755132918104416098976758697542699) (((91 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_d141d769b0723506
  have hInt54 : (((91 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 91 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 90)
  have hInt55 : (((91 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 91 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 90)
  have hInt56 : (-3622666762675036274769763396952997566452656434822947960563709362123613472092985839584067897848923855757113652429128903241985494826049756779787905255261354965 : Int) * ((91 * 2 ^ 520 : Nat) : Int) = (-3622666762675036274769763396952997566452656434822947960563709362123613472092985839584067897848923855757113652429128903241985494826049756779787905255261354965 : Int) * ((91 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge57 : ((q11EdgeS003G033082P01AtanDown * q11EdgeS003G033082P01AtanH0) - (((-q11EdgeS003G033082P01AtanDown) * q11EdgeS003G033082P01AtanP6) / (13 : Rat))) = q11EdgeS003G033082P01AtanSeries.lo := by simpa only [hBridge34, hBridge52] using N3.eq hInt54 hInt55 hInt56
  have hInt58 : (((91 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 91 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 90)
  have hInt59 : (((91 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 91 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 90)
  have hInt60 : (-3622666762390957156691004799903810366553080747754169109605725958940897805969972239247961168342031094236212520845270272559660755132918104416098976758697542699 : Int) * ((91 * 2 ^ 520 : Nat) : Int) = (-3622666762390957156691004799903810366553080747754169109605725958940897805969972239247961168342031094236212520845270272559660755132918104416098976758697542699 : Int) * ((91 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge61 : (((q11EdgeS003G033082P01AtanDown * q11EdgeS003G033082P01AtanH0) + (((-q11EdgeS003G033082P01AtanDown) * q11EdgeS003G033082P01AtanP6) / (13 : Rat))) + (q11EdgeS003G033082P01AtanUp - q11EdgeS003G033082P01AtanDown)) = q11EdgeS003G033082P01AtanSeries.hi := by simpa only [hBridge49, hBridge53] using N3.eq hInt58 hInt59 hInt60
  simp only [q11QIFields082, q11AtserFinish082, abs_of_neg hBridge11, nAtan, hBridge51]
  exact ⟨hBridge57, hBridge61⟩
private theorem root158SharedFracBridge_2d18d8b4bccb80c2 : q11EdgeS003G033082P01AtanShifted.lo = N3.frac (34759521778925686444859121765178889565596935982182175043341375821438604296082971859868490787317957241441704442781255712253378482725778563079579940944386122686217280786822951) (((43392181396484375 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G033082P01AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_93fbb31099e0b7d7 : q11EdgeS003G033082P01AtanShifted.hi = N3.frac (34759521779061145924526525550942187926403843950600861735450246335114177863653615177626093078041795791181567866550277221035411785047096431524531489236802708061499681191987417) (((43392181396484375 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G033082P01AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G033082P01AtanShifted_exact : atanS q11EdgeS003G033082P01AtanReduced = q11EdgeS003G033082P01AtanShifted := by
  refine q11AtanS082_exact q11EdgeS003G033082P01AtanReduced q11EdgeS003G033082P01AtanRatio q11EdgeS003G033082P01AtanIndex q11EdgeS003G033082P01AtanSeries q11EdgeS003G033082P01AtanShifted
    q11EdgeS003G033082P01AtanIndex_exact q11EdgeS003G033082P01AtanRatio_exact q11EdgeS003G033082P01AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt4 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge5 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt4
  have hBridge6 : (atTab 1).lo = N3.frac (244978663126864154172) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : (atTab 1).hi = N3.frac (244978663126864154174) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS003G033082P01AtanSeries.lo = N3.frac (-3622666762675036274769763396952997566452656434822947960563709362123613472092985839584067897848923855757113652429128903241985494826049756779787905255261354965) (((91 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_2160922e363a5bcc
  have hBridge9 : q11EdgeS003G033082P01AtanSeries.hi = N3.frac (-3622666762390957156691004799903810366553080747754169109605725958940897805969972239247961168342031094236212520845270272559660755132918104416098976758697542699) (((91 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_d141d769b0723506
  have hInt10 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (((91 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 91 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 90)
  have hInt12 : (((43392181396484375 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 43392181396484375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 43392181396484374)
  have hInt13 : ((244978663126864154172 : Int) * ((91 * 2 ^ 520 : Nat) : Int) + (-3622666762675036274769763396952997566452656434822947960563709362123613472092985839584067897848923855757113652429128903241985494826049756779787905255261354965 : Int) * 1000000000000000000000) * (((43392181396484375 * 2 ^ 520 : Nat) : Int) : Int) = (34759521778925686444859121765178889565596935982182175043341375821438604296082971859868490787317957241441704442781255712253378482725778563079579940944386122686217280786822951 : Int) * 1000000000000000000000 * ((91 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge14 : ((atTab 1).lo + q11EdgeS003G033082P01AtanSeries.lo) = N3.frac (34759521778925686444859121765178889565596935982182175043341375821438604296082971859868490787317957241441704442781255712253378482725778563079579940944386122686217280786822951) (((43392181396484375 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge6 hBridge8).trans (N3.add hInt10 hInt11 hInt12 hInt13)
  have hInt15 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (((91 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 91 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 90)
  have hInt17 : (((43392181396484375 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 43392181396484375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 43392181396484374)
  have hInt18 : ((244978663126864154174 : Int) * ((91 * 2 ^ 520 : Nat) : Int) + (-3622666762390957156691004799903810366553080747754169109605725958940897805969972239247961168342031094236212520845270272559660755132918104416098976758697542699 : Int) * 1000000000000000000000) * (((43392181396484375 * 2 ^ 520 : Nat) : Int) : Int) = (34759521779061145924526525550942187926403843950600861735450246335114177863653615177626093078041795791181567866550277221035411785047096431524531489236802708061499681191987417 : Int) * 1000000000000000000000 * ((91 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge19 : ((atTab 1).hi + q11EdgeS003G033082P01AtanSeries.hi) = N3.frac (34759521779061145924526525550942187926403843950600861735450246335114177863653615177626093078041795791181567866550277221035411785047096431524531489236802708061499681191987417) (((43392181396484375 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge7 hBridge9).trans (N3.add hInt15 hInt16 hInt17 hInt18)
  have hBridge20 : q11EdgeS003G033082P01AtanShifted.lo = N3.frac (34759521778925686444859121765178889565596935982182175043341375821438604296082971859868490787317957241441704442781255712253378482725778563079579940944386122686217280786822951) (((43392181396484375 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_2d18d8b4bccb80c2
  have hBridge21 : q11EdgeS003G033082P01AtanShifted.hi = N3.frac (34759521779061145924526525550942187926403843950600861735450246335114177863653615177626093078041795791181567866550277221035411785047096431524531489236802708061499681191987417) (((43392181396484375 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_93fbb31099e0b7d7
  have hInt22 : (((43392181396484375 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 43392181396484375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 43392181396484374)
  have hInt23 : (((43392181396484375 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 43392181396484375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 43392181396484374)
  have hInt24 : (34759521778925686444859121765178889565596935982182175043341375821438604296082971859868490787317957241441704442781255712253378482725778563079579940944386122686217280786822951 : Int) * ((43392181396484375 * 2 ^ 520 : Nat) : Int) = (34759521778925686444859121765178889565596935982182175043341375821438604296082971859868490787317957241441704442781255712253378482725778563079579940944386122686217280786822951 : Int) * ((43392181396484375 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((atTab 1).lo + q11EdgeS003G033082P01AtanSeries.lo) = q11EdgeS003G033082P01AtanShifted.lo := by simpa only [hBridge14, hBridge20] using N3.eq hInt22 hInt23 hInt24
  have hInt26 : (((43392181396484375 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 43392181396484375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 43392181396484374)
  have hInt27 : (((43392181396484375 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 43392181396484375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 43392181396484374)
  have hInt28 : (34759521779061145924526525550942187926403843950600861735450246335114177863653615177626093078041795791181567866550277221035411785047096431524531489236802708061499681191987417 : Int) * ((43392181396484375 * 2 ^ 520 : Nat) : Int) = (34759521779061145924526525550942187926403843950600861735450246335114177863653615177626093078041795791181567866550277221035411785047096431524531489236802708061499681191987417 : Int) * ((43392181396484375 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge29 : ((atTab 1).hi + q11EdgeS003G033082P01AtanSeries.hi) = q11EdgeS003G033082P01AtanShifted.hi := by simpa only [hBridge19, hBridge21] using N3.eq hInt26 hInt27 hInt28
  simp only [q11QIFields082, q11EdgeS003G033082P01AtanIndex, add]
  exact ⟨hBridge25, hBridge29⟩
private theorem root158SharedFracBridge_df24e4002df98cf7 : q11EdgeS003G033082P01AtanPositive.lo = N3.frac (199193740629630742257018612104263857093085376392145871172507150904003167128111047980036593262361106749087895022316925752805287361010803522082577318627994707529257083779184423) (((43392181396484375 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G033082P01AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_b30798d6ac29d81a : q11EdgeS003G033082P01AtanPositive.hi = N3.frac (199193740629766201737430712253323527729320285016592836671745307483153537935289140084036065991767008760063702392090090457339147383971141306682125792784600219824171724210931929) (((43392181396484375 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G033082P01AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G033082P01AtanPositive_exact : atanP q11EdgeS003G033082P01AtanMagnitude = q11EdgeS003G033082P01AtanPositive := by
  refine q11AtanP082_exact q11EdgeS003G033082P01AtanMagnitude q11EdgeS003G033082P01AtanReduced q11EdgeS003G033082P01AtanShifted q11EdgeS003G033082P01AtanPositive
    q11EdgeS003G033082P01AtanReduced_exact q11EdgeS003G033082P01AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G033082P01AtanMagnitude = N3.frac (179336496523856824049) (42630442487500000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (42630442487500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 42630442487499999999 rfl
  have hInt7 : (1 : Int) * 42630442487500000000 < (179336496523856824049 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 136706054036356824048 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS003G033082P01AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS003G033082P01AtanShifted.lo = N3.frac (34759521778925686444859121765178889565596935982182175043341375821438604296082971859868490787317957241441704442781255712253378482725778563079579940944386122686217280786822951) (((43392181396484375 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_2d18d8b4bccb80c2
  have hBridge24 : q11EdgeS003G033082P01AtanShifted.hi = N3.frac (34759521779061145924526525550942187926403843950600861735450246335114177863653615177626093078041795791181567866550277221035411785047096431524531489236802708061499681191987417) (((43392181396484375 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_93fbb31099e0b7d7
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((43392181396484375 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 43392181396484375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 43392181396484374)
  have hInt32 : (((43392181396484375 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 43392181396484375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 43392181396484374)
  have hInt33 : ((157079632679489661923 : Int) * ((43392181396484375 * 2 ^ 520 : Nat) : Int) - (34759521779061145924526525550942187926403843950600861735450246335114177863653615177626093078041795791181567866550277221035411785047096431524531489236802708061499681191987417 : Int) * 100000000000000000000) * (((43392181396484375 * 2 ^ 520 : Nat) : Int) : Int) = (199193740629630742257018612104263857093085376392145871172507150904003167128111047980036593262361106749087895022316925752805287361010803522082577318627994707529257083779184423 : Int) * 100000000000000000000 * ((43392181396484375 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS003G033082P01AtanShifted.hi) = N3.frac (199193740629630742257018612104263857093085376392145871172507150904003167128111047980036593262361106749087895022316925752805287361010803522082577318627994707529257083779184423) (((43392181396484375 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((43392181396484375 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 43392181396484375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 43392181396484374)
  have hInt42 : (((43392181396484375 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 43392181396484375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 43392181396484374)
  have hInt43 : ((314159265358979323847 : Int) * ((43392181396484375 * 2 ^ 520 : Nat) : Int) - (34759521778925686444859121765178889565596935982182175043341375821438604296082971859868490787317957241441704442781255712253378482725778563079579940944386122686217280786822951 : Int) * 200000000000000000000) * (((43392181396484375 * 2 ^ 520 : Nat) : Int) : Int) = (199193740629766201737430712253323527729320285016592836671745307483153537935289140084036065991767008760063702392090090457339147383971141306682125792784600219824171724210931929 : Int) * 200000000000000000000 * ((43392181396484375 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS003G033082P01AtanShifted.lo) = N3.frac (199193740629766201737430712253323527729320285016592836671745307483153537935289140084036065991767008760063702392090090457339147383971141306682125792784600219824171724210931929) (((43392181396484375 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS003G033082P01AtanPositive.lo = N3.frac (199193740629630742257018612104263857093085376392145871172507150904003167128111047980036593262361106749087895022316925752805287361010803522082577318627994707529257083779184423) (((43392181396484375 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_df24e4002df98cf7
  have hBridge46 : q11EdgeS003G033082P01AtanPositive.hi = N3.frac (199193740629766201737430712253323527729320285016592836671745307483153537935289140084036065991767008760063702392090090457339147383971141306682125792784600219824171724210931929) (((43392181396484375 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_b30798d6ac29d81a
  have hInt47 : (((43392181396484375 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 43392181396484375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 43392181396484374)
  have hInt48 : (((43392181396484375 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 43392181396484375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 43392181396484374)
  have hInt49 : (199193740629630742257018612104263857093085376392145871172507150904003167128111047980036593262361106749087895022316925752805287361010803522082577318627994707529257083779184423 : Int) * ((43392181396484375 * 2 ^ 520 : Nat) : Int) = (199193740629630742257018612104263857093085376392145871172507150904003167128111047980036593262361106749087895022316925752805287361010803522082577318627994707529257083779184423 : Int) * ((43392181396484375 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS003G033082P01AtanShifted.hi) = q11EdgeS003G033082P01AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((43392181396484375 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 43392181396484375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 43392181396484374)
  have hInt52 : (((43392181396484375 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 43392181396484375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 43392181396484374)
  have hInt53 : (199193740629766201737430712253323527729320285016592836671745307483153537935289140084036065991767008760063702392090090457339147383971141306682125792784600219824171724210931929 : Int) * ((43392181396484375 * 2 ^ 520 : Nat) : Int) = (199193740629766201737430712253323527729320285016592836671745307483153537935289140084036065991767008760063702392090090457339147383971141306682125792784600219824171724210931929 : Int) * ((43392181396484375 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS003G033082P01AtanShifted.lo) = q11EdgeS003G033082P01AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS003G033082P01AtanValue_exact : atanI q11EdgeS003G033082P01AtanArgument = q11EdgeS003G033082P01AtanValue := by
  refine q11AtanI082_exact q11EdgeS003G033082P01AtanArgument q11EdgeS003G033082P01AtanMagnitude q11EdgeS003G033082P01AtanPositive q11EdgeS003G033082P01AtanValue
    q11EdgeS003G033082P01AtanMagnitude_exact q11EdgeS003G033082P01AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G033082P01AtanArgument = N3.frac (179336496523856824049) (42630442487500000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (42630442487500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 42630442487499999999 rfl
  have hInt7 : (0 : Int) * 42630442487500000000 ≤ (179336496523856824049 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 179336496523856824049 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS003G033082P01AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS003G033082P01AtanPositive.lo = N3.frac (199193740629630742257018612104263857093085376392145871172507150904003167128111047980036593262361106749087895022316925752805287361010803522082577318627994707529257083779184423) (((43392181396484375 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_df24e4002df98cf7
  have hBridge10 : q11EdgeS003G033082P01AtanPositive.hi = N3.frac (199193740629766201737430712253323527729320285016592836671745307483153537935289140084036065991767008760063702392090090457339147383971141306682125792784600219824171724210931929) (((43392181396484375 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_b30798d6ac29d81a
  have hInt11 : 0 < ((43392181396484375 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 43392181396484375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 43392181396484374)
  have hInt12 : (1470504253794 : Int) * ((43392181396484375 * 2 ^ 520 : Nat) : Int) ≤ (199193740629630742257018612104263857093085376392145871172507150904003167128111047980036593262361106749087895022316925752805287361010803522082577318627994707529257083779184423 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 28155967729253022246171134655495152074160686040431410126051597089720917236351951937411094530046530150674752539076022531332623888447323255005476122995747330029870678433333248 rfl
  have hInt13 : (199193740629630742257018612104263857093085376392145871172507150904003167128111047980036593262361106749087895022316925752805287361010803522082577318627994707529257083779184423 : Int) * 1099511627776 < ((1470504253794 : Int)+1) * ((43392181396484375 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 120783304930021432839428996550160609351696527054528037795438160158653170500060740309777694670782108999690591588727960699586761284390462128920971882320860669970129321566666751 rfl
  have hBridge14 : (rdn q11EdgeS003G033082P01AtanPositive.lo) = N3.frac (1470504253794) 1099511627776 := root129_rdn_cert (1470504253794 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((43392181396484375 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 43392181396484375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 43392181396484374)
  have hInt16 : ((1470504253796 : Int)-1) * ((43392181396484375 * 2 ^ 520 : Nat) : Int) < (199193740629766201737430712253323527729320285016592836671745307483153537935289140084036065991767008760063702392090090457339147383971141306682125792784600219824171724210931929 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 28155968875577989339901700450913340228607576796529990435749829115721903894452200245027206838779670295418872576246560454066970547456745005625423683755116998114314428721659903 rfl
  have hInt17 : (199193740629766201737430712253323527729320285016592836671745307483153537935289140084036065991767008760063702392090090457339147383971141306682125792784600219824171724210931929 : Int) * 1099511627776 ≤ (1470504253796 : Int) * ((43392181396484375 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 120783303783696465745698430754742421197249636298429457485739928132652183841960492002161582362048968854946471551557422776852414625381040378301024321561491001885685571278340096 rfl
  have hBridge18 : (rup q11EdgeS003G033082P01AtanPositive.hi) = N3.frac (1470504253796) 1099511627776 := root129_rup_cert (1470504253796 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS003G033082P01AtanValue.lo = N3.frac (735252126897) (549755813888) := rfl
  have hBridge20 : q11EdgeS003G033082P01AtanValue.hi = N3.frac (367626063449) (274877906944) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1470504253794 : Int) * 549755813888 = (735252126897 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS003G033082P01AtanPositive.lo) = q11EdgeS003G033082P01AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1470504253796 : Int) * 274877906944 = (367626063449 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS003G033082P01AtanPositive.hi) = q11EdgeS003G033082P01AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS003G033082P01 : EV := ⟨⟨((289092197 : Rat) / 549755813888), ((289092199 : Rat) / 549755813888)⟩, ⟨((1500510900621 : Rat) / 2199023255552), ((1500510900623 : Rat) / 2199023255552)⟩, ⟨((735252126897 : Rat) / 549755813888), ((367626063449 : Rat) / 274877906944)⟩⟩
theorem q11EdgeS003G033082P01AtU_exact : edge q11EdgeS003G033082P01U q11EdgeS003G033082Y = q11EdgeS003G033082P01 := by
  refine q11Edge082_exact q11EdgeS003G033082P01U q11EdgeS003G033082Y q11EdgeS003G033082P01LogArgument q11EdgeS003G033082P01AtanArgument q11EdgeS003G033082P01LogValue q11EdgeS003G033082P01AtanValue q11EdgeS003G033082P01
    q11EdgeS003G033082P01LogArgument_exact q11EdgeS003G033082P01AtanArgument_exact q11EdgeS003G033082P01LogValue_exact q11EdgeS003G033082P01AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G033082P01U = N3.frac (1255355475666997768343) (652169695988199222500) := rfl
  have hBridge5 : q11EdgeS003G033082Y = N3.frac (119365238965000000) (260867878395279689) := rfl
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
  have hInt17 : 0 < (652169695988199222500 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 652169695988199222499 rfl
  have hInt18 : (0 : Int) * 652169695988199222500 ≤ (1255355475666997768343 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1255355475666997768343 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS003G033082P01U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (260867878395279689 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 260867878395279688 rfl
  have hInt22 : (0 : Int) * 260867878395279689 ≤ (119365238965000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 119365238965000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS003G033082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS003G033082P01LogValue.lo = N3.frac (1500510900621) (1099511627776) := rfl
  have hBridge25 : q11EdgeS003G033082P01LogValue.hi = N3.frac (1500510900623) (1099511627776) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (1500510900621 : Int) * (2199023255552 : Int) = (1500510900621 : Int) * 2 * 1099511627776 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G033082P01LogValue.lo) = N3.frac (1500510900621) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (1500510900623 : Int) * (2199023255552 : Int) = (1500510900623 : Int) * 2 * 1099511627776 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G033082P01LogValue.hi) = N3.frac (1500510900623) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS003G033082P01AtanValue.lo = N3.frac (735252126897) (549755813888) := rfl
  have hBridge37 : q11EdgeS003G033082P01AtanValue.hi = N3.frac (367626063449) (274877906944) := rfl
  have hInt38 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((1500510900621 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-698512354931 : Int) * 2199023255552 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G033082P01LogValue.lo) - (1 : Rat)) = N3.frac (-698512354931) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (652169695988199222500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (1434136328044327968035905208320000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (1255355475666997768343 : Int) * (-698512354931 : Int) * (1434136328044327968035905208320000 : Int) = (-876881309583680279123990531749333 : Int) * 652169695988199222500 * 2199023255552 := rfl
  have hBridge47 : (q11EdgeS003G033082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G033082P01LogValue.lo) - (1 : Rat))) = N3.frac (-876881309583680279123990531749333) (1434136328044327968035905208320000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (260867878395279689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (2240838012569262450056101888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (119365238965000000 : Int) * (735252126897 : Int) * (2240838012569262450056101888 : Int) = (1371305403540389202212578125 : Int) * 260867878395279689 * 549755813888 := rfl
  have hBridge52 : (q11EdgeS003G033082Y * q11EdgeS003G033082P01AtanValue.lo) = N3.frac (1371305403540389202212578125) (2240838012569262450056101888) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (1434136328044327968035905208320000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2240838012569262450056101888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (1434136328044327968035905208320000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-876881309583680279123990531749333 : Int) * 2240838012569262450056101888 + (1371305403540389202212578125 : Int) * 1434136328044327968035905208320000) * (1434136328044327968035905208320000 : Int) = (754148682168810292059468250667 : Int) * 1434136328044327968035905208320000 * 2240838012569262450056101888 := rfl
  have hBridge57 : ((q11EdgeS003G033082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G033082P01LogValue.lo) - (1 : Rat))) + (q11EdgeS003G033082Y * q11EdgeS003G033082P01AtanValue.lo)) = N3.frac (754148682168810292059468250667) (1434136328044327968035905208320000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((1500510900623 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-698512354929 : Int) * 2199023255552 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G033082P01LogValue.hi) - (1 : Rat)) = N3.frac (-698512354929) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (652169695988199222500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (1434136328044327968035905208320000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (1255355475666997768343 : Int) * (-698512354929 : Int) * (1434136328044327968035905208320000 : Int) = (-876881309581169568172656536212647 : Int) * 652169695988199222500 * 2199023255552 := rfl
  have hBridge67 : (q11EdgeS003G033082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G033082P01LogValue.hi) - (1 : Rat))) = N3.frac (-876881309581169568172656536212647) (1434136328044327968035905208320000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (260867878395279689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (1120419006284631225028050944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (119365238965000000 : Int) * (367626063449 : Int) * (1120419006284631225028050944 : Int) = (685652701771127142035703125 : Int) * 260867878395279689 * 274877906944 := rfl
  have hBridge72 : (q11EdgeS003G033082Y * q11EdgeS003G033082P01AtanValue.hi) = N3.frac (685652701771127142035703125) (1120419006284631225028050944) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (1434136328044327968035905208320000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (1120419006284631225028050944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (1434136328044327968035905208320000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-876881309581169568172656536212647 : Int) * 1120419006284631225028050944 + (685652701771127142035703125 : Int) * 1434136328044327968035905208320000) * (1434136328044327968035905208320000 : Int) = (754148685873173633043463787353 : Int) * 1434136328044327968035905208320000 * 1120419006284631225028050944 := rfl
  have hBridge77 : ((q11EdgeS003G033082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G033082P01LogValue.hi) - (1 : Rat))) + (q11EdgeS003G033082Y * q11EdgeS003G033082P01AtanValue.hi)) = N3.frac (754148685873173633043463787353) (1434136328044327968035905208320000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (1434136328044327968035905208320000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (578184394 : Int) * 1434136328044327968035905208320000 ≤ (754148682168810292059468250667 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1372858898903556680569921409646592 rfl
  have hInt80 : (754148682168810292059468250667 : Int) * 1099511627776 < ((578184394 : Int)+1) * 1434136328044327968035905208320000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 61277429140771287465983798673407 rfl
  have hBridge81 : (rdn ((q11EdgeS003G033082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G033082P01LogValue.lo) - (1 : Rat))) + (q11EdgeS003G033082Y * q11EdgeS003G033082P01AtanValue.lo))) = N3.frac (578184394) 1099511627776 := root129_rdn_cert (578184394 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (1434136328044327968035905208320000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((578184398 : Int)-1) * 1434136328044327968035905208320000 < (754148685873173633043463787353 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1143440481689627442568148369276927 rfl
  have hInt84 : (754148685873173633043463787353 : Int) * 1099511627776 ≤ (578184398 : Int) * 1434136328044327968035905208320000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 290695846354700525467756839043072 rfl
  have hBridge85 : (rup ((q11EdgeS003G033082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G033082P01LogValue.hi) - (1 : Rat))) + (q11EdgeS003G033082Y * q11EdgeS003G033082P01AtanValue.hi))) = N3.frac (578184398) 1099511627776 := root129_rup_cert (578184398 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS003G033082P01.g.lo = N3.frac (289092197) (549755813888) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (578184394 : Int) * 549755813888 = (289092197 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS003G033082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G033082P01LogValue.lo) - (1 : Rat))) + (q11EdgeS003G033082Y * q11EdgeS003G033082P01AtanValue.lo))) = q11EdgeS003G033082P01.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS003G033082P01.g.hi = N3.frac (289092199) (549755813888) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (578184398 : Int) * 549755813888 = (289092199 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS003G033082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G033082P01LogValue.hi) - (1 : Rat))) + (q11EdgeS003G033082Y * q11EdgeS003G033082P01AtanValue.hi))) = q11EdgeS003G033082P01.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS003G033082P01.l.lo = N3.frac (1500510900621) (2199023255552) := rfl
  have hInt97 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (1500510900621 : Int) * 2199023255552 = (1500510900621 : Int) * 2199023255552 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G033082P01LogValue.lo) = q11EdgeS003G033082P01.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS003G033082P01.l.hi = N3.frac (1500510900623) (2199023255552) := rfl
  have hInt102 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1500510900623 : Int) * 2199023255552 = (1500510900623 : Int) * 2199023255552 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G033082P01LogValue.hi) = q11EdgeS003G033082P01.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS003G033082P01.a.lo = N3.frac (735252126897) (549755813888) := rfl
  have hInt107 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (735252126897 : Int) * 549755813888 = (735252126897 : Int) * 549755813888 := rfl
  have hBridge110 : q11EdgeS003G033082P01AtanValue.lo = q11EdgeS003G033082P01.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS003G033082P01.a.hi = N3.frac (367626063449) (274877906944) := rfl
  have hInt112 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (367626063449 : Int) * 274877906944 = (367626063449 : Int) * 274877906944 := rfl
  have hBridge115 : q11EdgeS003G033082P01AtanValue.hi = q11EdgeS003G033082P01.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS003G033082P01_exact : edge (q11EdgeS003G033082X - pinnedEdge 1) q11EdgeS003G033082Y = q11EdgeS003G033082P01 := by
  rw [q11EdgeS003G033082P01U_exact]
  exact q11EdgeS003G033082P01AtU_exact

end Li2Lean.P0.Q11Data
end
