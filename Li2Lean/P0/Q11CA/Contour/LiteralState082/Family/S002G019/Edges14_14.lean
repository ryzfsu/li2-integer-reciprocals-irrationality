/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S002G019.Coordinates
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
def q11EdgeS002G019082E0U : Rat := ((3006902272625412930721 : Rat) / 1257308437913362645000)
def q11EdgeS002G019082E0LogArgument : Rat := ((9089369001196704417343073330137030345579841 : Rat) / 1580824508048140089032503051281396025000000)
def q11EdgeS002G019082E0AtanArgument : Rat := ((3006902272625412930721 : Rat) / 218878331675000000000)
theorem q11EdgeS002G019082E0U_exact : q11EdgeS002G019082X = q11EdgeS002G019082E0U := by
  have hBridge1 : q11EdgeS002G019082X = N3.frac (3006902272625412930721) (1257308437913362645000) := rfl
  have hBridge2 : q11EdgeS002G019082E0U = N3.frac (3006902272625412930721) (1257308437913362645000) := rfl
  have hInt3 : (1257308437913362645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1257308437913362645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (3006902272625412930721 : Int) * 1257308437913362645000 = (3006902272625412930721 : Int) * 1257308437913362645000 := rfl
  have hBridge6 : q11EdgeS002G019082X = q11EdgeS002G019082E0U := by simpa only [hBridge1, hBridge2] using N3.eq hInt3 hInt4 hInt5
  exact hBridge6
theorem q11EdgeS002G019082E0LogArgument_exact : q11EdgeS002G019082E0U ^ 2 + q11EdgeS002G019082Y ^ 2 = q11EdgeS002G019082E0LogArgument := by
  have hBridge1 : q11EdgeS002G019082E0U = N3.frac (3006902272625412930721) (1257308437913362645000) := rfl
  have hInt2 : (1257308437913362645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1257308437913362645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1580824508048140089032503051281396025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (3006902272625412930721 : Int) * (3006902272625412930721 : Int) * (1580824508048140089032503051281396025000000 : Int) = (9041461277119873109037448330137030345579841 : Int) * 1257308437913362645000 * 1257308437913362645000 := rfl
  have hBridge6 : (q11EdgeS002G019082E0U * q11EdgeS002G019082E0U) = N3.frac (9041461277119873109037448330137030345579841) (1580824508048140089032503051281396025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G019082E0U ^ 2) = (q11EdgeS002G019082E0U * q11EdgeS002G019082E0U) := pow_two q11EdgeS002G019082E0U
  have hBridge8 : (q11EdgeS002G019082E0U ^ 2) = N3.frac (9041461277119873109037448330137030345579841) (1580824508048140089032503051281396025000000) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G019082Y = N3.frac (43775666335000000) (251461687582672529) := rfl
  have hInt10 : (251461687582672529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (251461687582672529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (63232980321925603561300122051255841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (43775666335000000 : Int) * (43775666335000000 : Int) * (63232980321925603561300122051255841 : Int) = (1916308963073252332225000000000000 : Int) * 251461687582672529 * 251461687582672529 := rfl
  have hBridge14 : (q11EdgeS002G019082Y * q11EdgeS002G019082Y) = N3.frac (1916308963073252332225000000000000) (63232980321925603561300122051255841) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS002G019082Y ^ 2) = (q11EdgeS002G019082Y * q11EdgeS002G019082Y) := pow_two q11EdgeS002G019082Y
  have hBridge16 : (q11EdgeS002G019082Y ^ 2) = N3.frac (1916308963073252332225000000000000) (63232980321925603561300122051255841) := hBridge15.trans hBridge14
  have hInt17 : (1580824508048140089032503051281396025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (63232980321925603561300122051255841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1580824508048140089032503051281396025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((9041461277119873109037448330137030345579841 : Int) * 63232980321925603561300122051255841 + (1916308963073252332225000000000000 : Int) * 1580824508048140089032503051281396025000000) * (1580824508048140089032503051281396025000000 : Int) = (9089369001196704417343073330137030345579841 : Int) * 1580824508048140089032503051281396025000000 * 63232980321925603561300122051255841 := rfl
  have hBridge21 : ((q11EdgeS002G019082E0U ^ 2) + (q11EdgeS002G019082Y ^ 2)) = N3.frac (9089369001196704417343073330137030345579841) (1580824508048140089032503051281396025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS002G019082E0LogArgument = N3.frac (9089369001196704417343073330137030345579841) (1580824508048140089032503051281396025000000) := rfl
  have hInt23 : (1580824508048140089032503051281396025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1580824508048140089032503051281396025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (9089369001196704417343073330137030345579841 : Int) * 1580824508048140089032503051281396025000000 = (9089369001196704417343073330137030345579841 : Int) * 1580824508048140089032503051281396025000000 := rfl
  have hBridge26 : ((q11EdgeS002G019082E0U ^ 2) + (q11EdgeS002G019082Y ^ 2)) = q11EdgeS002G019082E0LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS002G019082E0AtanArgument_exact : q11EdgeS002G019082E0U / q11EdgeS002G019082Y = q11EdgeS002G019082E0AtanArgument := by
  have hBridge1 : q11EdgeS002G019082E0U = N3.frac (3006902272625412930721) (1257308437913362645000) := rfl
  have hBridge2 : q11EdgeS002G019082Y = N3.frac (43775666335000000) (251461687582672529) := rfl
  have hInt3 : (1257308437913362645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (251461687582672529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (218878331675000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (43775666335000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (3006902272625412930721 : Int) * 251461687582672529 * (218878331675000000000 : Int) = (3006902272625412930721 : Int) * 1257308437913362645000 * (43775666335000000 : Int) := rfl
  have hBridge8 : (q11EdgeS002G019082E0U / q11EdgeS002G019082Y) = N3.frac (3006902272625412930721) (218878331675000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS002G019082E0AtanArgument = N3.frac (3006902272625412930721) (218878331675000000000) := rfl
  have hInt10 : (218878331675000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (218878331675000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3006902272625412930721 : Int) * 218878331675000000000 = (3006902272625412930721 : Int) * 218878331675000000000 := rfl
  have hBridge13 : (q11EdgeS002G019082E0U / q11EdgeS002G019082Y) = q11EdgeS002G019082E0AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS002G019082E0LogK : Int := 3
def q11EdgeS002G019082E0LogDown : Rat := ((790241647245 : Rat) / 1099511627776)
def q11EdgeS002G019082E0LogUp : Rat := ((395120823623 : Rat) / 549755813888)
def q11EdgeS002G019082E0LogY : Rat := ((-309269980531 : Rat) / 1889753275021)
theorem q11EdgeS002G019082E0LogK_exact : logRed q11EdgeS002G019082E0LogArgument = q11EdgeS002G019082E0LogK := by
  have hBridge1 : q11EdgeS002G019082E0LogArgument = N3.frac (9089369001196704417343073330137030345579841) (1580824508048140089032503051281396025000000) := rfl
  have hInt2 : (1580824508048140089032503051281396025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (-239188742474294154790460639386160177098239 : Int) * 9089369001196704417343073330137030345579841 + (1375278995367691224363156841180304966310211 : Int) * 1580824508048140089032503051281396025000000 = 1 := rfl
  have hBridge4 : q11EdgeS002G019082E0LogArgument.num = (9089369001196704417343073330137030345579841 : Int) ∧ q11EdgeS002G019082E0LogArgument.den = (1580824508048140089032503051281396025000000 : Nat) := N3.canonical hInt2 (-239188742474294154790460639386160177098239) (1375278995367691224363156841180304966310211) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 142 ≤ 9089369001196704417343073330137030345579841 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (9089369001196704417343073330137030345579841 : Nat) < 2 ^ (142 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 9089369001196704417343073330137030345579841 = 142 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 140 ≤ 1580824508048140089032503051281396025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (1580824508048140089032503051281396025000000 : Nat) < 2 ^ (140 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 1580824508048140089032503051281396025000000 = 140 := N3.log2 hInt8 hInt9
  have hBridge11 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt12 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt13 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge14 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (2 : Int) = (4 : Rat) := hBridge14
  have hBridge16 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge15.trans hBridge11
  have hInt17 : (1580824508048140089032503051281396025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (6323298032192560356130012205125584100000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (9089369001196704417343073330137030345579841 : Int) * 1 * (6323298032192560356130012205125584100000000 : Int) = (9089369001196704417343073330137030345579841 : Int) * 1580824508048140089032503051281396025000000 * (4 : Int) := rfl
  have hBridge22 : (q11EdgeS002G019082E0LogArgument / pow2z (2 : Int)) = N3.frac (9089369001196704417343073330137030345579841) (6323298032192560356130012205125584100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt40 : 0 < (6323298032192560356130012205125584100000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6323298032192560356130012205125584099999999 rfl
  have hInt41 : (4 : Int) * 6323298032192560356130012205125584100000000 < (9089369001196704417343073330137030345579841 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1974914874819871827509171169908754636739522 rfl
  have hBridge42 : ((4 : Rat) / (3 : Rat)) < (q11EdgeS002G019082E0LogArgument / pow2z (2 : Int)) := by simpa only [hBridge30, hBridge22] using N3.lt hInt39 hInt40 hInt41
  have hInt43 : (142 : Int) - 140 = 2 := rfl
  have he : (Nat.log2 q11EdgeS002G019082E0LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS002G019082E0LogArgument.den : Int) = 2 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 9089369001196704417343073330137030345579841 : Int) - (Nat.log2 1580824508048140089032503051281396025000000 : Int)) = 2
    rw [hBridge7, hBridge10]
    exact hInt43
  exact root129_logRed_upper q11EdgeS002G019082E0LogArgument (2) he hBridge42
theorem q11EdgeS002G019082E0LogDown_exact : rdn (q11EdgeS002G019082E0LogArgument / pow2z q11EdgeS002G019082E0LogK) = q11EdgeS002G019082E0LogDown := by
  have hBridge1 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt2 : 0 ≤ (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3 rfl
  have hInt3 : ((2 : Int) ^ 3) = 8 := rfl
  have hBridge4 : pow2z (3 : Int) = (8 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (3 : Int) = (8 : Rat) := hBridge4
  have hBridge6 : pow2z (3 : Int) = N3.frac (8) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS002G019082E0LogK = pow2z (3 : Int) := by simp only [q11EdgeS002G019082E0LogK]
  have hBridge8 : pow2z q11EdgeS002G019082E0LogK = N3.frac (8) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G019082E0LogArgument = N3.frac (9089369001196704417343073330137030345579841) (1580824508048140089032503051281396025000000) := rfl
  have hInt10 : (1580824508048140089032503051281396025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (12646596064385120712260024410251168200000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9089369001196704417343073330137030345579841 : Int) * 1 * (12646596064385120712260024410251168200000000 : Int) = (9089369001196704417343073330137030345579841 : Int) * 1580824508048140089032503051281396025000000 * (8 : Int) := rfl
  have hBridge15 : (q11EdgeS002G019082E0LogArgument / pow2z q11EdgeS002G019082E0LogK) = N3.frac (9089369001196704417343073330137030345579841) (12646596064385120712260024410251168200000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (12646596064385120712260024410251168200000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (790241647245 : Int) * 12646596064385120712260024410251168200000000 ≤ (9089369001196704417343073330137030345579841 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 671896155082845536706449849637175481263616 rfl
  have hInt18 : (9089369001196704417343073330137030345579841 : Int) * 1099511627776 < ((790241647245 : Int)+1) * 12646596064385120712260024410251168200000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 11974699909302275175553574560613992718736383 rfl
  have hBridge19 : (rdn (q11EdgeS002G019082E0LogArgument / pow2z q11EdgeS002G019082E0LogK)) = N3.frac (790241647245) 1099511627776 := root129_rdn_cert (790241647245 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS002G019082E0LogDown = N3.frac (790241647245) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (790241647245 : Int) * 1099511627776 = (790241647245 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS002G019082E0LogArgument / pow2z q11EdgeS002G019082E0LogK)) = q11EdgeS002G019082E0LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS002G019082E0LogUp_exact : rup (q11EdgeS002G019082E0LogArgument / pow2z q11EdgeS002G019082E0LogK) = q11EdgeS002G019082E0LogUp := by
  have hBridge1 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt2 : 0 ≤ (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3 rfl
  have hInt3 : ((2 : Int) ^ 3) = 8 := rfl
  have hBridge4 : pow2z (3 : Int) = (8 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (3 : Int) = (8 : Rat) := hBridge4
  have hBridge6 : pow2z (3 : Int) = N3.frac (8) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS002G019082E0LogK = pow2z (3 : Int) := by simp only [q11EdgeS002G019082E0LogK]
  have hBridge8 : pow2z q11EdgeS002G019082E0LogK = N3.frac (8) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G019082E0LogArgument = N3.frac (9089369001196704417343073330137030345579841) (1580824508048140089032503051281396025000000) := rfl
  have hInt10 : (1580824508048140089032503051281396025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (12646596064385120712260024410251168200000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9089369001196704417343073330137030345579841 : Int) * 1 * (12646596064385120712260024410251168200000000 : Int) = (9089369001196704417343073330137030345579841 : Int) * 1580824508048140089032503051281396025000000 * (8 : Int) := rfl
  have hBridge15 : (q11EdgeS002G019082E0LogArgument / pow2z q11EdgeS002G019082E0LogK) = N3.frac (9089369001196704417343073330137030345579841) (12646596064385120712260024410251168200000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (12646596064385120712260024410251168200000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((790241647246 : Int)-1) * 12646596064385120712260024410251168200000000 < (9089369001196704417343073330137030345579841 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 671896155082845536706449849637175481263615 rfl
  have hInt18 : (9089369001196704417343073330137030345579841 : Int) * 1099511627776 ≤ (790241647246 : Int) * 12646596064385120712260024410251168200000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 11974699909302275175553574560613992718736384 rfl
  have hBridge19 : (rup (q11EdgeS002G019082E0LogArgument / pow2z q11EdgeS002G019082E0LogK)) = N3.frac (790241647246) 1099511627776 := root129_rup_cert (790241647246 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS002G019082E0LogUp = N3.frac (395120823623) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (790241647246 : Int) * 549755813888 = (395120823623 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS002G019082E0LogArgument / pow2z q11EdgeS002G019082E0LogK)) = q11EdgeS002G019082E0LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS002G019082E0LogY_exact : logCoordinate q11EdgeS002G019082E0LogDown = q11EdgeS002G019082E0LogY := by
  have hBridge1 : q11EdgeS002G019082E0LogDown = N3.frac (790241647245) (1099511627776) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((790241647245 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-309269980531 : Int) * 1099511627776 * 1 := rfl
  have hBridge7 : (q11EdgeS002G019082E0LogDown - (1 : Rat)) = N3.frac (-309269980531) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((790241647245 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (1889753275021 : Int) * 1099511627776 * 1 := rfl
  have hBridge13 : (q11EdgeS002G019082E0LogDown + (1 : Rat)) = N3.frac (1889753275021) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1889753275021 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1889753275021 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-309269980531 : Int) * 1099511627776 * (1889753275021 : Int) = (-309269980531 : Int) * 1099511627776 * (1889753275021 : Int) := rfl
  have hBridge19 : ((q11EdgeS002G019082E0LogDown - (1 : Rat)) / (q11EdgeS002G019082E0LogDown + (1 : Rat))) = N3.frac (-309269980531) (1889753275021) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS002G019082E0LogDown = ((q11EdgeS002G019082E0LogDown - (1 : Rat)) / (q11EdgeS002G019082E0LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS002G019082E0LogDown = N3.frac (-309269980531) (1889753275021) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS002G019082E0LogY = N3.frac (-309269980531) (1889753275021) := rfl
  have hInt23 : (1889753275021 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1889753275021 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-309269980531 : Int) * 1889753275021 = (-309269980531 : Int) * 1889753275021 := rfl
  have hBridge26 : logCoordinate q11EdgeS002G019082E0LogDown = q11EdgeS002G019082E0LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS002G019082E0LogH0 : Rat := ((2030847673560520071053269123056233539222126170455589236096927509784067665550775709867087973998573841460366968531521593435450828 : Rat) / 2012585343243419339502361547210668589095982066916779737072046339291278697383541363131740294309079354076035467419890406868216465)
def q11EdgeS002G019082E0LogH1 : Rat := ((190932851998748148097941901050817139588525006076201355553865029797507344605265684320760745728894575683 : Rat) / 563565102113596903803253779777667259101872758517351067546955781568683687693577960920950652381310685865)
def q11EdgeS002G019082E0LogH2 : Rat := ((32178618555266840673792207211287085504742683786676192673560710714780747543648 : Rat) / 157809767116988765674318619656937733392927960732109560593928433539264866859265)
def q11EdgeS002G019082E0LogH3 : Rat := ((1289448063982245191042500819759859128662097590081119 : Rat) / 8837993163209877187596039184858071556716180021075333)
def q11EdgeS002G019082E0LogH4 : Rat := ((40143673132697353959432500 : Rat) / 353545576604806930992493659)
def q11EdgeS002G019082E0LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS002G019082E0LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS002G019082E0LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS002G019082E0LogP1 : Rat := ((95647920857645119041961 : Rat) / 3571167440452595262550441)
def q11EdgeS002G019082E0LogP2 : Rat := ((9148524764390344204587074958739454678478725521 : Rat) / 12753236887748740530441614985365182621524069294481)
def q11EdgeS002G019082E0LogP3 : Rat := ((875037372628614101866693144120140143949456810397225866190027800586681 : Rat) / 45543944333907291680900034533026762883961893429180248367656113575545416121)
def q11EdgeS002G019082E0LogP4 : Rat := ((83695505364663402940449843906759074931096184118963244590026856367793281572192052600456721441 : Rat) / 162645051115035181472800513644348415325215803323910842004893443454165566433933033454819813097059361)
def q11EdgeS002G019082E0LogP5 : Rat := ((8005301073259937653129741144419876800011520954697288073825190600573688521348593333196410387274767753784060967385801 : Rat) / 580832710892761714142095684620683575496675921188103820222812796332259364324254361654181903119503421089764925662306033728201)
def q11EdgeS002G019082E0LogP6 : Rat := ((765690403496788047794298615388278632685516447625432374869818594381563396487349930197724518785376365953876412835569901577303399807794595761 : Rat) / 2074250865490046098507233522414127487660567822188270984778509594008761974350091643091613484783129153285697628892268807622306439281321363895046686641)
theorem q11EdgeS002G019082E0LogH6_exact : hsum (q11EdgeS002G019082E0LogY ^ 2) 6 0 = q11EdgeS002G019082E0LogH6 := by
  have hBridge1 : q11EdgeS002G019082E0LogY = N3.frac (-309269980531) (1889753275021) := rfl
  have hInt2 : (1889753275021 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1889753275021 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3571167440452595262550441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-309269980531 : Int) * (-309269980531 : Int) * (3571167440452595262550441 : Int) = (95647920857645119041961 : Int) * 1889753275021 * 1889753275021 := rfl
  have hBridge6 : (q11EdgeS002G019082E0LogY * q11EdgeS002G019082E0LogY) = N3.frac (95647920857645119041961) (3571167440452595262550441) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G019082E0LogY ^ 2) = (q11EdgeS002G019082E0LogY * q11EdgeS002G019082E0LogY) := pow_two q11EdgeS002G019082E0LogY
  have hBridge8 : (q11EdgeS002G019082E0LogY ^ 2) = N3.frac (95647920857645119041961) (3571167440452595262550441) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G019082E0LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS002G019082E0LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS002G019082E0LogH5_exact : hsum (q11EdgeS002G019082E0LogY ^ 2) 5 1 = q11EdgeS002G019082E0LogH5 := by
  have hBridge1 : q11EdgeS002G019082E0LogY = N3.frac (-309269980531) (1889753275021) := rfl
  have hInt2 : (1889753275021 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1889753275021 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3571167440452595262550441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-309269980531 : Int) * (-309269980531 : Int) * (3571167440452595262550441 : Int) = (95647920857645119041961 : Int) * 1889753275021 * 1889753275021 := rfl
  have hBridge6 : (q11EdgeS002G019082E0LogY * q11EdgeS002G019082E0LogY) = N3.frac (95647920857645119041961) (3571167440452595262550441) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G019082E0LogY ^ 2) = (q11EdgeS002G019082E0LogY * q11EdgeS002G019082E0LogY) := pow_two q11EdgeS002G019082E0LogY
  have hBridge8 : (q11EdgeS002G019082E0LogY ^ 2) = N3.frac (95647920857645119041961) (3571167440452595262550441) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G019082E0LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G019082E0LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (3571167440452595262550441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (95647920857645119041961 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 3571167440452595262550441 * 1 := rfl
  have hBridge23 : ((q11EdgeS002G019082E0LogY ^ 2) * q11EdgeS002G019082E0LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS002G019082E0LogY ^ 2) * q11EdgeS002G019082E0LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS002G019082E0LogY ^ 2) * q11EdgeS002G019082E0LogH6)) = q11EdgeS002G019082E0LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G019082E0LogY ^ 2) 5 0 q11EdgeS002G019082E0LogH6 q11EdgeS002G019082E0LogH5 q11EdgeS002G019082E0LogH6_exact hBridge32
theorem q11EdgeS002G019082E0LogH4_exact : hsum (q11EdgeS002G019082E0LogY ^ 2) 4 2 = q11EdgeS002G019082E0LogH4 := by
  have hBridge1 : q11EdgeS002G019082E0LogY = N3.frac (-309269980531) (1889753275021) := rfl
  have hInt2 : (1889753275021 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1889753275021 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3571167440452595262550441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-309269980531 : Int) * (-309269980531 : Int) * (3571167440452595262550441 : Int) = (95647920857645119041961 : Int) * 1889753275021 * 1889753275021 := rfl
  have hBridge6 : (q11EdgeS002G019082E0LogY * q11EdgeS002G019082E0LogY) = N3.frac (95647920857645119041961) (3571167440452595262550441) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G019082E0LogY ^ 2) = (q11EdgeS002G019082E0LogY * q11EdgeS002G019082E0LogY) := pow_two q11EdgeS002G019082E0LogY
  have hBridge8 : (q11EdgeS002G019082E0LogY ^ 2) = N3.frac (95647920857645119041961) (3571167440452595262550441) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G019082E0LogH4 = N3.frac (40143673132697353959432500) (353545576604806930992493659) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G019082E0LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (3571167440452595262550441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (39282841844978547888054851 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (95647920857645119041961 : Int) * (1 : Int) * (39282841844978547888054851 : Int) = (95647920857645119041961 : Int) * 3571167440452595262550441 * 11 := rfl
  have hBridge23 : ((q11EdgeS002G019082E0LogY ^ 2) * q11EdgeS002G019082E0LogH5) = N3.frac (95647920857645119041961) (39282841844978547888054851) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (39282841844978547888054851 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (353545576604806930992493659 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 39282841844978547888054851 + (95647920857645119041961 : Int) * 9) * (353545576604806930992493659 : Int) = (40143673132697353959432500 : Int) * 9 * 39282841844978547888054851 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS002G019082E0LogY ^ 2) * q11EdgeS002G019082E0LogH5)) = N3.frac (40143673132697353959432500) (353545576604806930992493659) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (353545576604806930992493659 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (353545576604806930992493659 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (40143673132697353959432500 : Int) * 353545576604806930992493659 = (40143673132697353959432500 : Int) * 353545576604806930992493659 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS002G019082E0LogY ^ 2) * q11EdgeS002G019082E0LogH5)) = q11EdgeS002G019082E0LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G019082E0LogY ^ 2) 4 1 q11EdgeS002G019082E0LogH5 q11EdgeS002G019082E0LogH4 q11EdgeS002G019082E0LogH5_exact hBridge32
theorem q11EdgeS002G019082E0LogH3_exact : hsum (q11EdgeS002G019082E0LogY ^ 2) 3 3 = q11EdgeS002G019082E0LogH3 := by
  have hBridge1 : q11EdgeS002G019082E0LogY = N3.frac (-309269980531) (1889753275021) := rfl
  have hInt2 : (1889753275021 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1889753275021 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3571167440452595262550441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-309269980531 : Int) * (-309269980531 : Int) * (3571167440452595262550441 : Int) = (95647920857645119041961 : Int) * 1889753275021 * 1889753275021 := rfl
  have hBridge6 : (q11EdgeS002G019082E0LogY * q11EdgeS002G019082E0LogY) = N3.frac (95647920857645119041961) (3571167440452595262550441) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G019082E0LogY ^ 2) = (q11EdgeS002G019082E0LogY * q11EdgeS002G019082E0LogY) := pow_two q11EdgeS002G019082E0LogY
  have hBridge8 : (q11EdgeS002G019082E0LogY ^ 2) = N3.frac (95647920857645119041961) (3571167440452595262550441) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G019082E0LogH3 = N3.frac (1289448063982245191042500819759859128662097590081119) (8837993163209877187596039184858071556716180021075333) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G019082E0LogH4 = N3.frac (40143673132697353959432500) (353545576604806930992493659) := rfl
  have hInt19 : (3571167440452595262550441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (353545576604806930992493659 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1262570451887125312513719883551153079530882860153619 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (95647920857645119041961 : Int) * (40143673132697353959432500 : Int) * (1262570451887125312513719883551153079530882860153619 : Int) = (3839658870731411218397276601243721304459247132500 : Int) * 3571167440452595262550441 * 353545576604806930992493659 := rfl
  have hBridge23 : ((q11EdgeS002G019082E0LogY ^ 2) * q11EdgeS002G019082E0LogH4) = N3.frac (3839658870731411218397276601243721304459247132500) (1262570451887125312513719883551153079530882860153619) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1262570451887125312513719883551153079530882860153619 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (8837993163209877187596039184858071556716180021075333 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1262570451887125312513719883551153079530882860153619 + (3839658870731411218397276601243721304459247132500 : Int) * 7) * (8837993163209877187596039184858071556716180021075333 : Int) = (1289448063982245191042500819759859128662097590081119 : Int) * 7 * 1262570451887125312513719883551153079530882860153619 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS002G019082E0LogY ^ 2) * q11EdgeS002G019082E0LogH4)) = N3.frac (1289448063982245191042500819759859128662097590081119) (8837993163209877187596039184858071556716180021075333) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (8837993163209877187596039184858071556716180021075333 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (8837993163209877187596039184858071556716180021075333 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1289448063982245191042500819759859128662097590081119 : Int) * 8837993163209877187596039184858071556716180021075333 = (1289448063982245191042500819759859128662097590081119 : Int) * 8837993163209877187596039184858071556716180021075333 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS002G019082E0LogY ^ 2) * q11EdgeS002G019082E0LogH4)) = q11EdgeS002G019082E0LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G019082E0LogY ^ 2) 3 2 q11EdgeS002G019082E0LogH4 q11EdgeS002G019082E0LogH3 q11EdgeS002G019082E0LogH4_exact hBridge32
theorem q11EdgeS002G019082E0LogH2_exact : hsum (q11EdgeS002G019082E0LogY ^ 2) 2 4 = q11EdgeS002G019082E0LogH2 := by
  have hBridge1 : q11EdgeS002G019082E0LogY = N3.frac (-309269980531) (1889753275021) := rfl
  have hInt2 : (1889753275021 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1889753275021 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3571167440452595262550441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-309269980531 : Int) * (-309269980531 : Int) * (3571167440452595262550441 : Int) = (95647920857645119041961 : Int) * 1889753275021 * 1889753275021 := rfl
  have hBridge6 : (q11EdgeS002G019082E0LogY * q11EdgeS002G019082E0LogY) = N3.frac (95647920857645119041961) (3571167440452595262550441) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G019082E0LogY ^ 2) = (q11EdgeS002G019082E0LogY * q11EdgeS002G019082E0LogY) := pow_two q11EdgeS002G019082E0LogY
  have hBridge8 : (q11EdgeS002G019082E0LogY ^ 2) = N3.frac (95647920857645119041961) (3571167440452595262550441) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G019082E0LogH2 = N3.frac (32178618555266840673792207211287085504742683786676192673560710714780747543648) (157809767116988765674318619656937733392927960732109560593928433539264866859265) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G019082E0LogH3 = N3.frac (1289448063982245191042500819759859128662097590081119) (8837993163209877187596039184858071556716180021075333) := rfl
  have hInt19 : (3571167440452595262550441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (8837993163209877187596039184858071556716180021075333 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (31561953423397753134863723931387546678585592146421912118785686707852973371853 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (95647920857645119041961 : Int) * (1289448063982245191042500819759859128662097590081119 : Int) * (31561953423397753134863723931387546678585592146421912118785686707852973371853 : Int) = (123333026373817507785696655979907765231418328050856110955004801385554834359 : Int) * 3571167440452595262550441 * 8837993163209877187596039184858071556716180021075333 := rfl
  have hBridge23 : ((q11EdgeS002G019082E0LogY ^ 2) * q11EdgeS002G019082E0LogH3) = N3.frac (123333026373817507785696655979907765231418328050856110955004801385554834359) (31561953423397753134863723931387546678585592146421912118785686707852973371853) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (31561953423397753134863723931387546678585592146421912118785686707852973371853 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (157809767116988765674318619656937733392927960732109560593928433539264866859265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 31561953423397753134863723931387546678585592146421912118785686707852973371853 + (123333026373817507785696655979907765231418328050856110955004801385554834359 : Int) * 5) * (157809767116988765674318619656937733392927960732109560593928433539264866859265 : Int) = (32178618555266840673792207211287085504742683786676192673560710714780747543648 : Int) * 5 * 31561953423397753134863723931387546678585592146421912118785686707852973371853 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS002G019082E0LogY ^ 2) * q11EdgeS002G019082E0LogH3)) = N3.frac (32178618555266840673792207211287085504742683786676192673560710714780747543648) (157809767116988765674318619656937733392927960732109560593928433539264866859265) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (157809767116988765674318619656937733392927960732109560593928433539264866859265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (157809767116988765674318619656937733392927960732109560593928433539264866859265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (32178618555266840673792207211287085504742683786676192673560710714780747543648 : Int) * 157809767116988765674318619656937733392927960732109560593928433539264866859265 = (32178618555266840673792207211287085504742683786676192673560710714780747543648 : Int) * 157809767116988765674318619656937733392927960732109560593928433539264866859265 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS002G019082E0LogY ^ 2) * q11EdgeS002G019082E0LogH3)) = q11EdgeS002G019082E0LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G019082E0LogY ^ 2) 2 3 q11EdgeS002G019082E0LogH3 q11EdgeS002G019082E0LogH2 q11EdgeS002G019082E0LogH3_exact hBridge32
theorem q11EdgeS002G019082E0LogH1_exact : hsum (q11EdgeS002G019082E0LogY ^ 2) 1 5 = q11EdgeS002G019082E0LogH1 := by
  have hBridge1 : q11EdgeS002G019082E0LogY = N3.frac (-309269980531) (1889753275021) := rfl
  have hInt2 : (1889753275021 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1889753275021 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3571167440452595262550441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-309269980531 : Int) * (-309269980531 : Int) * (3571167440452595262550441 : Int) = (95647920857645119041961 : Int) * 1889753275021 * 1889753275021 := rfl
  have hBridge6 : (q11EdgeS002G019082E0LogY * q11EdgeS002G019082E0LogY) = N3.frac (95647920857645119041961) (3571167440452595262550441) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G019082E0LogY ^ 2) = (q11EdgeS002G019082E0LogY * q11EdgeS002G019082E0LogY) := pow_two q11EdgeS002G019082E0LogY
  have hBridge8 : (q11EdgeS002G019082E0LogY ^ 2) = N3.frac (95647920857645119041961) (3571167440452595262550441) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G019082E0LogH1 = N3.frac (190932851998748148097941901050817139588525006076201355553865029797507344605265684320760745728894575683) (563565102113596903803253779777667259101872758517351067546955781568683687693577960920950652381310685865) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G019082E0LogH2 = N3.frac (32178618555266840673792207211287085504742683786676192673560710714780747543648) (157809767116988765674318619656937733392927960732109560593928433539264866859265) := rfl
  have hInt19 : (3571167440452595262550441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (157809767116988765674318619656937733392927960732109560593928433539264866859265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (563565102113596903803253779777667259101872758517351067546955781568683687693577960920950652381310685865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (95647920857645119041961 : Int) * (32178618555266840673792207211287085504742683786676192673560710714780747543648 : Int) * (563565102113596903803253779777667259101872758517351067546955781568683687693577960920950652381310685865 : Int) = (3077817960882513496857307791594719887900753237084333038213102607946115374073030680443861601791013728 : Int) * 3571167440452595262550441 * 157809767116988765674318619656937733392927960732109560593928433539264866859265 := rfl
  have hBridge23 : ((q11EdgeS002G019082E0LogY ^ 2) * q11EdgeS002G019082E0LogH2) = N3.frac (3077817960882513496857307791594719887900753237084333038213102607946115374073030680443861601791013728) (563565102113596903803253779777667259101872758517351067546955781568683687693577960920950652381310685865) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (563565102113596903803253779777667259101872758517351067546955781568683687693577960920950652381310685865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (563565102113596903803253779777667259101872758517351067546955781568683687693577960920950652381310685865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 563565102113596903803253779777667259101872758517351067546955781568683687693577960920950652381310685865 + (3077817960882513496857307791594719887900753237084333038213102607946115374073030680443861601791013728 : Int) * 3) * (563565102113596903803253779777667259101872758517351067546955781568683687693577960920950652381310685865 : Int) = (190932851998748148097941901050817139588525006076201355553865029797507344605265684320760745728894575683 : Int) * 3 * 563565102113596903803253779777667259101872758517351067546955781568683687693577960920950652381310685865 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS002G019082E0LogY ^ 2) * q11EdgeS002G019082E0LogH2)) = N3.frac (190932851998748148097941901050817139588525006076201355553865029797507344605265684320760745728894575683) (563565102113596903803253779777667259101872758517351067546955781568683687693577960920950652381310685865) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (563565102113596903803253779777667259101872758517351067546955781568683687693577960920950652381310685865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (563565102113596903803253779777667259101872758517351067546955781568683687693577960920950652381310685865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (190932851998748148097941901050817139588525006076201355553865029797507344605265684320760745728894575683 : Int) * 563565102113596903803253779777667259101872758517351067546955781568683687693577960920950652381310685865 = (190932851998748148097941901050817139588525006076201355553865029797507344605265684320760745728894575683 : Int) * 563565102113596903803253779777667259101872758517351067546955781568683687693577960920950652381310685865 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS002G019082E0LogY ^ 2) * q11EdgeS002G019082E0LogH2)) = q11EdgeS002G019082E0LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G019082E0LogY ^ 2) 1 4 q11EdgeS002G019082E0LogH2 q11EdgeS002G019082E0LogH1 q11EdgeS002G019082E0LogH2_exact hBridge32
theorem q11EdgeS002G019082E0LogH0_exact : hsum (q11EdgeS002G019082E0LogY ^ 2) 0 6 = q11EdgeS002G019082E0LogH0 := by
  have hBridge1 : q11EdgeS002G019082E0LogY = N3.frac (-309269980531) (1889753275021) := rfl
  have hInt2 : (1889753275021 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1889753275021 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3571167440452595262550441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-309269980531 : Int) * (-309269980531 : Int) * (3571167440452595262550441 : Int) = (95647920857645119041961 : Int) * 1889753275021 * 1889753275021 := rfl
  have hBridge6 : (q11EdgeS002G019082E0LogY * q11EdgeS002G019082E0LogY) = N3.frac (95647920857645119041961) (3571167440452595262550441) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G019082E0LogY ^ 2) = (q11EdgeS002G019082E0LogY * q11EdgeS002G019082E0LogY) := pow_two q11EdgeS002G019082E0LogY
  have hBridge8 : (q11EdgeS002G019082E0LogY ^ 2) = N3.frac (95647920857645119041961) (3571167440452595262550441) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G019082E0LogH0 = N3.frac (2030847673560520071053269123056233539222126170455589236096927509784067665550775709867087973998573841460366968531521593435450828) (2012585343243419339502361547210668589095982066916779737072046339291278697383541363131740294309079354076035467419890406868216465) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G019082E0LogH1 = N3.frac (190932851998748148097941901050817139588525006076201355553865029797507344605265684320760745728894575683) (563565102113596903803253779777667259101872758517351067546955781568683687693577960920950652381310685865) := rfl
  have hInt19 : (3571167440452595262550441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (563565102113596903803253779777667259101872758517351067546955781568683687693577960920950652381310685865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (2012585343243419339502361547210668589095982066916779737072046339291278697383541363131740294309079354076035467419890406868216465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (95647920857645119041961 : Int) * (190932851998748148097941901050817139588525006076201355553865029797507344605265684320760745728894575683 : Int) * (2012585343243419339502361547210668589095982066916779737072046339291278697383541363131740294309079354076035467419890406868216465 : Int) = (18262330317100731550907575845564950126144103538809499024881170492788968167234346735347679689494487384331501111631186567234363 : Int) * 3571167440452595262550441 * 563565102113596903803253779777667259101872758517351067546955781568683687693577960920950652381310685865 := rfl
  have hBridge23 : ((q11EdgeS002G019082E0LogY ^ 2) * q11EdgeS002G019082E0LogH1) = N3.frac (18262330317100731550907575845564950126144103538809499024881170492788968167234346735347679689494487384331501111631186567234363) (2012585343243419339502361547210668589095982066916779737072046339291278697383541363131740294309079354076035467419890406868216465) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2012585343243419339502361547210668589095982066916779737072046339291278697383541363131740294309079354076035467419890406868216465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2012585343243419339502361547210668589095982066916779737072046339291278697383541363131740294309079354076035467419890406868216465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 2012585343243419339502361547210668589095982066916779737072046339291278697383541363131740294309079354076035467419890406868216465 + (18262330317100731550907575845564950126144103538809499024881170492788968167234346735347679689494487384331501111631186567234363 : Int) * 1) * (2012585343243419339502361547210668589095982066916779737072046339291278697383541363131740294309079354076035467419890406868216465 : Int) = (2030847673560520071053269123056233539222126170455589236096927509784067665550775709867087973998573841460366968531521593435450828 : Int) * 1 * 2012585343243419339502361547210668589095982066916779737072046339291278697383541363131740294309079354076035467419890406868216465 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS002G019082E0LogY ^ 2) * q11EdgeS002G019082E0LogH1)) = N3.frac (2030847673560520071053269123056233539222126170455589236096927509784067665550775709867087973998573841460366968531521593435450828) (2012585343243419339502361547210668589095982066916779737072046339291278697383541363131740294309079354076035467419890406868216465) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (2012585343243419339502361547210668589095982066916779737072046339291278697383541363131740294309079354076035467419890406868216465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (2012585343243419339502361547210668589095982066916779737072046339291278697383541363131740294309079354076035467419890406868216465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (2030847673560520071053269123056233539222126170455589236096927509784067665550775709867087973998573841460366968531521593435450828 : Int) * 2012585343243419339502361547210668589095982066916779737072046339291278697383541363131740294309079354076035467419890406868216465 = (2030847673560520071053269123056233539222126170455589236096927509784067665550775709867087973998573841460366968531521593435450828 : Int) * 2012585343243419339502361547210668589095982066916779737072046339291278697383541363131740294309079354076035467419890406868216465 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS002G019082E0LogY ^ 2) * q11EdgeS002G019082E0LogH1)) = q11EdgeS002G019082E0LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G019082E0LogY ^ 2) 0 5 q11EdgeS002G019082E0LogH1 q11EdgeS002G019082E0LogH0 q11EdgeS002G019082E0LogH1_exact hBridge32
theorem q11EdgeS002G019082E0LogP0_exact : (q11EdgeS002G019082E0LogY ^ 2) ^ (0 : Nat) = q11EdgeS002G019082E0LogP0 := by
  have hBridge1 : q11EdgeS002G019082E0LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS002G019082E0LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS002G019082E0LogP1_exact : (q11EdgeS002G019082E0LogY ^ 2) ^ (1 : Nat) = q11EdgeS002G019082E0LogP1 := by
  have hBridge1 : q11EdgeS002G019082E0LogP1 = N3.frac (95647920857645119041961) (3571167440452595262550441) := rfl
  have hBridge2 : q11EdgeS002G019082E0LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS002G019082E0LogY = N3.frac (-309269980531) (1889753275021) := rfl
  have hInt4 : (1889753275021 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1889753275021 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3571167440452595262550441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-309269980531 : Int) * (-309269980531 : Int) * (3571167440452595262550441 : Int) = (95647920857645119041961 : Int) * 1889753275021 * 1889753275021 := rfl
  have hBridge8 : (q11EdgeS002G019082E0LogY * q11EdgeS002G019082E0LogY) = N3.frac (95647920857645119041961) (3571167440452595262550441) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G019082E0LogY ^ 2) = (q11EdgeS002G019082E0LogY * q11EdgeS002G019082E0LogY) := pow_two q11EdgeS002G019082E0LogY
  have hBridge10 : (q11EdgeS002G019082E0LogY ^ 2) = N3.frac (95647920857645119041961) (3571167440452595262550441) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3571167440452595262550441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (3571167440452595262550441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (95647920857645119041961 : Int) * (3571167440452595262550441 : Int) = (95647920857645119041961 : Int) * 1 * 3571167440452595262550441 := rfl
  have hBridge15 : (q11EdgeS002G019082E0LogP0 * (q11EdgeS002G019082E0LogY ^ 2)) = N3.frac (95647920857645119041961) (3571167440452595262550441) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (3571167440452595262550441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (3571167440452595262550441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (95647920857645119041961 : Int) * 3571167440452595262550441 = (95647920857645119041961 : Int) * 3571167440452595262550441 := rfl
  have hBridge19 : (q11EdgeS002G019082E0LogP0 * (q11EdgeS002G019082E0LogY ^ 2)) = q11EdgeS002G019082E0LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G019082E0LogY ^ 2) 0 q11EdgeS002G019082E0LogP0 q11EdgeS002G019082E0LogP1 q11EdgeS002G019082E0LogP0_exact hBridge19
theorem q11EdgeS002G019082E0LogP2_exact : (q11EdgeS002G019082E0LogY ^ 2) ^ (2 : Nat) = q11EdgeS002G019082E0LogP2 := by
  have hBridge1 : q11EdgeS002G019082E0LogP2 = N3.frac (9148524764390344204587074958739454678478725521) (12753236887748740530441614985365182621524069294481) := rfl
  have hBridge2 : q11EdgeS002G019082E0LogP1 = N3.frac (95647920857645119041961) (3571167440452595262550441) := rfl
  have hBridge3 : q11EdgeS002G019082E0LogY = N3.frac (-309269980531) (1889753275021) := rfl
  have hInt4 : (1889753275021 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1889753275021 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3571167440452595262550441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-309269980531 : Int) * (-309269980531 : Int) * (3571167440452595262550441 : Int) = (95647920857645119041961 : Int) * 1889753275021 * 1889753275021 := rfl
  have hBridge8 : (q11EdgeS002G019082E0LogY * q11EdgeS002G019082E0LogY) = N3.frac (95647920857645119041961) (3571167440452595262550441) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G019082E0LogY ^ 2) = (q11EdgeS002G019082E0LogY * q11EdgeS002G019082E0LogY) := pow_two q11EdgeS002G019082E0LogY
  have hBridge10 : (q11EdgeS002G019082E0LogY ^ 2) = N3.frac (95647920857645119041961) (3571167440452595262550441) := hBridge9.trans hBridge8
  have hInt11 : (3571167440452595262550441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3571167440452595262550441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (12753236887748740530441614985365182621524069294481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (95647920857645119041961 : Int) * (95647920857645119041961 : Int) * (12753236887748740530441614985365182621524069294481 : Int) = (9148524764390344204587074958739454678478725521 : Int) * 3571167440452595262550441 * 3571167440452595262550441 := rfl
  have hBridge15 : (q11EdgeS002G019082E0LogP1 * (q11EdgeS002G019082E0LogY ^ 2)) = N3.frac (9148524764390344204587074958739454678478725521) (12753236887748740530441614985365182621524069294481) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (12753236887748740530441614985365182621524069294481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (12753236887748740530441614985365182621524069294481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (9148524764390344204587074958739454678478725521 : Int) * 12753236887748740530441614985365182621524069294481 = (9148524764390344204587074958739454678478725521 : Int) * 12753236887748740530441614985365182621524069294481 := rfl
  have hBridge19 : (q11EdgeS002G019082E0LogP1 * (q11EdgeS002G019082E0LogY ^ 2)) = q11EdgeS002G019082E0LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G019082E0LogY ^ 2) 1 q11EdgeS002G019082E0LogP1 q11EdgeS002G019082E0LogP2 q11EdgeS002G019082E0LogP1_exact hBridge19
theorem q11EdgeS002G019082E0LogP3_exact : (q11EdgeS002G019082E0LogY ^ 2) ^ (3 : Nat) = q11EdgeS002G019082E0LogP3 := by
  have hBridge1 : q11EdgeS002G019082E0LogP3 = N3.frac (875037372628614101866693144120140143949456810397225866190027800586681) (45543944333907291680900034533026762883961893429180248367656113575545416121) := rfl
  have hBridge2 : q11EdgeS002G019082E0LogP2 = N3.frac (9148524764390344204587074958739454678478725521) (12753236887748740530441614985365182621524069294481) := rfl
  have hBridge3 : q11EdgeS002G019082E0LogY = N3.frac (-309269980531) (1889753275021) := rfl
  have hInt4 : (1889753275021 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1889753275021 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3571167440452595262550441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-309269980531 : Int) * (-309269980531 : Int) * (3571167440452595262550441 : Int) = (95647920857645119041961 : Int) * 1889753275021 * 1889753275021 := rfl
  have hBridge8 : (q11EdgeS002G019082E0LogY * q11EdgeS002G019082E0LogY) = N3.frac (95647920857645119041961) (3571167440452595262550441) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G019082E0LogY ^ 2) = (q11EdgeS002G019082E0LogY * q11EdgeS002G019082E0LogY) := pow_two q11EdgeS002G019082E0LogY
  have hBridge10 : (q11EdgeS002G019082E0LogY ^ 2) = N3.frac (95647920857645119041961) (3571167440452595262550441) := hBridge9.trans hBridge8
  have hInt11 : (12753236887748740530441614985365182621524069294481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3571167440452595262550441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (45543944333907291680900034533026762883961893429180248367656113575545416121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9148524764390344204587074958739454678478725521 : Int) * (95647920857645119041961 : Int) * (45543944333907291680900034533026762883961893429180248367656113575545416121 : Int) = (875037372628614101866693144120140143949456810397225866190027800586681 : Int) * 12753236887748740530441614985365182621524069294481 * 3571167440452595262550441 := rfl
  have hBridge15 : (q11EdgeS002G019082E0LogP2 * (q11EdgeS002G019082E0LogY ^ 2)) = N3.frac (875037372628614101866693144120140143949456810397225866190027800586681) (45543944333907291680900034533026762883961893429180248367656113575545416121) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (45543944333907291680900034533026762883961893429180248367656113575545416121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (45543944333907291680900034533026762883961893429180248367656113575545416121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (875037372628614101866693144120140143949456810397225866190027800586681 : Int) * 45543944333907291680900034533026762883961893429180248367656113575545416121 = (875037372628614101866693144120140143949456810397225866190027800586681 : Int) * 45543944333907291680900034533026762883961893429180248367656113575545416121 := rfl
  have hBridge19 : (q11EdgeS002G019082E0LogP2 * (q11EdgeS002G019082E0LogY ^ 2)) = q11EdgeS002G019082E0LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G019082E0LogY ^ 2) 2 q11EdgeS002G019082E0LogP2 q11EdgeS002G019082E0LogP3 q11EdgeS002G019082E0LogP2_exact hBridge19
theorem q11EdgeS002G019082E0LogP4_exact : (q11EdgeS002G019082E0LogY ^ 2) ^ (4 : Nat) = q11EdgeS002G019082E0LogP4 := by
  have hBridge1 : q11EdgeS002G019082E0LogP4 = N3.frac (83695505364663402940449843906759074931096184118963244590026856367793281572192052600456721441) (162645051115035181472800513644348415325215803323910842004893443454165566433933033454819813097059361) := rfl
  have hBridge2 : q11EdgeS002G019082E0LogP3 = N3.frac (875037372628614101866693144120140143949456810397225866190027800586681) (45543944333907291680900034533026762883961893429180248367656113575545416121) := rfl
  have hBridge3 : q11EdgeS002G019082E0LogY = N3.frac (-309269980531) (1889753275021) := rfl
  have hInt4 : (1889753275021 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1889753275021 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3571167440452595262550441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-309269980531 : Int) * (-309269980531 : Int) * (3571167440452595262550441 : Int) = (95647920857645119041961 : Int) * 1889753275021 * 1889753275021 := rfl
  have hBridge8 : (q11EdgeS002G019082E0LogY * q11EdgeS002G019082E0LogY) = N3.frac (95647920857645119041961) (3571167440452595262550441) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G019082E0LogY ^ 2) = (q11EdgeS002G019082E0LogY * q11EdgeS002G019082E0LogY) := pow_two q11EdgeS002G019082E0LogY
  have hBridge10 : (q11EdgeS002G019082E0LogY ^ 2) = N3.frac (95647920857645119041961) (3571167440452595262550441) := hBridge9.trans hBridge8
  have hInt11 : (45543944333907291680900034533026762883961893429180248367656113575545416121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3571167440452595262550441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (162645051115035181472800513644348415325215803323910842004893443454165566433933033454819813097059361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (875037372628614101866693144120140143949456810397225866190027800586681 : Int) * (95647920857645119041961 : Int) * (162645051115035181472800513644348415325215803323910842004893443454165566433933033454819813097059361 : Int) = (83695505364663402940449843906759074931096184118963244590026856367793281572192052600456721441 : Int) * 45543944333907291680900034533026762883961893429180248367656113575545416121 * 3571167440452595262550441 := rfl
  have hBridge15 : (q11EdgeS002G019082E0LogP3 * (q11EdgeS002G019082E0LogY ^ 2)) = N3.frac (83695505364663402940449843906759074931096184118963244590026856367793281572192052600456721441) (162645051115035181472800513644348415325215803323910842004893443454165566433933033454819813097059361) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (162645051115035181472800513644348415325215803323910842004893443454165566433933033454819813097059361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (162645051115035181472800513644348415325215803323910842004893443454165566433933033454819813097059361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (83695505364663402940449843906759074931096184118963244590026856367793281572192052600456721441 : Int) * 162645051115035181472800513644348415325215803323910842004893443454165566433933033454819813097059361 = (83695505364663402940449843906759074931096184118963244590026856367793281572192052600456721441 : Int) * 162645051115035181472800513644348415325215803323910842004893443454165566433933033454819813097059361 := rfl
  have hBridge19 : (q11EdgeS002G019082E0LogP3 * (q11EdgeS002G019082E0LogY ^ 2)) = q11EdgeS002G019082E0LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G019082E0LogY ^ 2) 3 q11EdgeS002G019082E0LogP3 q11EdgeS002G019082E0LogP4 q11EdgeS002G019082E0LogP3_exact hBridge19
theorem q11EdgeS002G019082E0LogP5_exact : (q11EdgeS002G019082E0LogY ^ 2) ^ (5 : Nat) = q11EdgeS002G019082E0LogP5 := by
  have hBridge1 : q11EdgeS002G019082E0LogP5 = N3.frac (8005301073259937653129741144419876800011520954697288073825190600573688521348593333196410387274767753784060967385801) (580832710892761714142095684620683575496675921188103820222812796332259364324254361654181903119503421089764925662306033728201) := rfl
  have hBridge2 : q11EdgeS002G019082E0LogP4 = N3.frac (83695505364663402940449843906759074931096184118963244590026856367793281572192052600456721441) (162645051115035181472800513644348415325215803323910842004893443454165566433933033454819813097059361) := rfl
  have hBridge3 : q11EdgeS002G019082E0LogY = N3.frac (-309269980531) (1889753275021) := rfl
  have hInt4 : (1889753275021 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1889753275021 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3571167440452595262550441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-309269980531 : Int) * (-309269980531 : Int) * (3571167440452595262550441 : Int) = (95647920857645119041961 : Int) * 1889753275021 * 1889753275021 := rfl
  have hBridge8 : (q11EdgeS002G019082E0LogY * q11EdgeS002G019082E0LogY) = N3.frac (95647920857645119041961) (3571167440452595262550441) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G019082E0LogY ^ 2) = (q11EdgeS002G019082E0LogY * q11EdgeS002G019082E0LogY) := pow_two q11EdgeS002G019082E0LogY
  have hBridge10 : (q11EdgeS002G019082E0LogY ^ 2) = N3.frac (95647920857645119041961) (3571167440452595262550441) := hBridge9.trans hBridge8
  have hInt11 : (162645051115035181472800513644348415325215803323910842004893443454165566433933033454819813097059361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3571167440452595262550441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (580832710892761714142095684620683575496675921188103820222812796332259364324254361654181903119503421089764925662306033728201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (83695505364663402940449843906759074931096184118963244590026856367793281572192052600456721441 : Int) * (95647920857645119041961 : Int) * (580832710892761714142095684620683575496675921188103820222812796332259364324254361654181903119503421089764925662306033728201 : Int) = (8005301073259937653129741144419876800011520954697288073825190600573688521348593333196410387274767753784060967385801 : Int) * 162645051115035181472800513644348415325215803323910842004893443454165566433933033454819813097059361 * 3571167440452595262550441 := rfl
  have hBridge15 : (q11EdgeS002G019082E0LogP4 * (q11EdgeS002G019082E0LogY ^ 2)) = N3.frac (8005301073259937653129741144419876800011520954697288073825190600573688521348593333196410387274767753784060967385801) (580832710892761714142095684620683575496675921188103820222812796332259364324254361654181903119503421089764925662306033728201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (580832710892761714142095684620683575496675921188103820222812796332259364324254361654181903119503421089764925662306033728201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (580832710892761714142095684620683575496675921188103820222812796332259364324254361654181903119503421089764925662306033728201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (8005301073259937653129741144419876800011520954697288073825190600573688521348593333196410387274767753784060967385801 : Int) * 580832710892761714142095684620683575496675921188103820222812796332259364324254361654181903119503421089764925662306033728201 = (8005301073259937653129741144419876800011520954697288073825190600573688521348593333196410387274767753784060967385801 : Int) * 580832710892761714142095684620683575496675921188103820222812796332259364324254361654181903119503421089764925662306033728201 := rfl
  have hBridge19 : (q11EdgeS002G019082E0LogP4 * (q11EdgeS002G019082E0LogY ^ 2)) = q11EdgeS002G019082E0LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G019082E0LogY ^ 2) 4 q11EdgeS002G019082E0LogP4 q11EdgeS002G019082E0LogP5 q11EdgeS002G019082E0LogP4_exact hBridge19
theorem q11EdgeS002G019082E0LogP6_exact : (q11EdgeS002G019082E0LogY ^ 2) ^ (6 : Nat) = q11EdgeS002G019082E0LogP6 := by
  have hBridge1 : q11EdgeS002G019082E0LogP6 = N3.frac (765690403496788047794298615388278632685516447625432374869818594381563396487349930197724518785376365953876412835569901577303399807794595761) (2074250865490046098507233522414127487660567822188270984778509594008761974350091643091613484783129153285697628892268807622306439281321363895046686641) := rfl
  have hBridge2 : q11EdgeS002G019082E0LogP5 = N3.frac (8005301073259937653129741144419876800011520954697288073825190600573688521348593333196410387274767753784060967385801) (580832710892761714142095684620683575496675921188103820222812796332259364324254361654181903119503421089764925662306033728201) := rfl
  have hBridge3 : q11EdgeS002G019082E0LogY = N3.frac (-309269980531) (1889753275021) := rfl
  have hInt4 : (1889753275021 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1889753275021 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3571167440452595262550441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-309269980531 : Int) * (-309269980531 : Int) * (3571167440452595262550441 : Int) = (95647920857645119041961 : Int) * 1889753275021 * 1889753275021 := rfl
  have hBridge8 : (q11EdgeS002G019082E0LogY * q11EdgeS002G019082E0LogY) = N3.frac (95647920857645119041961) (3571167440452595262550441) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G019082E0LogY ^ 2) = (q11EdgeS002G019082E0LogY * q11EdgeS002G019082E0LogY) := pow_two q11EdgeS002G019082E0LogY
  have hBridge10 : (q11EdgeS002G019082E0LogY ^ 2) = N3.frac (95647920857645119041961) (3571167440452595262550441) := hBridge9.trans hBridge8
  have hInt11 : (580832710892761714142095684620683575496675921188103820222812796332259364324254361654181903119503421089764925662306033728201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3571167440452595262550441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2074250865490046098507233522414127487660567822188270984778509594008761974350091643091613484783129153285697628892268807622306439281321363895046686641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (8005301073259937653129741144419876800011520954697288073825190600573688521348593333196410387274767753784060967385801 : Int) * (95647920857645119041961 : Int) * (2074250865490046098507233522414127487660567822188270984778509594008761974350091643091613484783129153285697628892268807622306439281321363895046686641 : Int) = (765690403496788047794298615388278632685516447625432374869818594381563396487349930197724518785376365953876412835569901577303399807794595761 : Int) * 580832710892761714142095684620683575496675921188103820222812796332259364324254361654181903119503421089764925662306033728201 * 3571167440452595262550441 := rfl
  have hBridge15 : (q11EdgeS002G019082E0LogP5 * (q11EdgeS002G019082E0LogY ^ 2)) = N3.frac (765690403496788047794298615388278632685516447625432374869818594381563396487349930197724518785376365953876412835569901577303399807794595761) (2074250865490046098507233522414127487660567822188270984778509594008761974350091643091613484783129153285697628892268807622306439281321363895046686641) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (2074250865490046098507233522414127487660567822188270984778509594008761974350091643091613484783129153285697628892268807622306439281321363895046686641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2074250865490046098507233522414127487660567822188270984778509594008761974350091643091613484783129153285697628892268807622306439281321363895046686641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (765690403496788047794298615388278632685516447625432374869818594381563396487349930197724518785376365953876412835569901577303399807794595761 : Int) * 2074250865490046098507233522414127487660567822188270984778509594008761974350091643091613484783129153285697628892268807622306439281321363895046686641 = (765690403496788047794298615388278632685516447625432374869818594381563396487349930197724518785376365953876412835569901577303399807794595761 : Int) * 2074250865490046098507233522414127487660567822188270984778509594008761974350091643091613484783129153285697628892268807622306439281321363895046686641 := rfl
  have hBridge19 : (q11EdgeS002G019082E0LogP5 * (q11EdgeS002G019082E0LogY ^ 2)) = q11EdgeS002G019082E0LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G019082E0LogY ^ 2) 5 q11EdgeS002G019082E0LogP5 q11EdgeS002G019082E0LogP6 q11EdgeS002G019082E0LogP5_exact hBridge19
def q11EdgeS002G019082E0LogPositive : QI := ⟨((1923220590489 : Rat) / 1099511627776), ((1923220590765 : Rat) / 1099511627776)⟩
theorem q11EdgeS002G019082E0LogPositive_exact : logPos q11EdgeS002G019082E0LogArgument q11EdgeS002G019082E0LogK = q11EdgeS002G019082E0LogPositive := by
  refine q11LogPos082_exact q11EdgeS002G019082E0LogArgument q11EdgeS002G019082E0LogK q11EdgeS002G019082E0LogDown q11EdgeS002G019082E0LogUp q11EdgeS002G019082E0LogY q11EdgeS002G019082E0LogH0 q11EdgeS002G019082E0LogP6 q11EdgeS002G019082E0LogPositive
    q11EdgeS002G019082E0LogDown_exact q11EdgeS002G019082E0LogUp_exact q11EdgeS002G019082E0LogY_exact q11EdgeS002G019082E0LogH0_exact q11EdgeS002G019082E0LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G019082E0LogDown = N3.frac (790241647245) (1099511627776) := rfl
  have hBridge5 : q11EdgeS002G019082E0LogUp = N3.frac (395120823623) (549755813888) := rfl
  have hBridge6 : q11EdgeS002G019082E0LogY = N3.frac (-309269980531) (1889753275021) := rfl
  have hBridge7 : q11EdgeS002G019082E0LogH0 = N3.frac (2030847673560520071053269123056233539222126170455589236096927509784067665550775709867087973998573841460366968531521593435450828) (2012585343243419339502361547210668589095982066916779737072046339291278697383541363131740294309079354076035467419890406868216465) := rfl
  have hBridge8 : q11EdgeS002G019082E0LogP6 = N3.frac (765690403496788047794298615388278632685516447625432374869818594381563396487349930197724518785376365953876412835569901577303399807794595761) (2074250865490046098507233522414127487660567822188270984778509594008761974350091643091613484783129153285697628892268807622306439281321363895046686641) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt11 : (0 : Int) * 1099511627776 < (790241647245 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 790241647244 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS002G019082E0LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1889753275021 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1889753275020 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-309269980531 : Int) * 1 < (0 : Int) * 1889753275021 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 309269980530 rfl
  have hBridge16 : q11EdgeS002G019082E0LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS002G019082E0LogY) = N3.frac (309269980531) (1889753275021) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-309269980531) (1889753275021))
  have hInt18 : (1889753275021 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (2012585343243419339502361547210668589095982066916779737072046339291278697383541363131740294309079354076035467419890406868216465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3803289743653515111231036410204977673675185440668269283990790855105968070443398074721224846245813117780563290008490441336112256686905420765 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-309269980531 : Int) * (2030847673560520071053269123056233539222126170455589236096927509784067665550775709867087973998573841460366968531521593435450828 : Int) * (3803289743653515111231036410204977673675185440668269283990790855105968070443398074721224846245813117780563290008490441336112256686905420765 : Int) = (-628080220463488685824879278351504789893416185621225670447829933379836918938875023182542002316203166170213572965859172861587974980767829668 : Int) * 1889753275021 * 2012585343243419339502361547210668589095982066916779737072046339291278697383541363131740294309079354076035467419890406868216465 := rfl
  have hBridge22 : (q11EdgeS002G019082E0LogY * q11EdgeS002G019082E0LogH0) = N3.frac (-628080220463488685824879278351504789893416185621225670447829933379836918938875023182542002316203166170213572965859172861587974980767829668) (3803289743653515111231036410204977673675185440668269283990790855105968070443398074721224846245813117780563290008490441336112256686905420765) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (3803289743653515111231036410204977673675185440668269283990790855105968070443398074721224846245813117780563290008490441336112256686905420765 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (3803289743653515111231036410204977673675185440668269283990790855105968070443398074721224846245813117780563290008490441336112256686905420765 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-628080220463488685824879278351504789893416185621225670447829933379836918938875023182542002316203166170213572965859172861587974980767829668 : Int) * (3803289743653515111231036410204977673675185440668269283990790855105968070443398074721224846245813117780563290008490441336112256686905420765 : Int) = (-1256160440926977371649758556703009579786832371242451340895659866759673837877750046365084004632406332340427145931718345723175949961535659336 : Int) * 1 * 3803289743653515111231036410204977673675185440668269283990790855105968070443398074721224846245813117780563290008490441336112256686905420765 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS002G019082E0LogY * q11EdgeS002G019082E0LogH0)) = N3.frac (-1256160440926977371649758556703009579786832371242451340895659866759673837877750046365084004632406332340427145931718345723175949961535659336) (3803289743653515111231036410204977673675185440668269283990790855105968070443398074721224846245813117780563290008490441336112256686905420765) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (1889753275021 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (2074250865490046098507233522414127487660567822188270984778509594008761974350091643091613484783129153285697628892268807622306439281321363895046686641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (3919822366274958362730308128240535230044776807580774684338617345577327021197735680543859632408004865350069817077899251591336201645534128973038980999524479694461 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (309269980531 : Int) * (765690403496788047794298615388278632685516447625432374869818594381563396487349930197724518785376365953876412835569901577303399807794595761 : Int) * (3919822366274958362730308128240535230044776807580774684338617345577327021197735680543859632408004865350069817077899251591336201645534128973038980999524479694461 : Int) = (236805056182225173862376230273933189736252972002797751756445890343887897616984946700034470905254692466062889441636821965102208650036743773051485129091 : Int) * 1889753275021 * 2074250865490046098507233522414127487660567822188270984778509594008761974350091643091613484783129153285697628892268807622306439281321363895046686641 := rfl
  have hBridge32 : ((-q11EdgeS002G019082E0LogY) * q11EdgeS002G019082E0LogP6) = N3.frac (236805056182225173862376230273933189736252972002797751756445890343887897616984946700034470905254692466062889441636821965102208650036743773051485129091) (3919822366274958362730308128240535230044776807580774684338617345577327021197735680543859632408004865350069817077899251591336201645534128973038980999524479694461) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (1889753275021 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1889753275021 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (3571167440452595262550441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-309269980531 : Int) * (-309269980531 : Int) * (3571167440452595262550441 : Int) = (95647920857645119041961 : Int) * 1889753275021 * 1889753275021 := rfl
  have hBridge37 : (q11EdgeS002G019082E0LogY * q11EdgeS002G019082E0LogY) = N3.frac (95647920857645119041961) (3571167440452595262550441) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS002G019082E0LogY ^ 2) = (q11EdgeS002G019082E0LogY * q11EdgeS002G019082E0LogY) := pow_two q11EdgeS002G019082E0LogY
  have hBridge39 : (q11EdgeS002G019082E0LogY ^ 2) = N3.frac (95647920857645119041961) (3571167440452595262550441) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (3571167440452595262550441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (3571167440452595262550441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 3571167440452595262550441 - (95647920857645119041961 : Int) * 1) * (3571167440452595262550441 : Int) = (3475519519594950143508480 : Int) * 1 * 3571167440452595262550441 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS002G019082E0LogY ^ 2)) = N3.frac (3475519519594950143508480) (3571167440452595262550441) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (3919822366274958362730308128240535230044776807580774684338617345577327021197735680543859632408004865350069817077899251591336201645534128973038980999524479694461 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (3571167440452595262550441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (3814836289391938216691460920346203774275825392529025183678386999166326994998217117185758683733181478590459339288097902086217970759321321606400825000510703534080 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (3475519519594950143508480 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (236805056182225173862376230273933189736252972002797751756445890343887897616984946700034470905254692466062889441636821965102208650036743773051485129091 : Int) * 3571167440452595262550441 * (3814836289391938216691460920346203774275825392529025183678386999166326994998217117185758683733181478590459339288097902086217970759321321606400825000510703534080 : Int) = (236805056182225173862376230273933189736252972002797751756445890343887897616984946700034470905254692466062889441636821965102208650036743773051485129091 : Int) * 3919822366274958362730308128240535230044776807580774684338617345577327021197735680543859632408004865350069817077899251591336201645534128973038980999524479694461 * (3475519519594950143508480 : Int) := rfl
  have hBridge50 : (((-q11EdgeS002G019082E0LogY) * q11EdgeS002G019082E0LogP6) / ((1 : Rat) - (q11EdgeS002G019082E0LogY ^ 2))) = N3.frac (236805056182225173862376230273933189736252972002797751756445890343887897616984946700034470905254692466062889441636821965102208650036743773051485129091) (3814836289391938216691460920346203774275825392529025183678386999166326994998217117185758683733181478590459339288097902086217970759321321606400825000510703534080) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (3814836289391938216691460920346203774275825392529025183678386999166326994998217117185758683733181478590459339288097902086217970759321321606400825000510703534080 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (1907418144695969108345730460173101887137912696264512591839193499583163497499108558592879341866590739295229669644048951043108985379660660803200412500255351767040 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (236805056182225173862376230273933189736252972002797751756445890343887897616984946700034470905254692466062889441636821965102208650036743773051485129091 : Int) * (1907418144695969108345730460173101887137912696264512591839193499583163497499108558592879341866590739295229669644048951043108985379660660803200412500255351767040 : Int) = (236805056182225173862376230273933189736252972002797751756445890343887897616984946700034470905254692466062889441636821965102208650036743773051485129091 : Int) * 1 * 3814836289391938216691460920346203774275825392529025183678386999166326994998217117185758683733181478590459339288097902086217970759321321606400825000510703534080 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS002G019082E0LogY) * q11EdgeS002G019082E0LogP6) / ((1 : Rat) - (q11EdgeS002G019082E0LogY ^ 2)))) = N3.frac (236805056182225173862376230273933189736252972002797751756445890343887897616984946700034470905254692466062889441636821965102208650036743773051485129091) (1907418144695969108345730460173101887137912696264512591839193499583163497499108558592879341866590739295229669644048951043108985379660660803200412500255351767040) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge61 : (q11EdgeS002G019082E0LogK : Rat) = (3 : Rat) := by simp only [q11EdgeS002G019082E0LogK, Int.cast_ofNat]
  have hBridge62 : (q11EdgeS002G019082E0LogK : Rat) = N3.frac (3) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (3 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS002G019082E0LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((395120823623 : Int) * 1099511627776 - (790241647245 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := rfl
  have hBridge71 : (q11EdgeS002G019082E0LogUp - q11EdgeS002G019082E0LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (790241647245 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (790241647245 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 1099511627776 * (790241647245 : Int) = (1 : Int) * 1099511627776 * (790241647245 : Int) := rfl
  have hBridge77 : ((q11EdgeS002G019082E0LogUp - q11EdgeS002G019082E0LogDown) / q11EdgeS002G019082E0LogDown) = N3.frac (1) (790241647245) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (3803289743653515111231036410204977673675185440668269283990790855105968070443398074721224846245813117780563290008490441336112256686905420765 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (1907418144695969108345730460173101887137912696264512591839193499583163497499108558592879341866590739295229669644048951043108985379660660803200412500255351767040 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (440613591424768864027863736299986535928857832837102408714853698403710767922294077034955127971182460777198053687775307690958175622701612645539295287558986258186240 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-1256160440926977371649758556703009579786832371242451340895659866759673837877750046365084004632406332340427145931718345723175949961535659336 : Int) * 1907418144695969108345730460173101887137912696264512591839193499583163497499108558592879341866590739295229669644048951043108985379660660803200412500255351767040 - (236805056182225173862376230273933189736252972002797751756445890343887897616984946700034470905254692466062889441636821965102208650036743773051485129091 : Int) * 3803289743653515111231036410204977673675185440668269283990790855105968070443398074721224846245813117780563290008490441336112256686905420765) * (440613591424768864027863736299986535928857832837102408714853698403710767922294077034955127971182460777198053687775307690958175622701612645539295287558986258186240 : Int) = (-145527004460858939426068475038272760318462638641443971752923708868204398977585299265313176616436507123351708060283100087448315138930996781955140192974697635058997 : Int) * 3803289743653515111231036410204977673675185440668269283990790855105968070443398074721224846245813117780563290008490441336112256686905420765 * 1907418144695969108345730460173101887137912696264512591839193499583163497499108558592879341866590739295229669644048951043108985379660660803200412500255351767040 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS002G019082E0LogY * q11EdgeS002G019082E0LogH0)) - ((2 : Rat) * (((-q11EdgeS002G019082E0LogY) * q11EdgeS002G019082E0LogP6) / ((1 : Rat) - (q11EdgeS002G019082E0LogY ^ 2))))) = N3.frac (-145527004460858939426068475038272760318462638641443971752923708868204398977585299265313176616436507123351708060283100087448315138930996781955140192974697635058997) (440613591424768864027863736299986535928857832837102408714853698403710767922294077034955127971182460777198053687775307690958175622701612645539295287558986258186240) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (3 : Int) * (693147180559945309417 : Int) * (1000000000000000000000 : Int) = (2079441541679835928251 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS002G019082E0LogK : Rat) * L2.lo) = N3.frac (2079441541679835928251) (1000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (440613591424768864027863736299986535928857832837102408714853698403710767922294077034955127971182460777198053687775307690958175622701612645539295287558986258186240 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (42020186560131918337618230466841367333303244861326447364316339340563847343663604453559410855406042173118405693795710343452279627103959335855416802173517824000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-145527004460858939426068475038272760318462638641443971752923708868204398977585299265313176616436507123351708060283100087448315138930996781955140192974697635058997 : Int) * 1000000000000000000000 + (2079441541679835928251 : Int) * 440613591424768864027863736299986535928857832837102408714853698403710767922294077034955127971182460777198053687775307690958175622701612645539295287558986258186240) * (42020186560131918337618230466841367333303244861326447364316339340563847343663604453559410855406042173118405693795710343452279627103959335855416802173517824000000000000000000000 : Int) = (73499984872489143627463965799416964161752299356008309391491622946907779351710354937820763974787652388170089050577350265778175867050930973524762111388763954579894558462756692699 : Int) * 440613591424768864027863736299986535928857832837102408714853698403710767922294077034955127971182460777198053687775307690958175622701612645539295287558986258186240 * 1000000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS002G019082E0LogY * q11EdgeS002G019082E0LogH0)) - ((2 : Rat) * (((-q11EdgeS002G019082E0LogY) * q11EdgeS002G019082E0LogP6) / ((1 : Rat) - (q11EdgeS002G019082E0LogY ^ 2))))) + ((q11EdgeS002G019082E0LogK : Rat) * L2.lo)) = N3.frac (73499984872489143627463965799416964161752299356008309391491622946907779351710354937820763974787652388170089050577350265778175867050930973524762111388763954579894558462756692699) (42020186560131918337618230466841367333303244861326447364316339340563847343663604453559410855406042173118405693795710343452279627103959335855416802173517824000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (3803289743653515111231036410204977673675185440668269283990790855105968070443398074721224846245813117780563290008490441336112256686905420765 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (1907418144695969108345730460173101887137912696264512591839193499583163497499108558592879341866590739295229669644048951043108985379660660803200412500255351767040 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (88122718284953772805572747259997307185771566567420481742970739680742153584458815406991025594236492155439610737555061538191635124540322529107859057511797251637248 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-1256160440926977371649758556703009579786832371242451340895659866759673837877750046365084004632406332340427145931718345723175949961535659336 : Int) * 1907418144695969108345730460173101887137912696264512591839193499583163497499108558592879341866590739295229669644048951043108985379660660803200412500255351767040 + (236805056182225173862376230273933189736252972002797751756445890343887897616984946700034470905254692466062889441636821965102208650036743773051485129091 : Int) * 3803289743653515111231036410204977673675185440668269283990790855105968070443398074721224846245813117780563290008490441336112256686905420765) * (88122718284953772805572747259997307185771566567420481742970739680742153584458815406991025594236492155439610737555061538191635124540322529107859057511797251637248 : Int) = (-29105400870291000693976088942770988386381100996659019737526229511345279527741818113253226248204116313024808028192409033082420678210755277127632913964982301083791 : Int) * 3803289743653515111231036410204977673675185440668269283990790855105968070443398074721224846245813117780563290008490441336112256686905420765 * 1907418144695969108345730460173101887137912696264512591839193499583163497499108558592879341866590739295229669644048951043108985379660660803200412500255351767040 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS002G019082E0LogY * q11EdgeS002G019082E0LogH0)) + ((2 : Rat) * (((-q11EdgeS002G019082E0LogY) * q11EdgeS002G019082E0LogP6) / ((1 : Rat) - (q11EdgeS002G019082E0LogY ^ 2))))) = N3.frac (-29105400870291000693976088942770988386381100996659019737526229511345279527741818113253226248204116313024808028192409033082420678210755277127632913964982301083791) (88122718284953772805572747259997307185771566567420481742970739680742153584458815406991025594236492155439610737555061538191635124540322529107859057511797251637248) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (88122718284953772805572747259997307185771566567420481742970739680742153584458815406991025594236492155439610737555061538191635124540322529107859057511797251637248 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (790241647245 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (440613591424768864027863736299986535928857832837102408714853698403710767922294077034955127971182460777198053687775307690958175622701612645539295287558986258186240 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-29105400870291000693976088942770988386381100996659019737526229511345279527741818113253226248204116313024808028192409033082420678210755277127632913964982301083791 : Int) * 790241647245 + (1 : Int) * 88122718284953772805572747259997307185771566567420481742970739680742153584458815406991025594236492155439610737555061538191635124540322529107859057511797251637248) * (440613591424768864027863736299986535928857832837102408714853698403710767922294077034955127971182460777198053687775307690958175622701612645539295287558986258186240 : Int) = (-145527004350897435296954012425149095192892705161988386569208770939436608775976938844385397580859317777375742900461298398562580020118575662480660020495647059929803 : Int) * 88122718284953772805572747259997307185771566567420481742970739680742153584458815406991025594236492155439610737555061538191635124540322529107859057511797251637248 * 790241647245 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS002G019082E0LogY * q11EdgeS002G019082E0LogH0)) + ((2 : Rat) * (((-q11EdgeS002G019082E0LogY) * q11EdgeS002G019082E0LogP6) / ((1 : Rat) - (q11EdgeS002G019082E0LogY ^ 2))))) + ((q11EdgeS002G019082E0LogUp - q11EdgeS002G019082E0LogDown) / q11EdgeS002G019082E0LogDown)) = N3.frac (-145527004350897435296954012425149095192892705161988386569208770939436608775976938844385397580859317777375742900461298398562580020118575662480660020495647059929803) (440613591424768864027863736299986535928857832837102408714853698403710767922294077034955127971182460777198053687775307690958175622701612645539295287558986258186240) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (3 : Int) * (693147180559945309418 : Int) * (500000000000000000000 : Int) = (1039720770839917964127 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS002G019082E0LogK : Rat) * L2.hi) = N3.frac (1039720770839917964127) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (440613591424768864027863736299986535928857832837102408714853698403710767922294077034955127971182460777198053687775307690958175622701612645539295287558986258186240 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (42020186560131918337618230466841367333303244861326447364316339340563847343663604453559410855406042173118405693795710343452279627103959335855416802173517824000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-145527004350897435296954012425149095192892705161988386569208770939436608775976938844385397580859317777375742900461298398562580020118575662480660020495647059929803 : Int) * 500000000000000000000 + (1039720770839917964127 : Int) * 440613591424768864027863736299986535928857832837102408714853698403710767922294077034955127971182460777198053687775307690958175622701612645539295287558986258186240) * (42020186560131918337618230466841367333303244861326447364316339340563847343663604453559410855406042173118405693795710343452279627103959335855416802173517824000000000000000000000 : Int) = (73499984882975889855723653546170463356627398985253642566340323606400185951494530955213772334634155796323702192947130717668866601902362538098751474043178647750996308442031152421 : Int) * 440613591424768864027863736299986535928857832837102408714853698403710767922294077034955127971182460777198053687775307690958175622701612645539295287558986258186240 * 500000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS002G019082E0LogY * q11EdgeS002G019082E0LogH0)) + ((2 : Rat) * (((-q11EdgeS002G019082E0LogY) * q11EdgeS002G019082E0LogP6) / ((1 : Rat) - (q11EdgeS002G019082E0LogY ^ 2))))) + ((q11EdgeS002G019082E0LogUp - q11EdgeS002G019082E0LogDown) / q11EdgeS002G019082E0LogDown)) + ((q11EdgeS002G019082E0LogK : Rat) * L2.hi)) = N3.frac (73499984882975889855723653546170463356627398985253642566340323606400185951494530955213772334634155796323702192947130717668866601902362538098751474043178647750996308442031152421) (42020186560131918337618230466841367333303244861326447364316339340563847343663604453559410855406042173118405693795710343452279627103959335855416802173517824000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (42020186560131918337618230466841367333303244861326447364316339340563847343663604453559410855406042173118405693795710343452279627103959335855416802173517824000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (1923220590489 : Int) * 42020186560131918337618230466841367333303244861326447364316339340563847343663604453559410855406042173118405693795710343452279627103959335855416802173517824000000000000000000000 ≤ (73499984872489143627463965799416964161752299356008309391491622946907779351710354937820763974787652388170089050577350265778175867050930973524762111388763954579894558462756692699 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 27064419710701914611394759788904168335527765027734536672503142270122897605367140873706475219331457019131012853170155685147876502728577130865435545128420281830407461715704807424 rfl
  have hInt115 : (73499984872489143627463965799416964161752299356008309391491622946907779351710354937820763974787652388170089050577350265778175867050930973524762111388763954579894558462756692699 : Int) * 1099511627776 < ((1923220590489 : Int)+1) * 42020186560131918337618230466841367333303244861326447364316339340563847343663604453559410855406042173118405693795710343452279627103959335855416802173517824000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 14955766849430003726223470677937198997775479833591910691813197070440949738296463579852935636074585153987392840625554658304403124375382204989981257045097542169592538284295192575 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS002G019082E0LogY * q11EdgeS002G019082E0LogH0)) - ((2 : Rat) * (((-q11EdgeS002G019082E0LogY) * q11EdgeS002G019082E0LogP6) / ((1 : Rat) - (q11EdgeS002G019082E0LogY ^ 2))))) + ((q11EdgeS002G019082E0LogK : Rat) * L2.lo))) = N3.frac (1923220590489) 1099511627776 := root129_rdn_cert (1923220590489 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (42020186560131918337618230466841367333303244861326447364316339340563847343663604453559410855406042173118405693795710343452279627103959335855416802173517824000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((1923220590765 : Int)-1) * 42020186560131918337618230466841367333303244861326447364316339340563847343663604453559410855406042173118405693795710343452279627103959335855416802173517824000000000000000000000 < (73499984882975889855723653546170463356627398985253642566340323606400185951494530955213772334634155796323702192947130717668866601902362538098751474043178647750996308442031152421 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1812531182062097840802940588554382038845801692310396122570510055409621268563425801273409783580756234353185829428037933270112137753259892890098388500695084864642934114873245695 rfl
  have hInt119 : (73499984882975889855723653546170463356627398985253642566340323606400185951494530955213772334634155796323702192947130717668866601902362538098751474043178647750996308442031152421 : Int) * 1099511627776 ≤ (1923220590765 : Int) * 42020186560131918337618230466841367333303244861326447364316339340563847343663604453559410855406042173118405693795710343452279627103959335855416802173517824000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 40207655378069820496815289878286985294457443169016051241745829285154226075100178652286001071825285938765219864367672410182167489350699442965318413672822739135357065885126754304 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS002G019082E0LogY * q11EdgeS002G019082E0LogH0)) + ((2 : Rat) * (((-q11EdgeS002G019082E0LogY) * q11EdgeS002G019082E0LogP6) / ((1 : Rat) - (q11EdgeS002G019082E0LogY ^ 2))))) + ((q11EdgeS002G019082E0LogUp - q11EdgeS002G019082E0LogDown) / q11EdgeS002G019082E0LogDown)) + ((q11EdgeS002G019082E0LogK : Rat) * L2.hi))) = N3.frac (1923220590765) 1099511627776 := root129_rup_cert (1923220590765 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS002G019082E0LogPositive.lo = N3.frac (1923220590489) (1099511627776) := rfl
  have hBridge122 : q11EdgeS002G019082E0LogPositive.hi = N3.frac (1923220590765) (1099511627776) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (1923220590489 : Int) * 1099511627776 = (1923220590489 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS002G019082E0LogY * q11EdgeS002G019082E0LogH0)) - ((2 : Rat) * (((-q11EdgeS002G019082E0LogY) * q11EdgeS002G019082E0LogP6) / ((1 : Rat) - (q11EdgeS002G019082E0LogY ^ 2))))) + ((q11EdgeS002G019082E0LogK : Rat) * L2.lo))) = q11EdgeS002G019082E0LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (1923220590765 : Int) * 1099511627776 = (1923220590765 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS002G019082E0LogY * q11EdgeS002G019082E0LogH0)) + ((2 : Rat) * (((-q11EdgeS002G019082E0LogY) * q11EdgeS002G019082E0LogP6) / ((1 : Rat) - (q11EdgeS002G019082E0LogY ^ 2))))) + ((q11EdgeS002G019082E0LogUp - q11EdgeS002G019082E0LogDown) / q11EdgeS002G019082E0LogDown)) + ((q11EdgeS002G019082E0LogK : Rat) * L2.hi))) = q11EdgeS002G019082E0LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS002G019082E0LogValue : QI := ⟨((1923220590489 : Rat) / 1099511627776), ((1923220590765 : Rat) / 1099511627776)⟩
theorem q11EdgeS002G019082E0LogValue_exact : logI q11EdgeS002G019082E0LogArgument = q11EdgeS002G019082E0LogValue := by
  refine q11LogI082_exact q11EdgeS002G019082E0LogArgument q11EdgeS002G019082E0LogK q11EdgeS002G019082E0LogPositive q11EdgeS002G019082E0LogValue q11EdgeS002G019082E0LogK_exact q11EdgeS002G019082E0LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G019082E0LogArgument = N3.frac (9089369001196704417343073330137030345579841) (1580824508048140089032503051281396025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (1580824508048140089032503051281396025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1580824508048140089032503051281396024999999 rfl
  have hInt7 : (0 : Int) * 1580824508048140089032503051281396025000000 < (9089369001196704417343073330137030345579841 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 9089369001196704417343073330137030345579840 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS002G019082E0LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS002G019082E0LogPositive.lo = N3.frac (1923220590489) (1099511627776) := rfl
  have hBridge10 : q11EdgeS002G019082E0LogPositive.hi = N3.frac (1923220590765) (1099511627776) := rfl
  have hBridge11 : q11EdgeS002G019082E0LogValue.lo = N3.frac (1923220590489) (1099511627776) := rfl
  have hBridge12 : q11EdgeS002G019082E0LogValue.hi = N3.frac (1923220590765) (1099511627776) := rfl
  have hInt13 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1923220590489 : Int) * 1099511627776 = (1923220590489 : Int) * 1099511627776 := rfl
  have hBridge16 : q11EdgeS002G019082E0LogPositive.lo = q11EdgeS002G019082E0LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1923220590765 : Int) * 1099511627776 = (1923220590765 : Int) * 1099511627776 := rfl
  have hBridge20 : q11EdgeS002G019082E0LogPositive.hi = q11EdgeS002G019082E0LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS002G019082E0AtanMagnitude : Rat := ((3006902272625412930721 : Rat) / 218878331675000000000)
def q11EdgeS002G019082E0AtanReduced : Rat := ((218878331675000000000 : Rat) / 3006902272625412930721)
def q11EdgeS002G019082E0AtanRatio : Rat := ((218878331675000000000 : Rat) / 3006902272625412930721)
def q11EdgeS002G019082E0AtanDown : Rat := ((80035614371 : Rat) / 1099511627776)
def q11EdgeS002G019082E0AtanUp : Rat := ((20008903593 : Rat) / 274877906944)
def q11EdgeS002G019082E0AtanIndex : Nat := 0
theorem q11EdgeS002G019082E0AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS002G019082E0AtanArgument = q11EdgeS002G019082E0AtanMagnitude := by
  have hBridge1 : q11EdgeS002G019082E0AtanArgument = N3.frac (3006902272625412930721) (218878331675000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (218878331675000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 218878331674999999999 rfl
  have hInt5 : (0 : Int) * 218878331675000000000 ≤ (3006902272625412930721 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3006902272625412930721 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS002G019082E0AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS002G019082E0AtanMagnitude = N3.frac (3006902272625412930721) (218878331675000000000) := rfl
  have hInt8 : (218878331675000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (218878331675000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (3006902272625412930721 : Int) * 218878331675000000000 = (3006902272625412930721 : Int) * 218878331675000000000 := rfl
  have hBridge11 : q11EdgeS002G019082E0AtanArgument = q11EdgeS002G019082E0AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS002G019082E0AtanReduced_exact : q11AtanPArg082 q11EdgeS002G019082E0AtanMagnitude = q11EdgeS002G019082E0AtanReduced := by
  have hBridge1 : q11EdgeS002G019082E0AtanMagnitude = N3.frac (3006902272625412930721) (218878331675000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (218878331675000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 218878331674999999999 rfl
  have hInt5 : (1 : Int) * 218878331675000000000 < (3006902272625412930721 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2788023940950412930720 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS002G019082E0AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (218878331675000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (3006902272625412930721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (3006902272625412930721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 218878331675000000000 * (3006902272625412930721 : Int) = (218878331675000000000 : Int) * 1 * (3006902272625412930721 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS002G019082E0AtanMagnitude) = N3.frac (218878331675000000000) (3006902272625412930721) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS002G019082E0AtanReduced = N3.frac (218878331675000000000) (3006902272625412930721) := rfl
  have hInt14 : (3006902272625412930721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3006902272625412930721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (218878331675000000000 : Int) * 3006902272625412930721 = (218878331675000000000 : Int) * 3006902272625412930721 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS002G019082E0AtanMagnitude) = q11EdgeS002G019082E0AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS002G019082E0AtanIndex_exact : atIdx q11EdgeS002G019082E0AtanReduced = q11EdgeS002G019082E0AtanIndex := by
  have hBridge1 : q11EdgeS002G019082E0AtanReduced = N3.frac (218878331675000000000) (3006902272625412930721) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (3006902272625412930721 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3006902272625412930720 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (218878331675000000000 : Int) * 8 < (1 : Int) * 3006902272625412930721 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1255875619225412930720 rfl
  have hBridge13 : q11EdgeS002G019082E0AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS002G019082E0AtanIndex]
theorem q11EdgeS002G019082E0AtanRatio_exact : (q11EdgeS002G019082E0AtanReduced - (q11EdgeS002G019082E0AtanIndex : Rat) / 4) / (1 + q11EdgeS002G019082E0AtanReduced * ((q11EdgeS002G019082E0AtanIndex : Rat) / 4)) = q11EdgeS002G019082E0AtanRatio := by
  have hBridge1 : q11EdgeS002G019082E0AtanReduced = N3.frac (218878331675000000000) (3006902272625412930721) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS002G019082E0AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS002G019082E0AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS002G019082E0AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS002G019082E0AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (3006902272625412930721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3006902272625412930721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((218878331675000000000 : Int) * 1 - (0 : Int) * 3006902272625412930721) * (3006902272625412930721 : Int) = (218878331675000000000 : Int) * 3006902272625412930721 * 1 := rfl
  have hBridge16 : (q11EdgeS002G019082E0AtanReduced - ((q11EdgeS002G019082E0AtanIndex : Rat) / (4 : Rat))) = N3.frac (218878331675000000000) (3006902272625412930721) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (3006902272625412930721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (218878331675000000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 3006902272625412930721 * 1 := rfl
  have hBridge22 : (q11EdgeS002G019082E0AtanReduced * ((q11EdgeS002G019082E0AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS002G019082E0AtanReduced * ((q11EdgeS002G019082E0AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (3006902272625412930721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (3006902272625412930721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (218878331675000000000 : Int) * 1 * (3006902272625412930721 : Int) = (218878331675000000000 : Int) * 3006902272625412930721 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS002G019082E0AtanReduced - ((q11EdgeS002G019082E0AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS002G019082E0AtanReduced * ((q11EdgeS002G019082E0AtanIndex : Rat) / (4 : Rat))))) = N3.frac (218878331675000000000) (3006902272625412930721) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS002G019082E0AtanRatio = N3.frac (218878331675000000000) (3006902272625412930721) := rfl
  have hInt35 : (3006902272625412930721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (3006902272625412930721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (218878331675000000000 : Int) * 3006902272625412930721 = (218878331675000000000 : Int) * 3006902272625412930721 := rfl
  have hBridge38 : ((q11EdgeS002G019082E0AtanReduced - ((q11EdgeS002G019082E0AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS002G019082E0AtanReduced * ((q11EdgeS002G019082E0AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS002G019082E0AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS002G019082E0AtanDown_exact : rdn q11EdgeS002G019082E0AtanRatio = q11EdgeS002G019082E0AtanDown := by
  have hBridge1 : q11EdgeS002G019082E0AtanRatio = N3.frac (218878331675000000000) (3006902272625412930721) := rfl
  have hInt2 : 0 < (3006902272625412930721 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (80035614371 : Int) * 3006902272625412930721 ≤ (218878331675000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1743411546977105008509 rfl
  have hInt4 : (218878331675000000000 : Int) * 1099511627776 < ((80035614371 : Int)+1) * 3006902272625412930721 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1263490725648307922211 rfl
  have hBridge5 : (rdn q11EdgeS002G019082E0AtanRatio) = N3.frac (80035614371) 1099511627776 := root129_rdn_cert (80035614371 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS002G019082E0AtanDown = N3.frac (80035614371) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (80035614371 : Int) * 1099511627776 = (80035614371 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS002G019082E0AtanRatio) = q11EdgeS002G019082E0AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS002G019082E0AtanUp_exact : rup q11EdgeS002G019082E0AtanRatio = q11EdgeS002G019082E0AtanUp := by
  have hBridge1 : q11EdgeS002G019082E0AtanRatio = N3.frac (218878331675000000000) (3006902272625412930721) := rfl
  have hInt2 : 0 < (3006902272625412930721 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((80035614372 : Int)-1) * 3006902272625412930721 < (218878331675000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1743411546977105008508 rfl
  have hInt4 : (218878331675000000000 : Int) * 1099511627776 ≤ (80035614372 : Int) * 3006902272625412930721 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1263490725648307922212 rfl
  have hBridge5 : (rup q11EdgeS002G019082E0AtanRatio) = N3.frac (80035614372) 1099511627776 := root129_rup_cert (80035614372 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS002G019082E0AtanUp = N3.frac (20008903593) (274877906944) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (80035614372 : Int) * 274877906944 = (20008903593 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS002G019082E0AtanRatio) = q11EdgeS002G019082E0AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS002G019082E0AtanH0 : Rat := ((8931742602639879383715099610494923924347143941645432469962919625506085823051040547769677119396216845745567899849872705260493 : Rat) / (3465 * 2 ^ 400))
def q11EdgeS002G019082E0AtanH1 : Rat := ((2459251290926273096656306801266372256637439518663849536148905913634208719902348561993471981776893467 : Rat) / (3465 * 2 ^ 320))
def q11EdgeS002G019082E0AtanH2 : Rat := ((1219809870841420832249970388860866842699697162620534272106875787579999679293 : Rat) / (3465 * 2 ^ 240))
def q11EdgeS002G019082E0AtanH3 : Rat := ((144094957972726651283910270324368762636209124061295 : Rat) / (693 * 2 ^ 160))
def q11EdgeS002G019082E0AtanH4 : Rat := ((13240532719651230126237167 : Rat) / (99 * 2 ^ 80))
def q11EdgeS002G019082E0AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS002G019082E0AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS002G019082E0AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS002G019082E0AtanP1 : Rat := ((6405699567743421725641 : Rat) / (1 * 2 ^ 80))
def q11EdgeS002G019082E0AtanP2 : Rat := ((41032986952188259941626568857049042276860881 : Rat) / (1 * 2 ^ 160))
def q11EdgeS002G019082E0AtanP3 : Rat := ((262844986782853800378761190770199832758773747597368806837507549721 : Rat) / (1 * 2 ^ 240))
def q11EdgeS002G019082E0AtanP4 : Rat := ((1683706018218451985760730004941267049054571371983369837420253246657285733303951428096161 : Rat) / (1 * 2 ^ 320))
def q11EdgeS002G019082E0AtanP5 : Rat := ((10785314913108935630133896918018127256965558803345629345703250344432193703573591317122643827101581341907364201 : Rat) / (1 * 2 ^ 400))
def q11EdgeS002G019082E0AtanP6 : Rat := ((69087487076878589014064632538142283634776225431596609614000870774159784187601889312153333334570832411651355861057702091673287177841 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS002G019082E0AtanH6_exact : hsum (-q11EdgeS002G019082E0AtanDown ^ 2) 6 0 = q11EdgeS002G019082E0AtanH6 := by
  have hBridge1 : q11EdgeS002G019082E0AtanDown = N3.frac (80035614371) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (80035614371 : Int) * (80035614371 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (6405699567743421725641 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G019082E0AtanDown * q11EdgeS002G019082E0AtanDown) = N3.frac (6405699567743421725641) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G019082E0AtanDown ^ 2) = (q11EdgeS002G019082E0AtanDown * q11EdgeS002G019082E0AtanDown) := pow_two q11EdgeS002G019082E0AtanDown
  have hBridge8 : (q11EdgeS002G019082E0AtanDown ^ 2) = N3.frac (6405699567743421725641) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G019082E0AtanDown ^ 2)) = N3.frac (-6405699567743421725641) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (6405699567743421725641) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G019082E0AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS002G019082E0AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS002G019082E0AtanH5_exact : hsum (-q11EdgeS002G019082E0AtanDown ^ 2) 5 1 = q11EdgeS002G019082E0AtanH5 := by
  have hBridge1 : q11EdgeS002G019082E0AtanDown = N3.frac (80035614371) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (80035614371 : Int) * (80035614371 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (6405699567743421725641 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G019082E0AtanDown * q11EdgeS002G019082E0AtanDown) = N3.frac (6405699567743421725641) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G019082E0AtanDown ^ 2) = (q11EdgeS002G019082E0AtanDown * q11EdgeS002G019082E0AtanDown) := pow_two q11EdgeS002G019082E0AtanDown
  have hBridge8 : (q11EdgeS002G019082E0AtanDown ^ 2) = N3.frac (6405699567743421725641) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G019082E0AtanDown ^ 2)) = N3.frac (-6405699567743421725641) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (6405699567743421725641) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G019082E0AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G019082E0AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-6405699567743421725641 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS002G019082E0AtanDown ^ 2)) * q11EdgeS002G019082E0AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS002G019082E0AtanDown ^ 2)) * q11EdgeS002G019082E0AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS002G019082E0AtanDown ^ 2)) * q11EdgeS002G019082E0AtanH6)) = q11EdgeS002G019082E0AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G019082E0AtanDown ^ 2) 5 0 q11EdgeS002G019082E0AtanH6 q11EdgeS002G019082E0AtanH5 q11EdgeS002G019082E0AtanH6_exact hBridge33
private theorem root158SharedFracBridge_da1807e3b8ae6d43 : q11EdgeS002G019082E0AtanH4 = N3.frac (13240532719651230126237167) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS002G019082E0AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G019082E0AtanH4_exact : hsum (-q11EdgeS002G019082E0AtanDown ^ 2) 4 2 = q11EdgeS002G019082E0AtanH4 := by
  have hBridge1 : q11EdgeS002G019082E0AtanDown = N3.frac (80035614371) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (80035614371 : Int) * (80035614371 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (6405699567743421725641 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G019082E0AtanDown * q11EdgeS002G019082E0AtanDown) = N3.frac (6405699567743421725641) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G019082E0AtanDown ^ 2) = (q11EdgeS002G019082E0AtanDown * q11EdgeS002G019082E0AtanDown) := pow_two q11EdgeS002G019082E0AtanDown
  have hBridge8 : (q11EdgeS002G019082E0AtanDown ^ 2) = N3.frac (6405699567743421725641) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G019082E0AtanDown ^ 2)) = N3.frac (-6405699567743421725641) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (6405699567743421725641) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G019082E0AtanH4 = N3.frac (13240532719651230126237167) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_da1807e3b8ae6d43
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G019082E0AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-6405699567743421725641 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-6405699567743421725641 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS002G019082E0AtanDown ^ 2)) * q11EdgeS002G019082E0AtanH5) = N3.frac (-6405699567743421725641) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-6405699567743421725641 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13240532719651230126237167 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS002G019082E0AtanDown ^ 2)) * q11EdgeS002G019082E0AtanH5)) = N3.frac (13240532719651230126237167) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (13240532719651230126237167 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13240532719651230126237167 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS002G019082E0AtanDown ^ 2)) * q11EdgeS002G019082E0AtanH5)) = q11EdgeS002G019082E0AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G019082E0AtanDown ^ 2) 4 1 q11EdgeS002G019082E0AtanH5 q11EdgeS002G019082E0AtanH4 q11EdgeS002G019082E0AtanH5_exact hBridge33
private theorem root158SharedFracBridge_1cdb79e981976e23 : q11EdgeS002G019082E0AtanH3 = N3.frac (144094957972726651283910270324368762636209124061295) (((693 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS002G019082E0AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G019082E0AtanH3_exact : hsum (-q11EdgeS002G019082E0AtanDown ^ 2) 3 3 = q11EdgeS002G019082E0AtanH3 := by
  have hBridge1 : q11EdgeS002G019082E0AtanDown = N3.frac (80035614371) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (80035614371 : Int) * (80035614371 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (6405699567743421725641 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G019082E0AtanDown * q11EdgeS002G019082E0AtanDown) = N3.frac (6405699567743421725641) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G019082E0AtanDown ^ 2) = (q11EdgeS002G019082E0AtanDown * q11EdgeS002G019082E0AtanDown) := pow_two q11EdgeS002G019082E0AtanDown
  have hBridge8 : (q11EdgeS002G019082E0AtanDown ^ 2) = N3.frac (6405699567743421725641) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G019082E0AtanDown ^ 2)) = N3.frac (-6405699567743421725641) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (6405699567743421725641) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G019082E0AtanH3 = N3.frac (144094957972726651283910270324368762636209124061295) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_1cdb79e981976e23
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G019082E0AtanH4 = N3.frac (13240532719651230126237167) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_da1807e3b8ae6d43
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-6405699567743421725641 : Int) * (13240532719651230126237167 : Int) * (((99 * 2 ^ 160 : Nat) : Int) : Int) = (-84814874718962516893504016363322329961171099047 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G019082E0AtanDown ^ 2)) * q11EdgeS002G019082E0AtanH4) = N3.frac (-84814874718962516893504016363322329961171099047) (((99 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 160 : Nat) : Int) + (-84814874718962516893504016363322329961171099047 : Int) * 7) * (((693 * 2 ^ 160 : Nat) : Int) : Int) = (144094957972726651283910270324368762636209124061295 : Int) * 7 * ((99 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS002G019082E0AtanDown ^ 2)) * q11EdgeS002G019082E0AtanH4)) = N3.frac (144094957972726651283910270324368762636209124061295) (((693 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (144094957972726651283910270324368762636209124061295 : Int) * ((693 * 2 ^ 160 : Nat) : Int) = (144094957972726651283910270324368762636209124061295 : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS002G019082E0AtanDown ^ 2)) * q11EdgeS002G019082E0AtanH4)) = q11EdgeS002G019082E0AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G019082E0AtanDown ^ 2) 3 2 q11EdgeS002G019082E0AtanH4 q11EdgeS002G019082E0AtanH3 q11EdgeS002G019082E0AtanH4_exact hBridge33
private theorem root158SharedFracBridge_2873f3bd217967a7 : q11EdgeS002G019082E0AtanH2 = N3.frac (1219809870841420832249970388860866842699697162620534272106875787579999679293) (((3465 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS002G019082E0AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G019082E0AtanH2_exact : hsum (-q11EdgeS002G019082E0AtanDown ^ 2) 2 4 = q11EdgeS002G019082E0AtanH2 := by
  have hBridge1 : q11EdgeS002G019082E0AtanDown = N3.frac (80035614371) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (80035614371 : Int) * (80035614371 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (6405699567743421725641 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G019082E0AtanDown * q11EdgeS002G019082E0AtanDown) = N3.frac (6405699567743421725641) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G019082E0AtanDown ^ 2) = (q11EdgeS002G019082E0AtanDown * q11EdgeS002G019082E0AtanDown) := pow_two q11EdgeS002G019082E0AtanDown
  have hBridge8 : (q11EdgeS002G019082E0AtanDown ^ 2) = N3.frac (6405699567743421725641) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G019082E0AtanDown ^ 2)) = N3.frac (-6405699567743421725641) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (6405699567743421725641) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G019082E0AtanH2 = N3.frac (1219809870841420832249970388860866842699697162620534272106875787579999679293) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_2873f3bd217967a7
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G019082E0AtanH3 = N3.frac (144094957972726651283910270324368762636209124061295) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_1cdb79e981976e23
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-6405699567743421725641 : Int) * (144094957972726651283910270324368762636209124061295 : Int) * (((693 * 2 ^ 240 : Nat) : Int) : Int) = (-923029009999901630250955830795137753749835582853933174279461983157165095 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G019082E0AtanDown ^ 2)) * q11EdgeS002G019082E0AtanH3) = N3.frac (-923029009999901630250955830795137753749835582853933174279461983157165095) (((693 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 240 : Nat) : Int) + (-923029009999901630250955830795137753749835582853933174279461983157165095 : Int) * 5) * (((3465 * 2 ^ 240 : Nat) : Int) : Int) = (1219809870841420832249970388860866842699697162620534272106875787579999679293 : Int) * 5 * ((693 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS002G019082E0AtanDown ^ 2)) * q11EdgeS002G019082E0AtanH3)) = N3.frac (1219809870841420832249970388860866842699697162620534272106875787579999679293) (((3465 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (1219809870841420832249970388860866842699697162620534272106875787579999679293 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) = (1219809870841420832249970388860866842699697162620534272106875787579999679293 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS002G019082E0AtanDown ^ 2)) * q11EdgeS002G019082E0AtanH3)) = q11EdgeS002G019082E0AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G019082E0AtanDown ^ 2) 2 3 q11EdgeS002G019082E0AtanH3 q11EdgeS002G019082E0AtanH2 q11EdgeS002G019082E0AtanH3_exact hBridge33
private theorem root158SharedFracBridge_a88039b243bff893 : q11EdgeS002G019082E0AtanH1 = N3.frac (2459251290926273096656306801266372256637439518663849536148905913634208719902348561993471981776893467) (((3465 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS002G019082E0AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G019082E0AtanH1_exact : hsum (-q11EdgeS002G019082E0AtanDown ^ 2) 1 5 = q11EdgeS002G019082E0AtanH1 := by
  have hBridge1 : q11EdgeS002G019082E0AtanDown = N3.frac (80035614371) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (80035614371 : Int) * (80035614371 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (6405699567743421725641 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G019082E0AtanDown * q11EdgeS002G019082E0AtanDown) = N3.frac (6405699567743421725641) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G019082E0AtanDown ^ 2) = (q11EdgeS002G019082E0AtanDown * q11EdgeS002G019082E0AtanDown) := pow_two q11EdgeS002G019082E0AtanDown
  have hBridge8 : (q11EdgeS002G019082E0AtanDown ^ 2) = N3.frac (6405699567743421725641) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G019082E0AtanDown ^ 2)) = N3.frac (-6405699567743421725641) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (6405699567743421725641) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G019082E0AtanH1 = N3.frac (2459251290926273096656306801266372256637439518663849536148905913634208719902348561993471981776893467) (((3465 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_a88039b243bff893
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G019082E0AtanH2 = N3.frac (1219809870841420832249970388860866842699697162620534272106875787579999679293) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_2873f3bd217967a7
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-6405699567743421725641 : Int) * (1219809870841420832249970388860866842699697162620534272106875787579999679293 : Int) * (((3465 * 2 ^ 320 : Nat) : Int) : Int) = (-7813735562378048509943269359460435728684204658084413139927143400455063374291273283049228634851813 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G019082E0AtanDown ^ 2)) * q11EdgeS002G019082E0AtanH2) = N3.frac (-7813735562378048509943269359460435728684204658084413139927143400455063374291273283049228634851813) (((3465 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) + (-7813735562378048509943269359460435728684204658084413139927143400455063374291273283049228634851813 : Int) * 3) * (((3465 * 2 ^ 320 : Nat) : Int) : Int) = (2459251290926273096656306801266372256637439518663849536148905913634208719902348561993471981776893467 : Int) * 3 * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS002G019082E0AtanDown ^ 2)) * q11EdgeS002G019082E0AtanH2)) = N3.frac (2459251290926273096656306801266372256637439518663849536148905913634208719902348561993471981776893467) (((3465 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (2459251290926273096656306801266372256637439518663849536148905913634208719902348561993471981776893467 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) = (2459251290926273096656306801266372256637439518663849536148905913634208719902348561993471981776893467 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS002G019082E0AtanDown ^ 2)) * q11EdgeS002G019082E0AtanH2)) = q11EdgeS002G019082E0AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G019082E0AtanDown ^ 2) 1 4 q11EdgeS002G019082E0AtanH2 q11EdgeS002G019082E0AtanH1 q11EdgeS002G019082E0AtanH2_exact hBridge33
private theorem root158SharedFracBridge_23ddde9952c86ee2 : q11EdgeS002G019082E0AtanH0 = N3.frac (8931742602639879383715099610494923924347143941645432469962919625506085823051040547769677119396216845745567899849872705260493) (((3465 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS002G019082E0AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G019082E0AtanH0_exact : hsum (-q11EdgeS002G019082E0AtanDown ^ 2) 0 6 = q11EdgeS002G019082E0AtanH0 := by
  have hBridge1 : q11EdgeS002G019082E0AtanDown = N3.frac (80035614371) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (80035614371 : Int) * (80035614371 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (6405699567743421725641 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G019082E0AtanDown * q11EdgeS002G019082E0AtanDown) = N3.frac (6405699567743421725641) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G019082E0AtanDown ^ 2) = (q11EdgeS002G019082E0AtanDown * q11EdgeS002G019082E0AtanDown) := pow_two q11EdgeS002G019082E0AtanDown
  have hBridge8 : (q11EdgeS002G019082E0AtanDown ^ 2) = N3.frac (6405699567743421725641) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G019082E0AtanDown ^ 2)) = N3.frac (-6405699567743421725641) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (6405699567743421725641) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G019082E0AtanH0 = N3.frac (8931742602639879383715099610494923924347143941645432469962919625506085823051040547769677119396216845745567899849872705260493) (((3465 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_23ddde9952c86ee2
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G019082E0AtanH1 = N3.frac (2459251290926273096656306801266372256637439518663849536148905913634208719902348561993471981776893467) (((3465 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_a88039b243bff893
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-6405699567743421725641 : Int) * (2459251290926273096656306801266372256637439518663849536148905913634208719902348561993471981776893467 : Int) * (((3465 * 2 ^ 400 : Nat) : Int) : Int) = (-15753224931258879442660320495512220205286630507827001995315044907258187237314191622044029719460740179836591035697359287347 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G019082E0AtanDown ^ 2)) * q11EdgeS002G019082E0AtanH1) = N3.frac (-15753224931258879442660320495512220205286630507827001995315044907258187237314191622044029719460740179836591035697359287347) (((3465 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) + (-15753224931258879442660320495512220205286630507827001995315044907258187237314191622044029719460740179836591035697359287347 : Int) * 1) * (((3465 * 2 ^ 400 : Nat) : Int) : Int) = (8931742602639879383715099610494923924347143941645432469962919625506085823051040547769677119396216845745567899849872705260493 : Int) * 1 * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS002G019082E0AtanDown ^ 2)) * q11EdgeS002G019082E0AtanH1)) = N3.frac (8931742602639879383715099610494923924347143941645432469962919625506085823051040547769677119396216845745567899849872705260493) (((3465 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (8931742602639879383715099610494923924347143941645432469962919625506085823051040547769677119396216845745567899849872705260493 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) = (8931742602639879383715099610494923924347143941645432469962919625506085823051040547769677119396216845745567899849872705260493 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS002G019082E0AtanDown ^ 2)) * q11EdgeS002G019082E0AtanH1)) = q11EdgeS002G019082E0AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G019082E0AtanDown ^ 2) 0 5 q11EdgeS002G019082E0AtanH1 q11EdgeS002G019082E0AtanH0 q11EdgeS002G019082E0AtanH1_exact hBridge33
theorem q11EdgeS002G019082E0AtanP0_exact : (q11EdgeS002G019082E0AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS002G019082E0AtanP0 := by
  have hBridge1 : q11EdgeS002G019082E0AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS002G019082E0AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_82f65e1a855b0e2f : q11EdgeS002G019082E0AtanP1 = N3.frac (6405699567743421725641) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS002G019082E0AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G019082E0AtanP1_exact : (q11EdgeS002G019082E0AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS002G019082E0AtanP1 := by
  have hBridge1 : q11EdgeS002G019082E0AtanP1 = N3.frac (6405699567743421725641) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_82f65e1a855b0e2f
  have hBridge2 : q11EdgeS002G019082E0AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS002G019082E0AtanDown = N3.frac (80035614371) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (80035614371 : Int) * (80035614371 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (6405699567743421725641 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G019082E0AtanDown * q11EdgeS002G019082E0AtanDown) = N3.frac (6405699567743421725641) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G019082E0AtanDown ^ 2) = (q11EdgeS002G019082E0AtanDown * q11EdgeS002G019082E0AtanDown) := pow_two q11EdgeS002G019082E0AtanDown
  have hBridge10 : (q11EdgeS002G019082E0AtanDown ^ 2) = N3.frac (6405699567743421725641) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (6405699567743421725641 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (6405699567743421725641 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G019082E0AtanP0 * (q11EdgeS002G019082E0AtanDown ^ 2)) = N3.frac (6405699567743421725641) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (6405699567743421725641 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (6405699567743421725641 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G019082E0AtanP0 * (q11EdgeS002G019082E0AtanDown ^ 2)) = q11EdgeS002G019082E0AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G019082E0AtanDown ^ 2) 0 q11EdgeS002G019082E0AtanP0 q11EdgeS002G019082E0AtanP1 q11EdgeS002G019082E0AtanP0_exact hBridge19
private theorem root158SharedFracBridge_f669e7a8ad279f90 : q11EdgeS002G019082E0AtanP2 = N3.frac (41032986952188259941626568857049042276860881) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS002G019082E0AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G019082E0AtanP2_exact : (q11EdgeS002G019082E0AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS002G019082E0AtanP2 := by
  have hBridge1 : q11EdgeS002G019082E0AtanP2 = N3.frac (41032986952188259941626568857049042276860881) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_f669e7a8ad279f90
  have hBridge2 : q11EdgeS002G019082E0AtanP1 = N3.frac (6405699567743421725641) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_82f65e1a855b0e2f
  have hBridge3 : q11EdgeS002G019082E0AtanDown = N3.frac (80035614371) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (80035614371 : Int) * (80035614371 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (6405699567743421725641 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G019082E0AtanDown * q11EdgeS002G019082E0AtanDown) = N3.frac (6405699567743421725641) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G019082E0AtanDown ^ 2) = (q11EdgeS002G019082E0AtanDown * q11EdgeS002G019082E0AtanDown) := pow_two q11EdgeS002G019082E0AtanDown
  have hBridge10 : (q11EdgeS002G019082E0AtanDown ^ 2) = N3.frac (6405699567743421725641) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (6405699567743421725641 : Int) * (6405699567743421725641 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (41032986952188259941626568857049042276860881 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G019082E0AtanP1 * (q11EdgeS002G019082E0AtanDown ^ 2)) = N3.frac (41032986952188259941626568857049042276860881) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (41032986952188259941626568857049042276860881 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (41032986952188259941626568857049042276860881 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G019082E0AtanP1 * (q11EdgeS002G019082E0AtanDown ^ 2)) = q11EdgeS002G019082E0AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G019082E0AtanDown ^ 2) 1 q11EdgeS002G019082E0AtanP1 q11EdgeS002G019082E0AtanP2 q11EdgeS002G019082E0AtanP1_exact hBridge19
private theorem root158SharedFracBridge_de722afeb8eac3f4 : q11EdgeS002G019082E0AtanP3 = N3.frac (262844986782853800378761190770199832758773747597368806837507549721) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS002G019082E0AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G019082E0AtanP3_exact : (q11EdgeS002G019082E0AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS002G019082E0AtanP3 := by
  have hBridge1 : q11EdgeS002G019082E0AtanP3 = N3.frac (262844986782853800378761190770199832758773747597368806837507549721) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_de722afeb8eac3f4
  have hBridge2 : q11EdgeS002G019082E0AtanP2 = N3.frac (41032986952188259941626568857049042276860881) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_f669e7a8ad279f90
  have hBridge3 : q11EdgeS002G019082E0AtanDown = N3.frac (80035614371) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (80035614371 : Int) * (80035614371 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (6405699567743421725641 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G019082E0AtanDown * q11EdgeS002G019082E0AtanDown) = N3.frac (6405699567743421725641) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G019082E0AtanDown ^ 2) = (q11EdgeS002G019082E0AtanDown * q11EdgeS002G019082E0AtanDown) := pow_two q11EdgeS002G019082E0AtanDown
  have hBridge10 : (q11EdgeS002G019082E0AtanDown ^ 2) = N3.frac (6405699567743421725641) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (41032986952188259941626568857049042276860881 : Int) * (6405699567743421725641 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (262844986782853800378761190770199832758773747597368806837507549721 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G019082E0AtanP2 * (q11EdgeS002G019082E0AtanDown ^ 2)) = N3.frac (262844986782853800378761190770199832758773747597368806837507549721) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (262844986782853800378761190770199832758773747597368806837507549721 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (262844986782853800378761190770199832758773747597368806837507549721 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G019082E0AtanP2 * (q11EdgeS002G019082E0AtanDown ^ 2)) = q11EdgeS002G019082E0AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G019082E0AtanDown ^ 2) 2 q11EdgeS002G019082E0AtanP2 q11EdgeS002G019082E0AtanP3 q11EdgeS002G019082E0AtanP2_exact hBridge19
private theorem root158SharedFracBridge_457603a98616fc5b : q11EdgeS002G019082E0AtanP4 = N3.frac (1683706018218451985760730004941267049054571371983369837420253246657285733303951428096161) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS002G019082E0AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G019082E0AtanP4_exact : (q11EdgeS002G019082E0AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS002G019082E0AtanP4 := by
  have hBridge1 : q11EdgeS002G019082E0AtanP4 = N3.frac (1683706018218451985760730004941267049054571371983369837420253246657285733303951428096161) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_457603a98616fc5b
  have hBridge2 : q11EdgeS002G019082E0AtanP3 = N3.frac (262844986782853800378761190770199832758773747597368806837507549721) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_de722afeb8eac3f4
  have hBridge3 : q11EdgeS002G019082E0AtanDown = N3.frac (80035614371) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (80035614371 : Int) * (80035614371 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (6405699567743421725641 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G019082E0AtanDown * q11EdgeS002G019082E0AtanDown) = N3.frac (6405699567743421725641) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G019082E0AtanDown ^ 2) = (q11EdgeS002G019082E0AtanDown * q11EdgeS002G019082E0AtanDown) := pow_two q11EdgeS002G019082E0AtanDown
  have hBridge10 : (q11EdgeS002G019082E0AtanDown ^ 2) = N3.frac (6405699567743421725641) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (262844986782853800378761190770199832758773747597368806837507549721 : Int) * (6405699567743421725641 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (1683706018218451985760730004941267049054571371983369837420253246657285733303951428096161 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G019082E0AtanP3 * (q11EdgeS002G019082E0AtanDown ^ 2)) = N3.frac (1683706018218451985760730004941267049054571371983369837420253246657285733303951428096161) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1683706018218451985760730004941267049054571371983369837420253246657285733303951428096161 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (1683706018218451985760730004941267049054571371983369837420253246657285733303951428096161 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G019082E0AtanP3 * (q11EdgeS002G019082E0AtanDown ^ 2)) = q11EdgeS002G019082E0AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G019082E0AtanDown ^ 2) 3 q11EdgeS002G019082E0AtanP3 q11EdgeS002G019082E0AtanP4 q11EdgeS002G019082E0AtanP3_exact hBridge19
private theorem root158SharedFracBridge_5ff05db38bf1b451 : q11EdgeS002G019082E0AtanP5 = N3.frac (10785314913108935630133896918018127256965558803345629345703250344432193703573591317122643827101581341907364201) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS002G019082E0AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G019082E0AtanP5_exact : (q11EdgeS002G019082E0AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS002G019082E0AtanP5 := by
  have hBridge1 : q11EdgeS002G019082E0AtanP5 = N3.frac (10785314913108935630133896918018127256965558803345629345703250344432193703573591317122643827101581341907364201) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_5ff05db38bf1b451
  have hBridge2 : q11EdgeS002G019082E0AtanP4 = N3.frac (1683706018218451985760730004941267049054571371983369837420253246657285733303951428096161) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_457603a98616fc5b
  have hBridge3 : q11EdgeS002G019082E0AtanDown = N3.frac (80035614371) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (80035614371 : Int) * (80035614371 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (6405699567743421725641 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G019082E0AtanDown * q11EdgeS002G019082E0AtanDown) = N3.frac (6405699567743421725641) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G019082E0AtanDown ^ 2) = (q11EdgeS002G019082E0AtanDown * q11EdgeS002G019082E0AtanDown) := pow_two q11EdgeS002G019082E0AtanDown
  have hBridge10 : (q11EdgeS002G019082E0AtanDown ^ 2) = N3.frac (6405699567743421725641) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1683706018218451985760730004941267049054571371983369837420253246657285733303951428096161 : Int) * (6405699567743421725641 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (10785314913108935630133896918018127256965558803345629345703250344432193703573591317122643827101581341907364201 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G019082E0AtanP4 * (q11EdgeS002G019082E0AtanDown ^ 2)) = N3.frac (10785314913108935630133896918018127256965558803345629345703250344432193703573591317122643827101581341907364201) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (10785314913108935630133896918018127256965558803345629345703250344432193703573591317122643827101581341907364201 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (10785314913108935630133896918018127256965558803345629345703250344432193703573591317122643827101581341907364201 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G019082E0AtanP4 * (q11EdgeS002G019082E0AtanDown ^ 2)) = q11EdgeS002G019082E0AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G019082E0AtanDown ^ 2) 4 q11EdgeS002G019082E0AtanP4 q11EdgeS002G019082E0AtanP5 q11EdgeS002G019082E0AtanP4_exact hBridge19
private theorem root158SharedFracBridge_ef3fd2bfacf98879 : q11EdgeS002G019082E0AtanP6 = N3.frac (69087487076878589014064632538142283634776225431596609614000870774159784187601889312153333334570832411651355861057702091673287177841) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS002G019082E0AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G019082E0AtanP6_exact : (q11EdgeS002G019082E0AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS002G019082E0AtanP6 := by
  have hBridge1 : q11EdgeS002G019082E0AtanP6 = N3.frac (69087487076878589014064632538142283634776225431596609614000870774159784187601889312153333334570832411651355861057702091673287177841) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_ef3fd2bfacf98879
  have hBridge2 : q11EdgeS002G019082E0AtanP5 = N3.frac (10785314913108935630133896918018127256965558803345629345703250344432193703573591317122643827101581341907364201) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_5ff05db38bf1b451
  have hBridge3 : q11EdgeS002G019082E0AtanDown = N3.frac (80035614371) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (80035614371 : Int) * (80035614371 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (6405699567743421725641 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G019082E0AtanDown * q11EdgeS002G019082E0AtanDown) = N3.frac (6405699567743421725641) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G019082E0AtanDown ^ 2) = (q11EdgeS002G019082E0AtanDown * q11EdgeS002G019082E0AtanDown) := pow_two q11EdgeS002G019082E0AtanDown
  have hBridge10 : (q11EdgeS002G019082E0AtanDown ^ 2) = N3.frac (6405699567743421725641) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (10785314913108935630133896918018127256965558803345629345703250344432193703573591317122643827101581341907364201 : Int) * (6405699567743421725641 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (69087487076878589014064632538142283634776225431596609614000870774159784187601889312153333334570832411651355861057702091673287177841 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G019082E0AtanP5 * (q11EdgeS002G019082E0AtanDown ^ 2)) = N3.frac (69087487076878589014064632538142283634776225431596609614000870774159784187601889312153333334570832411651355861057702091673287177841) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (69087487076878589014064632538142283634776225431596609614000870774159784187601889312153333334570832411651355861057702091673287177841 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (69087487076878589014064632538142283634776225431596609614000870774159784187601889312153333334570832411651355861057702091673287177841 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G019082E0AtanP5 * (q11EdgeS002G019082E0AtanDown ^ 2)) = q11EdgeS002G019082E0AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G019082E0AtanDown ^ 2) 5 q11EdgeS002G019082E0AtanP5 q11EdgeS002G019082E0AtanP6 q11EdgeS002G019082E0AtanP5_exact hBridge19
def q11EdgeS002G019082E0AtanSeries : QI := ⟨((11234726062055954314226539417406302258527676651778898381564659319822420031204272942269527179259529566079840142327614186128508127256808866372388071425550203688949 : Rat) / (45045 * 2 ^ 520)), ((11234726062196611796829674964719296669522703719564442720122494754361822024080248082521724635751991306109603726528021776174077703276096785180549237451896451033099 : Rat) / (45045 * 2 ^ 520))⟩
def q11EdgeS002G019082E0AtanShifted : QI := ⟨((11234726062055954314226539417406302258527676651778898381564659319822420031204272942269527179259529566079840142327614186128508127256808866372388071425550203688949 : Rat) / (45045 * 2 ^ 520)), ((11234726062196611796829674964719296669522703719564442720122494754361822024080248082521724635751991306109603726528021776174077703276096785180549237451896451033099 : Rat) / (45045 * 2 ^ 520))⟩
def q11EdgeS002G019082E0AtanPositive : QI := ⟨((4417989201744562692482064829914218594631379427021987829275415375811936188251181204191884827926665868542009976738876844159487293148478386527165283405505847657563961638079593057 : Rat) / (859165191650390625 * 2 ^ 520)), ((4417989201747245521068189203804417353663122025966119637217569110348618125913141980645851530163467593590064010623581350864160113371063321847711749582491861792838724607305155999 : Rat) / (859165191650390625 * 2 ^ 520))⟩
def q11EdgeS002G019082E0AtanValue : QI := ⟨((411803531217 : Rat) / 274877906944), ((823607062435 : Rat) / 549755813888)⟩
private theorem root158SharedFracBridge_ca912ce339cb3155 : q11EdgeS002G019082E0AtanSeries.lo = N3.frac (11234726062055954314226539417406302258527676651778898381564659319822420031204272942269527179259529566079840142327614186128508127256808866372388071425550203688949) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G019082E0AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_7b510d8051a04399 : q11EdgeS002G019082E0AtanSeries.hi = N3.frac (11234726062196611796829674964719296669522703719564442720122494754361822024080248082521724635751991306109603726528021776174077703276096785180549237451896451033099) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G019082E0AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G019082E0AtanSeries_exact : atser q11EdgeS002G019082E0AtanRatio = q11EdgeS002G019082E0AtanSeries := by
  refine q11Atser082_exact q11EdgeS002G019082E0AtanRatio q11EdgeS002G019082E0AtanDown q11EdgeS002G019082E0AtanUp q11EdgeS002G019082E0AtanH0 q11EdgeS002G019082E0AtanP6 q11EdgeS002G019082E0AtanSeries
    q11EdgeS002G019082E0AtanDown_exact q11EdgeS002G019082E0AtanUp_exact q11EdgeS002G019082E0AtanH0_exact q11EdgeS002G019082E0AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G019082E0AtanDown = N3.frac (80035614371) (1099511627776) := rfl
  have hBridge5 : q11EdgeS002G019082E0AtanUp = N3.frac (20008903593) (274877906944) := rfl
  have hBridge6 : q11EdgeS002G019082E0AtanH0 = N3.frac (8931742602639879383715099610494923924347143941645432469962919625506085823051040547769677119396216845745567899849872705260493) (((3465 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_23ddde9952c86ee2
  have hBridge7 : q11EdgeS002G019082E0AtanP6 = N3.frac (69087487076878589014064632538142283634776225431596609614000870774159784187601889312153333334570832411651355861057702091673287177841) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_ef3fd2bfacf98879
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt10 : (0 : Int) * 1099511627776 ≤ (80035614371 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 80035614371 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS002G019082E0AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt14 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt15 : (80035614371 : Int) * (8931742602639879383715099610494923924347143941645432469962919625506085823051040547769677119396216845745567899849872705260493 : Int) * (((3465 * 2 ^ 440 : Nat) : Int) : Int) = (714857506605917272940974849755424035662029990448762760379474275816272820647343223931578482055177735822386264414780760631667360849344903 : Int) * 1099511627776 * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS002G019082E0AtanDown * q11EdgeS002G019082E0AtanH0) = N3.frac (714857506605917272940974849755424035662029990448762760379474275816272820647343223931578482055177735822386264414780760631667360849344903) (((3465 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (80035614371 : Int) * (69087487076878589014064632538142283634776225431596609614000870774159784187601889312153333334570832411651355861057702091673287177841 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (5529459473546500780716274025092574761722254183522229285897204855738856718775488332258530630387930665683395844994904900788563302687621172353011 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS002G019082E0AtanDown * q11EdgeS002G019082E0AtanP6) = N3.frac (5529459473546500780716274025092574761722254183522229285897204855738856718775488332258530630387930665683395844994904900788563302687621172353011) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (5529459473546500780716274025092574761722254183522229285897204855738856718775488332258530630387930665683395844994904900788563302687621172353011 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (5529459473546500780716274025092574761722254183522229285897204855738856718775488332258530630387930665683395844994904900788563302687621172353011 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS002G019082E0AtanDown * q11EdgeS002G019082E0AtanP6) / (13 : Rat)) = N3.frac (5529459473546500780716274025092574761722254183522229285897204855738856718775488332258530630387930665683395844994904900788563302687621172353011) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt30 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : ((714857506605917272940974849755424035662029990448762760379474275816272820647343223931578482055177735822386264414780760631667360849344903 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (5529459473546500780716274025092574761722254183522229285897204855738856718775488332258530630387930665683395844994904900788563302687621172353011 : Int) * ((3465 * 2 ^ 440 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (11234726062055954314226539417406302258527676651778898381564659319822420031204272942269527179259529566079840142327614186128508127256808866372388071425550203688949 : Int) * ((3465 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS002G019082E0AtanDown * q11EdgeS002G019082E0AtanH0) - ((q11EdgeS002G019082E0AtanDown * q11EdgeS002G019082E0AtanP6) / (13 : Rat))) = N3.frac (11234726062055954314226539417406302258527676651778898381564659319822420031204272942269527179259529566079840142327614186128508127256808866372388071425550203688949) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt35 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt37 : ((714857506605917272940974849755424035662029990448762760379474275816272820647343223931578482055177735822386264414780760631667360849344903 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (5529459473546500780716274025092574761722254183522229285897204855738856718775488332258530630387930665683395844994904900788563302687621172353011 : Int) * ((3465 * 2 ^ 440 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (11234726062055992633380691094656712622306670543321997116786151128871371298833923212546588293393672117697108730687127372061713941947771331116075696640274610055179 : Int) * ((3465 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS002G019082E0AtanDown * q11EdgeS002G019082E0AtanH0) + ((q11EdgeS002G019082E0AtanDown * q11EdgeS002G019082E0AtanP6) / (13 : Rat))) = N3.frac (11234726062055992633380691094656712622306670543321997116786151128871371298833923212546588293393672117697108730687127372061713941947771331116075696640274610055179) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((20008903593 : Int) * 1099511627776 - (80035614371 : Int) * 274877906944) * (1099511627776 : Int) = (1 : Int) * 274877906944 * 1099511627776 := rfl
  have hBridge43 : (q11EdgeS002G019082E0AtanUp - q11EdgeS002G019082E0AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt47 : ((11234726062055992633380691094656712622306670543321997116786151128871371298833923212546588293393672117697108730687127372061713941947771331116075696640274610055179 : Int) * 1099511627776 + (1 : Int) * ((45045 * 2 ^ 520 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (11234726062196611796829674964719296669522703719564442720122494754361822024080248082521724635751991306109603726528021776174077703276096785180549237451896451033099 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS002G019082E0AtanDown * q11EdgeS002G019082E0AtanH0) + ((q11EdgeS002G019082E0AtanDown * q11EdgeS002G019082E0AtanP6) / (13 : Rat))) + (q11EdgeS002G019082E0AtanUp - q11EdgeS002G019082E0AtanDown)) = N3.frac (11234726062196611796829674964719296669522703719564442720122494754361822024080248082521724635751991306109603726528021776174077703276096785180549237451896451033099) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS002G019082E0AtanSeries.lo = N3.frac (11234726062055954314226539417406302258527676651778898381564659319822420031204272942269527179259529566079840142327614186128508127256808866372388071425550203688949) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_ca912ce339cb3155
  have hBridge52 : q11EdgeS002G019082E0AtanSeries.hi = N3.frac (11234726062196611796829674964719296669522703719564442720122494754361822024080248082521724635751991306109603726528021776174077703276096785180549237451896451033099) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_7b510d8051a04399
  have hInt53 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt54 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt55 : (11234726062055954314226539417406302258527676651778898381564659319822420031204272942269527179259529566079840142327614186128508127256808866372388071425550203688949 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (11234726062055954314226539417406302258527676651778898381564659319822420031204272942269527179259529566079840142327614186128508127256808866372388071425550203688949 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS002G019082E0AtanDown * q11EdgeS002G019082E0AtanH0) - ((q11EdgeS002G019082E0AtanDown * q11EdgeS002G019082E0AtanP6) / (13 : Rat))) = q11EdgeS002G019082E0AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt58 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt59 : (11234726062196611796829674964719296669522703719564442720122494754361822024080248082521724635751991306109603726528021776174077703276096785180549237451896451033099 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (11234726062196611796829674964719296669522703719564442720122494754361822024080248082521724635751991306109603726528021776174077703276096785180549237451896451033099 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS002G019082E0AtanDown * q11EdgeS002G019082E0AtanH0) + ((q11EdgeS002G019082E0AtanDown * q11EdgeS002G019082E0AtanP6) / (13 : Rat))) + (q11EdgeS002G019082E0AtanUp - q11EdgeS002G019082E0AtanDown)) = q11EdgeS002G019082E0AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_5133d393250d987f : q11EdgeS002G019082E0AtanShifted.lo = N3.frac (11234726062055954314226539417406302258527676651778898381564659319822420031204272942269527179259529566079840142327614186128508127256808866372388071425550203688949) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G019082E0AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_cd9b411bc8e421a6 : q11EdgeS002G019082E0AtanShifted.hi = N3.frac (11234726062196611796829674964719296669522703719564442720122494754361822024080248082521724635751991306109603726528021776174077703276096785180549237451896451033099) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G019082E0AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G019082E0AtanShifted_exact : atanS q11EdgeS002G019082E0AtanReduced = q11EdgeS002G019082E0AtanShifted := by
  refine q11AtanS082_exact q11EdgeS002G019082E0AtanReduced q11EdgeS002G019082E0AtanRatio q11EdgeS002G019082E0AtanIndex q11EdgeS002G019082E0AtanSeries q11EdgeS002G019082E0AtanShifted
    q11EdgeS002G019082E0AtanIndex_exact q11EdgeS002G019082E0AtanRatio_exact q11EdgeS002G019082E0AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G019082E0AtanSeries.lo = N3.frac (11234726062055954314226539417406302258527676651778898381564659319822420031204272942269527179259529566079840142327614186128508127256808866372388071425550203688949) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_ca912ce339cb3155
  have hBridge5 : q11EdgeS002G019082E0AtanSeries.hi = N3.frac (11234726062196611796829674964719296669522703719564442720122494754361822024080248082521724635751991306109603726528021776174077703276096785180549237451896451033099) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_7b510d8051a04399
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt8 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt9 : ((0 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) + (11234726062055954314226539417406302258527676651778898381564659319822420031204272942269527179259529566079840142327614186128508127256808866372388071425550203688949 : Int) * 1) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (11234726062055954314226539417406302258527676651778898381564659319822420031204272942269527179259529566079840142327614186128508127256808866372388071425550203688949 : Int) * 1 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS002G019082E0AtanSeries.lo) = N3.frac (11234726062055954314226539417406302258527676651778898381564659319822420031204272942269527179259529566079840142327614186128508127256808866372388071425550203688949) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt13 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt14 : ((0 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) + (11234726062196611796829674964719296669522703719564442720122494754361822024080248082521724635751991306109603726528021776174077703276096785180549237451896451033099 : Int) * 1) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (11234726062196611796829674964719296669522703719564442720122494754361822024080248082521724635751991306109603726528021776174077703276096785180549237451896451033099 : Int) * 1 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS002G019082E0AtanSeries.hi) = N3.frac (11234726062196611796829674964719296669522703719564442720122494754361822024080248082521724635751991306109603726528021776174077703276096785180549237451896451033099) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS002G019082E0AtanShifted.lo = N3.frac (11234726062055954314226539417406302258527676651778898381564659319822420031204272942269527179259529566079840142327614186128508127256808866372388071425550203688949) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_5133d393250d987f
  have hBridge17 : q11EdgeS002G019082E0AtanShifted.hi = N3.frac (11234726062196611796829674964719296669522703719564442720122494754361822024080248082521724635751991306109603726528021776174077703276096785180549237451896451033099) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_cd9b411bc8e421a6
  have hInt18 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt19 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt20 : (11234726062055954314226539417406302258527676651778898381564659319822420031204272942269527179259529566079840142327614186128508127256808866372388071425550203688949 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (11234726062055954314226539417406302258527676651778898381564659319822420031204272942269527179259529566079840142327614186128508127256808866372388071425550203688949 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS002G019082E0AtanSeries.lo) = q11EdgeS002G019082E0AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt23 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt24 : (11234726062196611796829674964719296669522703719564442720122494754361822024080248082521724635751991306109603726528021776174077703276096785180549237451896451033099 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (11234726062196611796829674964719296669522703719564442720122494754361822024080248082521724635751991306109603726528021776174077703276096785180549237451896451033099 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS002G019082E0AtanSeries.hi) = q11EdgeS002G019082E0AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS002G019082E0AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_fca921a2397c6380 : q11EdgeS002G019082E0AtanPositive.lo = N3.frac (4417989201744562692482064829914218594631379427021987829275415375811936188251181204191884827926665868542009976738876844159487293148478386527165283405505847657563961638079593057) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G019082E0AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_85373f50c3344be5 : q11EdgeS002G019082E0AtanPositive.hi = N3.frac (4417989201747245521068189203804417353663122025966119637217569110348618125913141980645851530163467593590064010623581350864160113371063321847711749582491861792838724607305155999) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G019082E0AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G019082E0AtanPositive_exact : atanP q11EdgeS002G019082E0AtanMagnitude = q11EdgeS002G019082E0AtanPositive := by
  refine q11AtanP082_exact q11EdgeS002G019082E0AtanMagnitude q11EdgeS002G019082E0AtanReduced q11EdgeS002G019082E0AtanShifted q11EdgeS002G019082E0AtanPositive
    q11EdgeS002G019082E0AtanReduced_exact q11EdgeS002G019082E0AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G019082E0AtanMagnitude = N3.frac (3006902272625412930721) (218878331675000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (218878331675000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 218878331674999999999 rfl
  have hInt7 : (1 : Int) * 218878331675000000000 < (3006902272625412930721 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2788023940950412930720 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS002G019082E0AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS002G019082E0AtanShifted.lo = N3.frac (11234726062055954314226539417406302258527676651778898381564659319822420031204272942269527179259529566079840142327614186128508127256808866372388071425550203688949) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_5133d393250d987f
  have hBridge24 : q11EdgeS002G019082E0AtanShifted.hi = N3.frac (11234726062196611796829674964719296669522703719564442720122494754361822024080248082521724635751991306109603726528021776174077703276096785180549237451896451033099) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_cd9b411bc8e421a6
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt33 : ((157079632679489661923 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) - (11234726062196611796829674964719296669522703719564442720122494754361822024080248082521724635751991306109603726528021776174077703276096785180549237451896451033099 : Int) * 100000000000000000000) * (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) = (4417989201744562692482064829914218594631379427021987829275415375811936188251181204191884827926665868542009976738876844159487293148478386527165283405505847657563961638079593057 : Int) * 100000000000000000000 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS002G019082E0AtanShifted.hi) = N3.frac (4417989201744562692482064829914218594631379427021987829275415375811936188251181204191884827926665868542009976738876844159487293148478386527165283405505847657563961638079593057) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt42 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt43 : ((314159265358979323847 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) - (11234726062055954314226539417406302258527676651778898381564659319822420031204272942269527179259529566079840142327614186128508127256808866372388071425550203688949 : Int) * 200000000000000000000) * (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) = (4417989201747245521068189203804417353663122025966119637217569110348618125913141980645851530163467593590064010623581350864160113371063321847711749582491861792838724607305155999 : Int) * 200000000000000000000 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS002G019082E0AtanShifted.lo) = N3.frac (4417989201747245521068189203804417353663122025966119637217569110348618125913141980645851530163467593590064010623581350864160113371063321847711749582491861792838724607305155999) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS002G019082E0AtanPositive.lo = N3.frac (4417989201744562692482064829914218594631379427021987829275415375811936188251181204191884827926665868542009976738876844159487293148478386527165283405505847657563961638079593057) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_fca921a2397c6380
  have hBridge46 : q11EdgeS002G019082E0AtanPositive.hi = N3.frac (4417989201747245521068189203804417353663122025966119637217569110348618125913141980645851530163467593590064010623581350864160113371063321847711749582491861792838724607305155999) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_85373f50c3344be5
  have hInt47 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt48 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt49 : (4417989201744562692482064829914218594631379427021987829275415375811936188251181204191884827926665868542009976738876844159487293148478386527165283405505847657563961638079593057 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) = (4417989201744562692482064829914218594631379427021987829275415375811936188251181204191884827926665868542009976738876844159487293148478386527165283405505847657563961638079593057 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS002G019082E0AtanShifted.hi) = q11EdgeS002G019082E0AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt52 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt53 : (4417989201747245521068189203804417353663122025966119637217569110348618125913141980645851530163467593590064010623581350864160113371063321847711749582491861792838724607305155999 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) = (4417989201747245521068189203804417353663122025966119637217569110348618125913141980645851530163467593590064010623581350864160113371063321847711749582491861792838724607305155999 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS002G019082E0AtanShifted.lo) = q11EdgeS002G019082E0AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS002G019082E0AtanValue_exact : atanI q11EdgeS002G019082E0AtanArgument = q11EdgeS002G019082E0AtanValue := by
  refine q11AtanI082_exact q11EdgeS002G019082E0AtanArgument q11EdgeS002G019082E0AtanMagnitude q11EdgeS002G019082E0AtanPositive q11EdgeS002G019082E0AtanValue
    q11EdgeS002G019082E0AtanMagnitude_exact q11EdgeS002G019082E0AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G019082E0AtanArgument = N3.frac (3006902272625412930721) (218878331675000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (218878331675000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 218878331674999999999 rfl
  have hInt7 : (0 : Int) * 218878331675000000000 ≤ (3006902272625412930721 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3006902272625412930721 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS002G019082E0AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS002G019082E0AtanPositive.lo = N3.frac (4417989201744562692482064829914218594631379427021987829275415375811936188251181204191884827926665868542009976738876844159487293148478386527165283405505847657563961638079593057) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_fca921a2397c6380
  have hBridge10 : q11EdgeS002G019082E0AtanPositive.hi = N3.frac (4417989201747245521068189203804417353663122025966119637217569110348618125913141980645851530163467593590064010623581350864160113371063321847711749582491861792838724607305155999) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_85373f50c3344be5
  have hInt11 : 0 < ((859165191650390625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt12 : (1647214124868 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) ≤ (4417989201744562692482064829914218594631379427021987829275415375811936188251181204191884827926665868542009976738876844159487293148478386527165283405505847657563961638079593057 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 2875413550679454204840456204954582021431505868958339754736339591163911006465505018021228694778036241859615533395992553925932836947020593989542210527914768320112748749737951232 rfl
  have hInt13 : (4417989201744562692482064829914218594631379427021987829275415375811936188251181204191884827926665868542009976738876844159487293148478386527165283405505847657563961638079593057 : Int) * 1099511627776 < ((1647214124868 : Int)+1) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 73584047974180005854426392917402054800466950321857314109157602353895930715466288473109331398370813317618280334526314046270989475167556612201459977354070079887251250262048767 rfl
  have hBridge14 : (rdn q11EdgeS002G019082E0AtanPositive.lo) = N3.frac (1647214124868) 1099511627776 := root129_rdn_cert (1647214124868 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((859165191650390625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt16 : ((1647214124870 : Int)-1) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) < (4417989201747245521068189203804417353663122025966119637217569110348618125913141980645851530163467593590064010623581350864160113371063321847711749582491861792838724607305155999 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 2876217177799414937346844642249084564102636083253400193555388858326357024050315620015455588352311804456894595283391954392701883234553807490218651484745623225878453218101428223 rfl
  have hInt17 : (4417989201747245521068189203804417353663122025966119637217569110348618125913141980645851530163467593590064010623581350864160113371063321847711749582491861792838724607305155999 : Int) * 1099511627776 ≤ (1647214124870 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 72780420854219273348037955622899512129336736026796875290108335191449913130655686478882437824095250720339218447126913579501943187634343111525019020523215174121546781898571776 rfl
  have hBridge18 : (rup q11EdgeS002G019082E0AtanPositive.hi) = N3.frac (1647214124870) 1099511627776 := root129_rup_cert (1647214124870 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS002G019082E0AtanValue.lo = N3.frac (411803531217) (274877906944) := rfl
  have hBridge20 : q11EdgeS002G019082E0AtanValue.hi = N3.frac (823607062435) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1647214124868 : Int) * 274877906944 = (411803531217 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS002G019082E0AtanPositive.lo) = q11EdgeS002G019082E0AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1647214124870 : Int) * 549755813888 = (823607062435 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS002G019082E0AtanPositive.hi) = q11EdgeS002G019082E0AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS002G019082E0 : EV := ⟨⟨((-43041428017 : Rat) / 1099511627776), ((-43041427685 : Rat) / 1099511627776)⟩, ⟨((1923220590489 : Rat) / 2199023255552), ((1923220590765 : Rat) / 2199023255552)⟩, ⟨((411803531217 : Rat) / 274877906944), ((823607062435 : Rat) / 549755813888)⟩⟩
theorem q11EdgeS002G019082E0AtU_exact : edge q11EdgeS002G019082E0U q11EdgeS002G019082Y = q11EdgeS002G019082E0 := by
  refine q11Edge082_exact q11EdgeS002G019082E0U q11EdgeS002G019082Y q11EdgeS002G019082E0LogArgument q11EdgeS002G019082E0AtanArgument q11EdgeS002G019082E0LogValue q11EdgeS002G019082E0AtanValue q11EdgeS002G019082E0
    q11EdgeS002G019082E0LogArgument_exact q11EdgeS002G019082E0AtanArgument_exact q11EdgeS002G019082E0LogValue_exact q11EdgeS002G019082E0AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G019082E0U = N3.frac (3006902272625412930721) (1257308437913362645000) := rfl
  have hBridge5 : q11EdgeS002G019082Y = N3.frac (43775666335000000) (251461687582672529) := rfl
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
  have hInt17 : 0 < (1257308437913362645000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1257308437913362644999 rfl
  have hInt18 : (0 : Int) * 1257308437913362645000 ≤ (3006902272625412930721 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3006902272625412930721 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS002G019082E0U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (251461687582672529 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 251461687582672528 rfl
  have hInt22 : (0 : Int) * 251461687582672529 ≤ (43775666335000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 43775666335000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS002G019082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS002G019082E0LogValue.lo = N3.frac (1923220590489) (1099511627776) := rfl
  have hBridge25 : q11EdgeS002G019082E0LogValue.hi = N3.frac (1923220590765) (1099511627776) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (1923220590489 : Int) * (2199023255552 : Int) = (1923220590489 : Int) * 2 * 1099511627776 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G019082E0LogValue.lo) = N3.frac (1923220590489) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (1923220590765 : Int) * (2199023255552 : Int) = (1923220590765 : Int) * 2 * 1099511627776 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G019082E0LogValue.hi) = N3.frac (1923220590765) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS002G019082E0AtanValue.lo = N3.frac (411803531217) (274877906944) := rfl
  have hBridge37 : q11EdgeS002G019082E0AtanValue.hi = N3.frac (823607062435) (549755813888) := rfl
  have hInt38 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((1923220590489 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-275802665063 : Int) * 2199023255552 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G019082E0LogValue.lo) - (1 : Rat)) = N3.frac (-275802665063) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (1257308437913362645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (2764850494373242389331485655040000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (3006902272625412930721 : Int) * (-275802665063 : Int) * (2764850494373242389331485655040000 : Int) = (-829311660374080276193713186100423 : Int) * 1257308437913362645000 * 2199023255552 := rfl
  have hBridge47 : (q11EdgeS002G019082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G019082E0LogValue.lo) - (1 : Rat))) = N3.frac (-829311660374080276193713186100423) (2764850494373242389331485655040000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (251461687582672529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (1080019724364547808332611584 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (43775666335000000 : Int) * (411803531217 : Int) * (1080019724364547808332611584 : Int) = (281671468408283569995234375 : Int) * 251461687582672529 * 274877906944 := rfl
  have hBridge52 : (q11EdgeS002G019082Y * q11EdgeS002G019082E0AtanValue.lo) = N3.frac (281671468408283569995234375) (1080019724364547808332611584) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (2764850494373242389331485655040000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (1080019724364547808332611584 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (2764850494373242389331485655040000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-829311660374080276193713186100423 : Int) * 1080019724364547808332611584 + (281671468408283569995234375 : Int) * 2764850494373242389331485655040000) * (2764850494373242389331485655040000 : Int) = (-108232701248874337005913186100423 : Int) * 2764850494373242389331485655040000 * 1080019724364547808332611584 := rfl
  have hBridge57 : ((q11EdgeS002G019082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G019082E0LogValue.lo) - (1 : Rat))) + (q11EdgeS002G019082Y * q11EdgeS002G019082E0AtanValue.lo)) = N3.frac (-108232701248874337005913186100423) (2764850494373242389331485655040000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((1923220590765 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-275802664787 : Int) * 2199023255552 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G019082E0LogValue.hi) - (1 : Rat)) = N3.frac (-275802664787) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (1257308437913362645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (2764850494373242389331485655040000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (3006902272625412930721 : Int) * (-275802664787 : Int) * (2764850494373242389331485655040000 : Int) = (-829311659544175248949099217221427 : Int) * 1257308437913362645000 * 2199023255552 := rfl
  have hBridge67 : (q11EdgeS002G019082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G019082E0LogValue.hi) - (1 : Rat))) = N3.frac (-829311659544175248949099217221427) (2764850494373242389331485655040000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (251461687582672529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (40755461296775388993683456 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (43775666335000000 : Int) * (823607062435 : Int) * (40755461296775388993683456 : Int) = (10629112015419832731640625 : Int) * 251461687582672529 * 549755813888 := rfl
  have hBridge72 : (q11EdgeS002G019082Y * q11EdgeS002G019082E0AtanValue.hi) = N3.frac (10629112015419832731640625) (40755461296775388993683456) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (2764850494373242389331485655040000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (40755461296775388993683456 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (2764850494373242389331485655040000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-829311659544175248949099217221427 : Int) * 40755461296775388993683456 + (10629112015419832731640625 : Int) * 2764850494373242389331485655040000) * (2764850494373242389331485655040000 : Int) = (-108232700418093796434599217221427 : Int) * 2764850494373242389331485655040000 * 40755461296775388993683456 := rfl
  have hBridge77 : ((q11EdgeS002G019082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G019082E0LogValue.hi) - (1 : Rat))) + (q11EdgeS002G019082Y * q11EdgeS002G019082E0AtanValue.hi)) = N3.frac (-108232700418093796434599217221427) (2764850494373242389331485655040000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (2764850494373242389331485655040000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-43041428017 : Int) * 2764850494373242389331485655040000 ≤ (-108232701248874337005913186100423 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2589445462259827186453742723530752 rfl
  have hInt80 : (-108232701248874337005913186100423 : Int) * 1099511627776 < ((-43041428017 : Int)+1) * 2764850494373242389331485655040000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 175405032113415202877742931509247 rfl
  have hBridge81 : (rdn ((q11EdgeS002G019082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G019082E0LogValue.lo) - (1 : Rat))) + (q11EdgeS002G019082Y * q11EdgeS002G019082E0AtanValue.lo))) = N3.frac (-43041428017) 1099511627776 := root129_rdn_cert (-43041428017 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (2764850494373242389331485655040000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-43041427685 : Int)-1) * 2764850494373242389331485655040000 < (-108232700418093796434599217221427 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 876796312907227251043888841883647 rfl
  have hInt84 : (-108232700418093796434599217221427 : Int) * 1099511627776 ≤ (-43041427685 : Int) * 2764850494373242389331485655040000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1888054181466015138287596813156352 rfl
  have hBridge85 : (rup ((q11EdgeS002G019082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G019082E0LogValue.hi) - (1 : Rat))) + (q11EdgeS002G019082Y * q11EdgeS002G019082E0AtanValue.hi))) = N3.frac (-43041427685) 1099511627776 := root129_rup_cert (-43041427685 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS002G019082E0.g.lo = N3.frac (-43041428017) (1099511627776) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-43041428017 : Int) * 1099511627776 = (-43041428017 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS002G019082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G019082E0LogValue.lo) - (1 : Rat))) + (q11EdgeS002G019082Y * q11EdgeS002G019082E0AtanValue.lo))) = q11EdgeS002G019082E0.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS002G019082E0.g.hi = N3.frac (-43041427685) (1099511627776) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-43041427685 : Int) * 1099511627776 = (-43041427685 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS002G019082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G019082E0LogValue.hi) - (1 : Rat))) + (q11EdgeS002G019082Y * q11EdgeS002G019082E0AtanValue.hi))) = q11EdgeS002G019082E0.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS002G019082E0.l.lo = N3.frac (1923220590489) (2199023255552) := rfl
  have hInt97 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (1923220590489 : Int) * 2199023255552 = (1923220590489 : Int) * 2199023255552 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G019082E0LogValue.lo) = q11EdgeS002G019082E0.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS002G019082E0.l.hi = N3.frac (1923220590765) (2199023255552) := rfl
  have hInt102 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1923220590765 : Int) * 2199023255552 = (1923220590765 : Int) * 2199023255552 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G019082E0LogValue.hi) = q11EdgeS002G019082E0.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS002G019082E0.a.lo = N3.frac (411803531217) (274877906944) := rfl
  have hInt107 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (411803531217 : Int) * 274877906944 = (411803531217 : Int) * 274877906944 := rfl
  have hBridge110 : q11EdgeS002G019082E0AtanValue.lo = q11EdgeS002G019082E0.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS002G019082E0.a.hi = N3.frac (823607062435) (549755813888) := rfl
  have hInt112 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (823607062435 : Int) * 549755813888 = (823607062435 : Int) * 549755813888 := rfl
  have hBridge115 : q11EdgeS002G019082E0AtanValue.hi = q11EdgeS002G019082E0.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS002G019082E0_exact : edge (q11EdgeS002G019082X) q11EdgeS002G019082Y = q11EdgeS002G019082E0 := by
  rw [q11EdgeS002G019082E0U_exact]
  exact q11EdgeS002G019082E0AtU_exact

end Li2Lean.P0.Q11Data
end
