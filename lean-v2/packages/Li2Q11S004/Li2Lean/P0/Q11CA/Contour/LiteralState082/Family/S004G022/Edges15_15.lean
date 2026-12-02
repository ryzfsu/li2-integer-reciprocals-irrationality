/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S004G022.Coordinates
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
def q11EdgeS004G022082E2U : Rat := ((281855439853229370769 : Rat) / 5813945009834792405000)
def q11EdgeS004G022082E2LogArgument : Rat := ((21421487619348031654762080884324863671651361 : Rat) / 33801956577382884354898591649445684025000000)
def q11EdgeS004G022082E2AtanArgument : Rat := ((281855439853229370769 : Rat) / 4619745136950000000000)
theorem q11EdgeS004G022082E2U_exact : q11EdgeS004G022082X - 2 = q11EdgeS004G022082E2U := by
  have hBridge1 : q11EdgeS004G022082X = N3.frac (11909745459522814180769) (5813945009834792405000) := rfl
  have hBridge2 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt3 : (5813945009834792405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (5813945009834792405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((11909745459522814180769 : Int) * 1 - (2 : Int) * 5813945009834792405000) * (5813945009834792405000 : Int) = (281855439853229370769 : Int) * 5813945009834792405000 * 1 := rfl
  have hBridge7 : (q11EdgeS004G022082X - (2 : Rat)) = N3.frac (281855439853229370769) (5813945009834792405000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS004G022082E2U = N3.frac (281855439853229370769) (5813945009834792405000) := rfl
  have hInt9 : (5813945009834792405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (5813945009834792405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (281855439853229370769 : Int) * 5813945009834792405000 = (281855439853229370769 : Int) * 5813945009834792405000 := rfl
  have hBridge12 : (q11EdgeS004G022082X - (2 : Rat)) = q11EdgeS004G022082E2U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS004G022082E2LogArgument_exact : q11EdgeS004G022082E2U ^ 2 + q11EdgeS004G022082Y ^ 2 = q11EdgeS004G022082E2LogArgument := by
  have hBridge1 : q11EdgeS004G022082E2U = N3.frac (281855439853229370769) (5813945009834792405000) := rfl
  have hInt2 : (5813945009834792405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (5813945009834792405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (33801956577382884354898591649445684025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (281855439853229370769 : Int) * (281855439853229370769 : Int) * (33801956577382884354898591649445684025000000 : Int) = (79442488974857399459580884324863671651361 : Int) * 5813945009834792405000 * 5813945009834792405000 := rfl
  have hBridge6 : (q11EdgeS004G022082E2U * q11EdgeS004G022082E2U) = N3.frac (79442488974857399459580884324863671651361) (33801956577382884354898591649445684025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G022082E2U ^ 2) = (q11EdgeS004G022082E2U * q11EdgeS004G022082E2U) := pow_two q11EdgeS004G022082E2U
  have hBridge8 : (q11EdgeS004G022082E2U ^ 2) = N3.frac (79442488974857399459580884324863671651361) (33801956577382884354898591649445684025000000) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G022082Y = N3.frac (923949027390000000) (1162789001966958481) := rfl
  have hInt10 : (1162789001966958481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1162789001966958481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1352078263095315374195943665977827361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (923949027390000000 : Int) * (923949027390000000 : Int) * (1352078263095315374195943665977827361 : Int) = (853681805214926970212100000000000000 : Int) * 1162789001966958481 * 1162789001966958481 := rfl
  have hBridge14 : (q11EdgeS004G022082Y * q11EdgeS004G022082Y) = N3.frac (853681805214926970212100000000000000) (1352078263095315374195943665977827361) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS004G022082Y ^ 2) = (q11EdgeS004G022082Y * q11EdgeS004G022082Y) := pow_two q11EdgeS004G022082Y
  have hBridge16 : (q11EdgeS004G022082Y ^ 2) = N3.frac (853681805214926970212100000000000000) (1352078263095315374195943665977827361) := hBridge15.trans hBridge14
  have hInt17 : (33801956577382884354898591649445684025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1352078263095315374195943665977827361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (33801956577382884354898591649445684025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((79442488974857399459580884324863671651361 : Int) * 1352078263095315374195943665977827361 + (853681805214926970212100000000000000 : Int) * 33801956577382884354898591649445684025000000) * (33801956577382884354898591649445684025000000 : Int) = (21421487619348031654762080884324863671651361 : Int) * 33801956577382884354898591649445684025000000 * 1352078263095315374195943665977827361 := rfl
  have hBridge21 : ((q11EdgeS004G022082E2U ^ 2) + (q11EdgeS004G022082Y ^ 2)) = N3.frac (21421487619348031654762080884324863671651361) (33801956577382884354898591649445684025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS004G022082E2LogArgument = N3.frac (21421487619348031654762080884324863671651361) (33801956577382884354898591649445684025000000) := rfl
  have hInt23 : (33801956577382884354898591649445684025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (33801956577382884354898591649445684025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (21421487619348031654762080884324863671651361 : Int) * 33801956577382884354898591649445684025000000 = (21421487619348031654762080884324863671651361 : Int) * 33801956577382884354898591649445684025000000 := rfl
  have hBridge26 : ((q11EdgeS004G022082E2U ^ 2) + (q11EdgeS004G022082Y ^ 2)) = q11EdgeS004G022082E2LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS004G022082E2AtanArgument_exact : q11EdgeS004G022082E2U / q11EdgeS004G022082Y = q11EdgeS004G022082E2AtanArgument := by
  have hBridge1 : q11EdgeS004G022082E2U = N3.frac (281855439853229370769) (5813945009834792405000) := rfl
  have hBridge2 : q11EdgeS004G022082Y = N3.frac (923949027390000000) (1162789001966958481) := rfl
  have hInt3 : (5813945009834792405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1162789001966958481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (4619745136950000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (923949027390000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (281855439853229370769 : Int) * 1162789001966958481 * (4619745136950000000000 : Int) = (281855439853229370769 : Int) * 5813945009834792405000 * (923949027390000000 : Int) := rfl
  have hBridge8 : (q11EdgeS004G022082E2U / q11EdgeS004G022082Y) = N3.frac (281855439853229370769) (4619745136950000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS004G022082E2AtanArgument = N3.frac (281855439853229370769) (4619745136950000000000) := rfl
  have hInt10 : (4619745136950000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (4619745136950000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (281855439853229370769 : Int) * 4619745136950000000000 = (281855439853229370769 : Int) * 4619745136950000000000 := rfl
  have hBridge13 : (q11EdgeS004G022082E2U / q11EdgeS004G022082Y) = q11EdgeS004G022082E2AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS004G022082E2LogK : Int := -1
def q11EdgeS004G022082E2LogDown : Rat := ((348399576631 : Rat) / 274877906944)
def q11EdgeS004G022082E2LogUp : Rat := ((1393598306525 : Rat) / 1099511627776)
def q11EdgeS004G022082E2LogY : Rat := ((73521669687 : Rat) / 623277483575)
theorem q11EdgeS004G022082E2LogK_exact : logRed q11EdgeS004G022082E2LogArgument = q11EdgeS004G022082E2LogK := by
  have hBridge1 : q11EdgeS004G022082E2LogArgument = N3.frac (21421487619348031654762080884324863671651361) (33801956577382884354898591649445684025000000) := rfl
  have hInt2 : (33801956577382884354898591649445684025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (-9542345679728616189191037726280668313697759 : Int) * 21421487619348031654762080884324863671651361 + (6047319757064555831730229893719226906774711 : Int) * 33801956577382884354898591649445684025000000 = 1 := rfl
  have hBridge4 : q11EdgeS004G022082E2LogArgument.num = (21421487619348031654762080884324863671651361 : Int) ∧ q11EdgeS004G022082E2LogArgument.den = (33801956577382884354898591649445684025000000 : Nat) := N3.canonical hInt2 (-9542345679728616189191037726280668313697759) (6047319757064555831730229893719226906774711) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 143 ≤ 21421487619348031654762080884324863671651361 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (21421487619348031654762080884324863671651361 : Nat) < 2 ^ (143 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 21421487619348031654762080884324863671651361 = 143 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 144 ≤ 33801956577382884354898591649445684025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (33801956577382884354898591649445684025000000 : Nat) < 2 ^ (144 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 33801956577382884354898591649445684025000000 = 144 := N3.log2 hInt8 hInt9
  have hInt11 : (-1 : Int) < 0 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt12 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge13 : ((2 : Rat) ^ 1) = 2 := by exact_mod_cast hInt12
  have hBridge14 : ((1 : Rat) / 2) = N3.frac (1) (2) := by simp only [N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge15 : pow2z (-1 : Int) = ((1 : Rat) / 2) := by rw [root129_pow2z_neg _ hInt11]; change 1 / (2 : Rat) ^ 1 = ((1 : Rat) / 2); rw [hBridge13]
  have hBridge16 : pow2z (-1 : Int) = ((1 : Rat) / 2) := hBridge15
  have hBridge17 : pow2z (-1 : Int) = N3.frac (1) (2) := hBridge16.trans hBridge14
  have hInt18 : (33801956577382884354898591649445684025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (16900978288691442177449295824722842012500000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (21421487619348031654762080884324863671651361 : Int) * 2 * (16900978288691442177449295824722842012500000 : Int) = (21421487619348031654762080884324863671651361 : Int) * 33801956577382884354898591649445684025000000 * (1 : Int) := rfl
  have hBridge23 : (q11EdgeS004G022082E2LogArgument / pow2z (-1 : Int)) = N3.frac (21421487619348031654762080884324863671651361) (16900978288691442177449295824722842012500000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge17).trans (N3.div hInt18 hInt21 hInt19 hInt20 hInt22)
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
  have hInt40 : 0 < (16900978288691442177449295824722842012500000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 16900978288691442177449295824722842012499999 rfl
  have hInt41 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt42 : (21421487619348031654762080884324863671651361 : Int) * 3 ≤ (4 : Int) * 16900978288691442177449295824722842012500000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3339450296721673745510940645916777035045917 rfl
  have hBridge43 : (q11EdgeS004G022082E2LogArgument / pow2z (-1 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge23, hBridge31] using N3.le hInt40 hInt41 hInt42
  have hInt44 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt45 : 0 < (16900978288691442177449295824722842012500000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 16900978288691442177449295824722842012499999 rfl
  have hInt46 : (2 : Int) * 16900978288691442177449295824722842012500000 ≤ (21421487619348031654762080884324863671651361 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 30462506280661210609387651003528906989954083 rfl
  have hBridge47 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS004G022082E2LogArgument / pow2z (-1 : Int)) := by simpa only [hBridge39, hBridge23] using N3.le hInt44 hInt45 hInt46
  have hInt48 : (143 : Int) - 144 = -1 := rfl
  have he : (Nat.log2 q11EdgeS004G022082E2LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS004G022082E2LogArgument.den : Int) = -1 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 21421487619348031654762080884324863671651361 : Int) - (Nat.log2 33801956577382884354898591649445684025000000 : Int)) = -1
    rw [hBridge7, hBridge10]
    exact hInt48
  exact root129_logRed_middle q11EdgeS004G022082E2LogArgument (-1) he hBridge43 hBridge47
theorem q11EdgeS004G022082E2LogDown_exact : rdn (q11EdgeS004G022082E2LogArgument / pow2z q11EdgeS004G022082E2LogK) = q11EdgeS004G022082E2LogDown := by
  have hInt1 : (-1 : Int) < 0 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt2 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge3 : ((2 : Rat) ^ 1) = 2 := by exact_mod_cast hInt2
  have hBridge4 : ((1 : Rat) / 2) = N3.frac (1) (2) := by simp only [N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : pow2z (-1 : Int) = ((1 : Rat) / 2) := by rw [root129_pow2z_neg _ hInt1]; change 1 / (2 : Rat) ^ 1 = ((1 : Rat) / 2); rw [hBridge3]
  have hBridge6 : pow2z (-1 : Int) = ((1 : Rat) / 2) := hBridge5
  have hBridge7 : pow2z (-1 : Int) = N3.frac (1) (2) := hBridge6.trans hBridge4
  have hBridge8 : pow2z q11EdgeS004G022082E2LogK = pow2z (-1 : Int) := by simp only [q11EdgeS004G022082E2LogK]
  have hBridge9 : pow2z q11EdgeS004G022082E2LogK = N3.frac (1) (2) := hBridge8.trans hBridge7
  have hBridge10 : q11EdgeS004G022082E2LogArgument = N3.frac (21421487619348031654762080884324863671651361) (33801956577382884354898591649445684025000000) := rfl
  have hInt11 : (33801956577382884354898591649445684025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (16900978288691442177449295824722842012500000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (21421487619348031654762080884324863671651361 : Int) * 2 * (16900978288691442177449295824722842012500000 : Int) = (21421487619348031654762080884324863671651361 : Int) * 33801956577382884354898591649445684025000000 * (1 : Int) := rfl
  have hBridge16 : (q11EdgeS004G022082E2LogArgument / pow2z q11EdgeS004G022082E2LogK) = N3.frac (21421487619348031654762080884324863671651361) (16900978288691442177449295824722842012500000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge9).trans (N3.div hInt11 hInt14 hInt12 hInt13 hInt15)
  have hInt17 : 0 < (16900978288691442177449295824722842012500000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt18 : (1393598306524 : Int) * 16900978288691442177449295824722842012500000 ≤ (21421487619348031654762080884324863671651361 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 13499958124424651914947858126275879525803136 rfl
  have hInt19 : (21421487619348031654762080884324863671651361 : Int) * 1099511627776 < ((1393598306524 : Int)+1) * 16900978288691442177449295824722842012500000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3401020164266790262501437698446962486696863 rfl
  have hBridge20 : (rdn (q11EdgeS004G022082E2LogArgument / pow2z q11EdgeS004G022082E2LogK)) = N3.frac (1393598306524) 1099511627776 := root129_rdn_cert (1393598306524 : Int) hInt17 hBridge16 hInt18 hInt19
  have hBridge21 : q11EdgeS004G022082E2LogDown = N3.frac (348399576631) (274877906944) := rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1393598306524 : Int) * 274877906944 = (348399576631 : Int) * 1099511627776 := rfl
  have hBridge25 : (rdn (q11EdgeS004G022082E2LogArgument / pow2z q11EdgeS004G022082E2LogK)) = q11EdgeS004G022082E2LogDown := by simpa only [hBridge20, hBridge21] using N3.eq hInt22 hInt23 hInt24
  exact hBridge25
theorem q11EdgeS004G022082E2LogUp_exact : rup (q11EdgeS004G022082E2LogArgument / pow2z q11EdgeS004G022082E2LogK) = q11EdgeS004G022082E2LogUp := by
  have hBridge1 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge2 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) * 1 * (2 : Int) = (1 : Int) * 1 * (2 : Int) := rfl
  have hBridge8 : ((1 : Rat) / (2 : Rat)) = N3.frac (1) (2) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hInt9 : (-1 : Int) < 0 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : (-(-1 : Int)).toNat = 1 := by decide +kernel
  have hInt11 : (2 : Nat) ^ 1 = 2 := rfl
  have hBridge12 : (2 : Rat) ^ 1 = 2 := by exact_mod_cast hInt11
  have hBridge13 : pow2z (-1 : Int) = ((1 : Rat) / (2 : Rat)) := by rw [root129_pow2z_neg _ hInt9, hInt10, hBridge12]
  have hBridge14 : pow2z (-1 : Int) = N3.frac (1) (2) := hBridge13.trans hBridge8
  have hBridge15 : pow2z q11EdgeS004G022082E2LogK = pow2z (-1 : Int) := by simp only [q11EdgeS004G022082E2LogK]
  have hBridge16 : pow2z q11EdgeS004G022082E2LogK = N3.frac (1) (2) := hBridge15.trans hBridge14
  have hBridge17 : q11EdgeS004G022082E2LogArgument = N3.frac (21421487619348031654762080884324863671651361) (33801956577382884354898591649445684025000000) := rfl
  have hInt18 : (33801956577382884354898591649445684025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (16900978288691442177449295824722842012500000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (21421487619348031654762080884324863671651361 : Int) * 2 * (16900978288691442177449295824722842012500000 : Int) = (21421487619348031654762080884324863671651361 : Int) * 33801956577382884354898591649445684025000000 * (1 : Int) := rfl
  have hBridge23 : (q11EdgeS004G022082E2LogArgument / pow2z q11EdgeS004G022082E2LogK) = N3.frac (21421487619348031654762080884324863671651361) (16900978288691442177449295824722842012500000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge17 hBridge16).trans (N3.div hInt18 hInt21 hInt19 hInt20 hInt22)
  have hInt24 : 0 < (16900978288691442177449295824722842012500000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt25 : ((1393598306525 : Int)-1) * 16900978288691442177449295824722842012500000 < (21421487619348031654762080884324863671651361 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 13499958124424651914947858126275879525803135 rfl
  have hInt26 : (21421487619348031654762080884324863671651361 : Int) * 1099511627776 ≤ (1393598306525 : Int) * 16900978288691442177449295824722842012500000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3401020164266790262501437698446962486696864 rfl
  have hBridge27 : (rup (q11EdgeS004G022082E2LogArgument / pow2z q11EdgeS004G022082E2LogK)) = N3.frac (1393598306525) 1099511627776 := root129_rup_cert (1393598306525 : Int) hInt24 hBridge23 hInt25 hInt26
  have hBridge28 : q11EdgeS004G022082E2LogUp = N3.frac (1393598306525) (1099511627776) := rfl
  have hInt29 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1393598306525 : Int) * 1099511627776 = (1393598306525 : Int) * 1099511627776 := rfl
  have hBridge32 : (rup (q11EdgeS004G022082E2LogArgument / pow2z q11EdgeS004G022082E2LogK)) = q11EdgeS004G022082E2LogUp := by simpa only [hBridge27, hBridge28] using N3.eq hInt29 hInt30 hInt31
  exact hBridge32
theorem q11EdgeS004G022082E2LogY_exact : logCoordinate q11EdgeS004G022082E2LogDown = q11EdgeS004G022082E2LogY := by
  have hBridge1 : q11EdgeS004G022082E2LogDown = N3.frac (348399576631) (274877906944) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((348399576631 : Int) * 1 - (1 : Int) * 274877906944) * (274877906944 : Int) = (73521669687 : Int) * 274877906944 * 1 := rfl
  have hBridge7 : (q11EdgeS004G022082E2LogDown - (1 : Rat)) = N3.frac (73521669687) (274877906944) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((348399576631 : Int) * 1 + (1 : Int) * 274877906944) * (274877906944 : Int) = (623277483575 : Int) * 274877906944 * 1 := rfl
  have hBridge13 : (q11EdgeS004G022082E2LogDown + (1 : Rat)) = N3.frac (623277483575) (274877906944) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (623277483575 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (623277483575 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (73521669687 : Int) * 274877906944 * (623277483575 : Int) = (73521669687 : Int) * 274877906944 * (623277483575 : Int) := rfl
  have hBridge19 : ((q11EdgeS004G022082E2LogDown - (1 : Rat)) / (q11EdgeS004G022082E2LogDown + (1 : Rat))) = N3.frac (73521669687) (623277483575) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS004G022082E2LogDown = ((q11EdgeS004G022082E2LogDown - (1 : Rat)) / (q11EdgeS004G022082E2LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS004G022082E2LogDown = N3.frac (73521669687) (623277483575) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS004G022082E2LogY = N3.frac (73521669687) (623277483575) := rfl
  have hInt23 : (623277483575 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (623277483575 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (73521669687 : Int) * 623277483575 = (73521669687 : Int) * 623277483575 := rfl
  have hBridge26 : logCoordinate q11EdgeS004G022082E2LogDown = q11EdgeS004G022082E2LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS004G022082E2LogH0 : Rat := ((684434174157288498624151333813585846861122959635038190793612851125613274671616323955143659597680289821566038718643199068 : Rat) / 681247786808001394387502991357601260966759055192414460715852589858124547617357585089767684820355129562394428253173828125)
def q11EdgeS004G022082E2LogH1 : Rat := ((1768434997790588644974980447704154294368843064438170641281261206159313575871476223341990614576941 : Rat) / 5260941629026118301037751189760706902599894007648207078485562864448127563878118650914154052734375)
def q11EdgeS004G022082E2LogH2 : Rat := ((911908453618426565792667533779677076538198813282068767327579345996645088 : Rat) / 4514184993409656450715326673226331884354628804478502520022714495361328125)
def q11EdgeS004G022082E2LogH3 : Rat := ((1678209691420349233142418996562388166627468984727 : Rat) / 11620276896227718680513492791661069624124405078125)
def q11EdgeS004G022082E2LogH4 : Rat := ((4321871960069507354688596 : Rat) / 38459007331626855083281875)
def q11EdgeS004G022082E2LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS004G022082E2LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS004G022082E2LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS004G022082E2LogP1 : Rat := ((5405435913564334677969 : Rat) / 388474821531584394780625)
def q11EdgeS004G022082E2LogP2 : Rat := ((29218737415651093439808318630152374933964961 : Rat) / 150912686963996346500175231060533371741875390625)
def q11EdgeS004G022082E2LogP3 : Rat := ((157940012575566375527380820476389568109529587394804056906264644209 : Rat) / 58625779135190343515783463288653660835774400058162370389905383056640625)
def q11EdgeS004G022082E2LogP4 : Rat := ((853734616164769138726200662641510917903381057326828330621742771607547686225376375731521 : Rat) / 22774639086693152818345243245717345898700839859948948391712393352589296813325188964996337890625)
def q11EdgeS004G022082E2LogP5 : Rat := ((4614807754870105477509016949633100498031202104144951782371436390241162073547403813276754093667941250337560849 : Rat) / 8847373854649368758279259628020795596970896820680707282024059608547072046978669936230749153511105578732395172119140625)
def q11EdgeS004G022082E2LogP6 : Rat := ((24945047572370064846458718866947587658161004110565740480040519133406277329637397893223023210403995159472474873535828751265357235681 : Rat) / 3436981979208119422057237641145981352872704378560782844481179852773677825983546440784875597756093913115511210690333713108158171176910400390625)
theorem q11EdgeS004G022082E2LogH6_exact : hsum (q11EdgeS004G022082E2LogY ^ 2) 6 0 = q11EdgeS004G022082E2LogH6 := by
  have hBridge1 : q11EdgeS004G022082E2LogY = N3.frac (73521669687) (623277483575) := rfl
  have hInt2 : (623277483575 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (623277483575 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (388474821531584394780625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (73521669687 : Int) * (73521669687 : Int) * (388474821531584394780625 : Int) = (5405435913564334677969 : Int) * 623277483575 * 623277483575 := rfl
  have hBridge6 : (q11EdgeS004G022082E2LogY * q11EdgeS004G022082E2LogY) = N3.frac (5405435913564334677969) (388474821531584394780625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G022082E2LogY ^ 2) = (q11EdgeS004G022082E2LogY * q11EdgeS004G022082E2LogY) := pow_two q11EdgeS004G022082E2LogY
  have hBridge8 : (q11EdgeS004G022082E2LogY ^ 2) = N3.frac (5405435913564334677969) (388474821531584394780625) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G022082E2LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS004G022082E2LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS004G022082E2LogH5_exact : hsum (q11EdgeS004G022082E2LogY ^ 2) 5 1 = q11EdgeS004G022082E2LogH5 := by
  have hBridge1 : q11EdgeS004G022082E2LogY = N3.frac (73521669687) (623277483575) := rfl
  have hInt2 : (623277483575 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (623277483575 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (388474821531584394780625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (73521669687 : Int) * (73521669687 : Int) * (388474821531584394780625 : Int) = (5405435913564334677969 : Int) * 623277483575 * 623277483575 := rfl
  have hBridge6 : (q11EdgeS004G022082E2LogY * q11EdgeS004G022082E2LogY) = N3.frac (5405435913564334677969) (388474821531584394780625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G022082E2LogY ^ 2) = (q11EdgeS004G022082E2LogY * q11EdgeS004G022082E2LogY) := pow_two q11EdgeS004G022082E2LogY
  have hBridge8 : (q11EdgeS004G022082E2LogY ^ 2) = N3.frac (5405435913564334677969) (388474821531584394780625) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G022082E2LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G022082E2LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (388474821531584394780625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (5405435913564334677969 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 388474821531584394780625 * 1 := rfl
  have hBridge23 : ((q11EdgeS004G022082E2LogY ^ 2) * q11EdgeS004G022082E2LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS004G022082E2LogY ^ 2) * q11EdgeS004G022082E2LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS004G022082E2LogY ^ 2) * q11EdgeS004G022082E2LogH6)) = q11EdgeS004G022082E2LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G022082E2LogY ^ 2) 5 0 q11EdgeS004G022082E2LogH6 q11EdgeS004G022082E2LogH5 q11EdgeS004G022082E2LogH6_exact hBridge32
theorem q11EdgeS004G022082E2LogH4_exact : hsum (q11EdgeS004G022082E2LogY ^ 2) 4 2 = q11EdgeS004G022082E2LogH4 := by
  have hBridge1 : q11EdgeS004G022082E2LogY = N3.frac (73521669687) (623277483575) := rfl
  have hInt2 : (623277483575 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (623277483575 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (388474821531584394780625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (73521669687 : Int) * (73521669687 : Int) * (388474821531584394780625 : Int) = (5405435913564334677969 : Int) * 623277483575 * 623277483575 := rfl
  have hBridge6 : (q11EdgeS004G022082E2LogY * q11EdgeS004G022082E2LogY) = N3.frac (5405435913564334677969) (388474821531584394780625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G022082E2LogY ^ 2) = (q11EdgeS004G022082E2LogY * q11EdgeS004G022082E2LogY) := pow_two q11EdgeS004G022082E2LogY
  have hBridge8 : (q11EdgeS004G022082E2LogY ^ 2) = N3.frac (5405435913564334677969) (388474821531584394780625) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G022082E2LogH4 = N3.frac (4321871960069507354688596) (38459007331626855083281875) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G022082E2LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (388474821531584394780625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (4273223036847428342586875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (5405435913564334677969 : Int) * (1 : Int) * (4273223036847428342586875 : Int) = (5405435913564334677969 : Int) * 388474821531584394780625 * 11 := rfl
  have hBridge23 : ((q11EdgeS004G022082E2LogY ^ 2) * q11EdgeS004G022082E2LogH5) = N3.frac (5405435913564334677969) (4273223036847428342586875) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (4273223036847428342586875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (38459007331626855083281875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 4273223036847428342586875 + (5405435913564334677969 : Int) * 9) * (38459007331626855083281875 : Int) = (4321871960069507354688596 : Int) * 9 * 4273223036847428342586875 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS004G022082E2LogY ^ 2) * q11EdgeS004G022082E2LogH5)) = N3.frac (4321871960069507354688596) (38459007331626855083281875) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (38459007331626855083281875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (38459007331626855083281875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (4321871960069507354688596 : Int) * 38459007331626855083281875 = (4321871960069507354688596 : Int) * 38459007331626855083281875 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS004G022082E2LogY ^ 2) * q11EdgeS004G022082E2LogH5)) = q11EdgeS004G022082E2LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G022082E2LogY ^ 2) 4 1 q11EdgeS004G022082E2LogH5 q11EdgeS004G022082E2LogH4 q11EdgeS004G022082E2LogH5_exact hBridge32
theorem q11EdgeS004G022082E2LogH3_exact : hsum (q11EdgeS004G022082E2LogY ^ 2) 3 3 = q11EdgeS004G022082E2LogH3 := by
  have hBridge1 : q11EdgeS004G022082E2LogY = N3.frac (73521669687) (623277483575) := rfl
  have hInt2 : (623277483575 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (623277483575 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (388474821531584394780625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (73521669687 : Int) * (73521669687 : Int) * (388474821531584394780625 : Int) = (5405435913564334677969 : Int) * 623277483575 * 623277483575 := rfl
  have hBridge6 : (q11EdgeS004G022082E2LogY * q11EdgeS004G022082E2LogY) = N3.frac (5405435913564334677969) (388474821531584394780625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G022082E2LogY ^ 2) = (q11EdgeS004G022082E2LogY * q11EdgeS004G022082E2LogY) := pow_two q11EdgeS004G022082E2LogY
  have hBridge8 : (q11EdgeS004G022082E2LogY ^ 2) = N3.frac (5405435913564334677969) (388474821531584394780625) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G022082E2LogH3 = N3.frac (1678209691420349233142418996562388166627468984727) (11620276896227718680513492791661069624124405078125) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G022082E2LogH4 = N3.frac (4321871960069507354688596) (38459007331626855083281875) := rfl
  have hInt19 : (388474821531584394780625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (38459007331626855083281875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1660039556603959811501927541665867089160629296875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (5405435913564334677969 : Int) * (4321871960069507354688596 : Int) * (1660039556603959811501927541665867089160629296875 : Int) = (2595733545198488805784493556645868209548526836 : Int) * 388474821531584394780625 * 38459007331626855083281875 := rfl
  have hBridge23 : ((q11EdgeS004G022082E2LogY ^ 2) * q11EdgeS004G022082E2LogH4) = N3.frac (2595733545198488805784493556645868209548526836) (1660039556603959811501927541665867089160629296875) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1660039556603959811501927541665867089160629296875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11620276896227718680513492791661069624124405078125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1660039556603959811501927541665867089160629296875 + (2595733545198488805784493556645868209548526836 : Int) * 7) * (11620276896227718680513492791661069624124405078125 : Int) = (1678209691420349233142418996562388166627468984727 : Int) * 7 * 1660039556603959811501927541665867089160629296875 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS004G022082E2LogY ^ 2) * q11EdgeS004G022082E2LogH4)) = N3.frac (1678209691420349233142418996562388166627468984727) (11620276896227718680513492791661069624124405078125) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11620276896227718680513492791661069624124405078125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11620276896227718680513492791661069624124405078125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1678209691420349233142418996562388166627468984727 : Int) * 11620276896227718680513492791661069624124405078125 = (1678209691420349233142418996562388166627468984727 : Int) * 11620276896227718680513492791661069624124405078125 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS004G022082E2LogY ^ 2) * q11EdgeS004G022082E2LogH4)) = q11EdgeS004G022082E2LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G022082E2LogY ^ 2) 3 2 q11EdgeS004G022082E2LogH4 q11EdgeS004G022082E2LogH3 q11EdgeS004G022082E2LogH4_exact hBridge32
theorem q11EdgeS004G022082E2LogH2_exact : hsum (q11EdgeS004G022082E2LogY ^ 2) 2 4 = q11EdgeS004G022082E2LogH2 := by
  have hBridge1 : q11EdgeS004G022082E2LogY = N3.frac (73521669687) (623277483575) := rfl
  have hInt2 : (623277483575 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (623277483575 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (388474821531584394780625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (73521669687 : Int) * (73521669687 : Int) * (388474821531584394780625 : Int) = (5405435913564334677969 : Int) * 623277483575 * 623277483575 := rfl
  have hBridge6 : (q11EdgeS004G022082E2LogY * q11EdgeS004G022082E2LogY) = N3.frac (5405435913564334677969) (388474821531584394780625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G022082E2LogY ^ 2) = (q11EdgeS004G022082E2LogY * q11EdgeS004G022082E2LogY) := pow_two q11EdgeS004G022082E2LogY
  have hBridge8 : (q11EdgeS004G022082E2LogY ^ 2) = N3.frac (5405435913564334677969) (388474821531584394780625) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G022082E2LogH2 = N3.frac (911908453618426565792667533779677076538198813282068767327579345996645088) (4514184993409656450715326673226331884354628804478502520022714495361328125) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G022082E2LogH3 = N3.frac (1678209691420349233142418996562388166627468984727) (11620276896227718680513492791661069624124405078125) := rfl
  have hInt19 : (388474821531584394780625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11620276896227718680513492791661069624124405078125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (4514184993409656450715326673226331884354628804478502520022714495361328125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (5405435913564334677969 : Int) * (1678209691420349233142418996562388166627468984727 : Int) * (4514184993409656450715326673226331884354628804478502520022714495361328125 : Int) = (9071454936495275649602199134410699667273052386368263323036446924379463 : Int) * 388474821531584394780625 * 11620276896227718680513492791661069624124405078125 := rfl
  have hBridge23 : ((q11EdgeS004G022082E2LogY ^ 2) * q11EdgeS004G022082E2LogH3) = N3.frac (9071454936495275649602199134410699667273052386368263323036446924379463) (4514184993409656450715326673226331884354628804478502520022714495361328125) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (4514184993409656450715326673226331884354628804478502520022714495361328125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (4514184993409656450715326673226331884354628804478502520022714495361328125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 4514184993409656450715326673226331884354628804478502520022714495361328125 + (9071454936495275649602199134410699667273052386368263323036446924379463 : Int) * 5) * (4514184993409656450715326673226331884354628804478502520022714495361328125 : Int) = (911908453618426565792667533779677076538198813282068767327579345996645088 : Int) * 5 * 4514184993409656450715326673226331884354628804478502520022714495361328125 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS004G022082E2LogY ^ 2) * q11EdgeS004G022082E2LogH3)) = N3.frac (911908453618426565792667533779677076538198813282068767327579345996645088) (4514184993409656450715326673226331884354628804478502520022714495361328125) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (4514184993409656450715326673226331884354628804478502520022714495361328125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (4514184993409656450715326673226331884354628804478502520022714495361328125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (911908453618426565792667533779677076538198813282068767327579345996645088 : Int) * 4514184993409656450715326673226331884354628804478502520022714495361328125 = (911908453618426565792667533779677076538198813282068767327579345996645088 : Int) * 4514184993409656450715326673226331884354628804478502520022714495361328125 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS004G022082E2LogY ^ 2) * q11EdgeS004G022082E2LogH3)) = q11EdgeS004G022082E2LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G022082E2LogY ^ 2) 2 3 q11EdgeS004G022082E2LogH3 q11EdgeS004G022082E2LogH2 q11EdgeS004G022082E2LogH3_exact hBridge32
theorem q11EdgeS004G022082E2LogH1_exact : hsum (q11EdgeS004G022082E2LogY ^ 2) 1 5 = q11EdgeS004G022082E2LogH1 := by
  have hBridge1 : q11EdgeS004G022082E2LogY = N3.frac (73521669687) (623277483575) := rfl
  have hInt2 : (623277483575 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (623277483575 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (388474821531584394780625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (73521669687 : Int) * (73521669687 : Int) * (388474821531584394780625 : Int) = (5405435913564334677969 : Int) * 623277483575 * 623277483575 := rfl
  have hBridge6 : (q11EdgeS004G022082E2LogY * q11EdgeS004G022082E2LogY) = N3.frac (5405435913564334677969) (388474821531584394780625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G022082E2LogY ^ 2) = (q11EdgeS004G022082E2LogY * q11EdgeS004G022082E2LogY) := pow_two q11EdgeS004G022082E2LogY
  have hBridge8 : (q11EdgeS004G022082E2LogY ^ 2) = N3.frac (5405435913564334677969) (388474821531584394780625) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G022082E2LogH1 = N3.frac (1768434997790588644974980447704154294368843064438170641281261206159313575871476223341990614576941) (5260941629026118301037751189760706902599894007648207078485562864448127563878118650914154052734375) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G022082E2LogH2 = N3.frac (911908453618426565792667533779677076538198813282068767327579345996645088) (4514184993409656450715326673226331884354628804478502520022714495361328125) := rfl
  have hInt19 : (388474821531584394780625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (4514184993409656450715326673226331884354628804478502520022714495361328125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1753647209675372767012583729920235634199964669216069026161854288149375854626039550304718017578125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (5405435913564334677969 : Int) * (911908453618426565792667533779677076538198813282068767327579345996645088 : Int) * (1753647209675372767012583729920235634199964669216069026161854288149375854626039550304718017578125 : Int) = (4929262705071959320798905927972886722959465074033871706468972669979240415145557679090865666272 : Int) * 388474821531584394780625 * 4514184993409656450715326673226331884354628804478502520022714495361328125 := rfl
  have hBridge23 : ((q11EdgeS004G022082E2LogY ^ 2) * q11EdgeS004G022082E2LogH2) = N3.frac (4929262705071959320798905927972886722959465074033871706468972669979240415145557679090865666272) (1753647209675372767012583729920235634199964669216069026161854288149375854626039550304718017578125) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1753647209675372767012583729920235634199964669216069026161854288149375854626039550304718017578125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (5260941629026118301037751189760706902599894007648207078485562864448127563878118650914154052734375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1753647209675372767012583729920235634199964669216069026161854288149375854626039550304718017578125 + (4929262705071959320798905927972886722959465074033871706468972669979240415145557679090865666272 : Int) * 3) * (5260941629026118301037751189760706902599894007648207078485562864448127563878118650914154052734375 : Int) = (1768434997790588644974980447704154294368843064438170641281261206159313575871476223341990614576941 : Int) * 3 * 1753647209675372767012583729920235634199964669216069026161854288149375854626039550304718017578125 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS004G022082E2LogY ^ 2) * q11EdgeS004G022082E2LogH2)) = N3.frac (1768434997790588644974980447704154294368843064438170641281261206159313575871476223341990614576941) (5260941629026118301037751189760706902599894007648207078485562864448127563878118650914154052734375) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (5260941629026118301037751189760706902599894007648207078485562864448127563878118650914154052734375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (5260941629026118301037751189760706902599894007648207078485562864448127563878118650914154052734375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1768434997790588644974980447704154294368843064438170641281261206159313575871476223341990614576941 : Int) * 5260941629026118301037751189760706902599894007648207078485562864448127563878118650914154052734375 = (1768434997790588644974980447704154294368843064438170641281261206159313575871476223341990614576941 : Int) * 5260941629026118301037751189760706902599894007648207078485562864448127563878118650914154052734375 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS004G022082E2LogY ^ 2) * q11EdgeS004G022082E2LogH2)) = q11EdgeS004G022082E2LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G022082E2LogY ^ 2) 1 4 q11EdgeS004G022082E2LogH2 q11EdgeS004G022082E2LogH1 q11EdgeS004G022082E2LogH2_exact hBridge32
theorem q11EdgeS004G022082E2LogH0_exact : hsum (q11EdgeS004G022082E2LogY ^ 2) 0 6 = q11EdgeS004G022082E2LogH0 := by
  have hBridge1 : q11EdgeS004G022082E2LogY = N3.frac (73521669687) (623277483575) := rfl
  have hInt2 : (623277483575 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (623277483575 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (388474821531584394780625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (73521669687 : Int) * (73521669687 : Int) * (388474821531584394780625 : Int) = (5405435913564334677969 : Int) * 623277483575 * 623277483575 := rfl
  have hBridge6 : (q11EdgeS004G022082E2LogY * q11EdgeS004G022082E2LogY) = N3.frac (5405435913564334677969) (388474821531584394780625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G022082E2LogY ^ 2) = (q11EdgeS004G022082E2LogY * q11EdgeS004G022082E2LogY) := pow_two q11EdgeS004G022082E2LogY
  have hBridge8 : (q11EdgeS004G022082E2LogY ^ 2) = N3.frac (5405435913564334677969) (388474821531584394780625) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G022082E2LogH0 = N3.frac (684434174157288498624151333813585846861122959635038190793612851125613274671616323955143659597680289821566038718643199068) (681247786808001394387502991357601260966759055192414460715852589858124547617357585089767684820355129562394428253173828125) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G022082E2LogH1 = N3.frac (1768434997790588644974980447704154294368843064438170641281261206159313575871476223341990614576941) (5260941629026118301037751189760706902599894007648207078485562864448127563878118650914154052734375) := rfl
  have hInt19 : (388474821531584394780625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (5260941629026118301037751189760706902599894007648207078485562864448127563878118650914154052734375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (681247786808001394387502991357601260966759055192414460715852589858124547617357585089767684820355129562394428253173828125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (5405435913564334677969 : Int) * (1768434997790588644974980447704154294368843064438170641281261206159313575871476223341990614576941 : Int) * (681247786808001394387502991357601260966759055192414460715852589858124547617357585089767684820355129562394428253173828125 : Int) = (3186387349287104236648342455984585894363904442623730077760261267488727054258738865375974777325160259171610465469370943 : Int) * 388474821531584394780625 * 5260941629026118301037751189760706902599894007648207078485562864448127563878118650914154052734375 := rfl
  have hBridge23 : ((q11EdgeS004G022082E2LogY ^ 2) * q11EdgeS004G022082E2LogH1) = N3.frac (3186387349287104236648342455984585894363904442623730077760261267488727054258738865375974777325160259171610465469370943) (681247786808001394387502991357601260966759055192414460715852589858124547617357585089767684820355129562394428253173828125) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (681247786808001394387502991357601260966759055192414460715852589858124547617357585089767684820355129562394428253173828125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (681247786808001394387502991357601260966759055192414460715852589858124547617357585089767684820355129562394428253173828125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 681247786808001394387502991357601260966759055192414460715852589858124547617357585089767684820355129562394428253173828125 + (3186387349287104236648342455984585894363904442623730077760261267488727054258738865375974777325160259171610465469370943 : Int) * 1) * (681247786808001394387502991357601260966759055192414460715852589858124547617357585089767684820355129562394428253173828125 : Int) = (684434174157288498624151333813585846861122959635038190793612851125613274671616323955143659597680289821566038718643199068 : Int) * 1 * 681247786808001394387502991357601260966759055192414460715852589858124547617357585089767684820355129562394428253173828125 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS004G022082E2LogY ^ 2) * q11EdgeS004G022082E2LogH1)) = N3.frac (684434174157288498624151333813585846861122959635038190793612851125613274671616323955143659597680289821566038718643199068) (681247786808001394387502991357601260966759055192414460715852589858124547617357585089767684820355129562394428253173828125) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (681247786808001394387502991357601260966759055192414460715852589858124547617357585089767684820355129562394428253173828125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (681247786808001394387502991357601260966759055192414460715852589858124547617357585089767684820355129562394428253173828125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (684434174157288498624151333813585846861122959635038190793612851125613274671616323955143659597680289821566038718643199068 : Int) * 681247786808001394387502991357601260966759055192414460715852589858124547617357585089767684820355129562394428253173828125 = (684434174157288498624151333813585846861122959635038190793612851125613274671616323955143659597680289821566038718643199068 : Int) * 681247786808001394387502991357601260966759055192414460715852589858124547617357585089767684820355129562394428253173828125 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS004G022082E2LogY ^ 2) * q11EdgeS004G022082E2LogH1)) = q11EdgeS004G022082E2LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G022082E2LogY ^ 2) 0 5 q11EdgeS004G022082E2LogH1 q11EdgeS004G022082E2LogH0 q11EdgeS004G022082E2LogH1_exact hBridge32
theorem q11EdgeS004G022082E2LogP0_exact : (q11EdgeS004G022082E2LogY ^ 2) ^ (0 : Nat) = q11EdgeS004G022082E2LogP0 := by
  have hBridge1 : q11EdgeS004G022082E2LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS004G022082E2LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS004G022082E2LogP1_exact : (q11EdgeS004G022082E2LogY ^ 2) ^ (1 : Nat) = q11EdgeS004G022082E2LogP1 := by
  have hBridge1 : q11EdgeS004G022082E2LogP1 = N3.frac (5405435913564334677969) (388474821531584394780625) := rfl
  have hBridge2 : q11EdgeS004G022082E2LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS004G022082E2LogY = N3.frac (73521669687) (623277483575) := rfl
  have hInt4 : (623277483575 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (623277483575 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (388474821531584394780625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (73521669687 : Int) * (73521669687 : Int) * (388474821531584394780625 : Int) = (5405435913564334677969 : Int) * 623277483575 * 623277483575 := rfl
  have hBridge8 : (q11EdgeS004G022082E2LogY * q11EdgeS004G022082E2LogY) = N3.frac (5405435913564334677969) (388474821531584394780625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G022082E2LogY ^ 2) = (q11EdgeS004G022082E2LogY * q11EdgeS004G022082E2LogY) := pow_two q11EdgeS004G022082E2LogY
  have hBridge10 : (q11EdgeS004G022082E2LogY ^ 2) = N3.frac (5405435913564334677969) (388474821531584394780625) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (388474821531584394780625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (388474821531584394780625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (5405435913564334677969 : Int) * (388474821531584394780625 : Int) = (5405435913564334677969 : Int) * 1 * 388474821531584394780625 := rfl
  have hBridge15 : (q11EdgeS004G022082E2LogP0 * (q11EdgeS004G022082E2LogY ^ 2)) = N3.frac (5405435913564334677969) (388474821531584394780625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (388474821531584394780625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (388474821531584394780625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (5405435913564334677969 : Int) * 388474821531584394780625 = (5405435913564334677969 : Int) * 388474821531584394780625 := rfl
  have hBridge19 : (q11EdgeS004G022082E2LogP0 * (q11EdgeS004G022082E2LogY ^ 2)) = q11EdgeS004G022082E2LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G022082E2LogY ^ 2) 0 q11EdgeS004G022082E2LogP0 q11EdgeS004G022082E2LogP1 q11EdgeS004G022082E2LogP0_exact hBridge19
theorem q11EdgeS004G022082E2LogP2_exact : (q11EdgeS004G022082E2LogY ^ 2) ^ (2 : Nat) = q11EdgeS004G022082E2LogP2 := by
  have hBridge1 : q11EdgeS004G022082E2LogP2 = N3.frac (29218737415651093439808318630152374933964961) (150912686963996346500175231060533371741875390625) := rfl
  have hBridge2 : q11EdgeS004G022082E2LogP1 = N3.frac (5405435913564334677969) (388474821531584394780625) := rfl
  have hBridge3 : q11EdgeS004G022082E2LogY = N3.frac (73521669687) (623277483575) := rfl
  have hInt4 : (623277483575 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (623277483575 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (388474821531584394780625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (73521669687 : Int) * (73521669687 : Int) * (388474821531584394780625 : Int) = (5405435913564334677969 : Int) * 623277483575 * 623277483575 := rfl
  have hBridge8 : (q11EdgeS004G022082E2LogY * q11EdgeS004G022082E2LogY) = N3.frac (5405435913564334677969) (388474821531584394780625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G022082E2LogY ^ 2) = (q11EdgeS004G022082E2LogY * q11EdgeS004G022082E2LogY) := pow_two q11EdgeS004G022082E2LogY
  have hBridge10 : (q11EdgeS004G022082E2LogY ^ 2) = N3.frac (5405435913564334677969) (388474821531584394780625) := hBridge9.trans hBridge8
  have hInt11 : (388474821531584394780625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (388474821531584394780625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (150912686963996346500175231060533371741875390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5405435913564334677969 : Int) * (5405435913564334677969 : Int) * (150912686963996346500175231060533371741875390625 : Int) = (29218737415651093439808318630152374933964961 : Int) * 388474821531584394780625 * 388474821531584394780625 := rfl
  have hBridge15 : (q11EdgeS004G022082E2LogP1 * (q11EdgeS004G022082E2LogY ^ 2)) = N3.frac (29218737415651093439808318630152374933964961) (150912686963996346500175231060533371741875390625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (150912686963996346500175231060533371741875390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (150912686963996346500175231060533371741875390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (29218737415651093439808318630152374933964961 : Int) * 150912686963996346500175231060533371741875390625 = (29218737415651093439808318630152374933964961 : Int) * 150912686963996346500175231060533371741875390625 := rfl
  have hBridge19 : (q11EdgeS004G022082E2LogP1 * (q11EdgeS004G022082E2LogY ^ 2)) = q11EdgeS004G022082E2LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G022082E2LogY ^ 2) 1 q11EdgeS004G022082E2LogP1 q11EdgeS004G022082E2LogP2 q11EdgeS004G022082E2LogP1_exact hBridge19
theorem q11EdgeS004G022082E2LogP3_exact : (q11EdgeS004G022082E2LogY ^ 2) ^ (3 : Nat) = q11EdgeS004G022082E2LogP3 := by
  have hBridge1 : q11EdgeS004G022082E2LogP3 = N3.frac (157940012575566375527380820476389568109529587394804056906264644209) (58625779135190343515783463288653660835774400058162370389905383056640625) := rfl
  have hBridge2 : q11EdgeS004G022082E2LogP2 = N3.frac (29218737415651093439808318630152374933964961) (150912686963996346500175231060533371741875390625) := rfl
  have hBridge3 : q11EdgeS004G022082E2LogY = N3.frac (73521669687) (623277483575) := rfl
  have hInt4 : (623277483575 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (623277483575 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (388474821531584394780625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (73521669687 : Int) * (73521669687 : Int) * (388474821531584394780625 : Int) = (5405435913564334677969 : Int) * 623277483575 * 623277483575 := rfl
  have hBridge8 : (q11EdgeS004G022082E2LogY * q11EdgeS004G022082E2LogY) = N3.frac (5405435913564334677969) (388474821531584394780625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G022082E2LogY ^ 2) = (q11EdgeS004G022082E2LogY * q11EdgeS004G022082E2LogY) := pow_two q11EdgeS004G022082E2LogY
  have hBridge10 : (q11EdgeS004G022082E2LogY ^ 2) = N3.frac (5405435913564334677969) (388474821531584394780625) := hBridge9.trans hBridge8
  have hInt11 : (150912686963996346500175231060533371741875390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (388474821531584394780625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (58625779135190343515783463288653660835774400058162370389905383056640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (29218737415651093439808318630152374933964961 : Int) * (5405435913564334677969 : Int) * (58625779135190343515783463288653660835774400058162370389905383056640625 : Int) = (157940012575566375527380820476389568109529587394804056906264644209 : Int) * 150912686963996346500175231060533371741875390625 * 388474821531584394780625 := rfl
  have hBridge15 : (q11EdgeS004G022082E2LogP2 * (q11EdgeS004G022082E2LogY ^ 2)) = N3.frac (157940012575566375527380820476389568109529587394804056906264644209) (58625779135190343515783463288653660835774400058162370389905383056640625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (58625779135190343515783463288653660835774400058162370389905383056640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (58625779135190343515783463288653660835774400058162370389905383056640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (157940012575566375527380820476389568109529587394804056906264644209 : Int) * 58625779135190343515783463288653660835774400058162370389905383056640625 = (157940012575566375527380820476389568109529587394804056906264644209 : Int) * 58625779135190343515783463288653660835774400058162370389905383056640625 := rfl
  have hBridge19 : (q11EdgeS004G022082E2LogP2 * (q11EdgeS004G022082E2LogY ^ 2)) = q11EdgeS004G022082E2LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G022082E2LogY ^ 2) 2 q11EdgeS004G022082E2LogP2 q11EdgeS004G022082E2LogP3 q11EdgeS004G022082E2LogP2_exact hBridge19
theorem q11EdgeS004G022082E2LogP4_exact : (q11EdgeS004G022082E2LogY ^ 2) ^ (4 : Nat) = q11EdgeS004G022082E2LogP4 := by
  have hBridge1 : q11EdgeS004G022082E2LogP4 = N3.frac (853734616164769138726200662641510917903381057326828330621742771607547686225376375731521) (22774639086693152818345243245717345898700839859948948391712393352589296813325188964996337890625) := rfl
  have hBridge2 : q11EdgeS004G022082E2LogP3 = N3.frac (157940012575566375527380820476389568109529587394804056906264644209) (58625779135190343515783463288653660835774400058162370389905383056640625) := rfl
  have hBridge3 : q11EdgeS004G022082E2LogY = N3.frac (73521669687) (623277483575) := rfl
  have hInt4 : (623277483575 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (623277483575 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (388474821531584394780625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (73521669687 : Int) * (73521669687 : Int) * (388474821531584394780625 : Int) = (5405435913564334677969 : Int) * 623277483575 * 623277483575 := rfl
  have hBridge8 : (q11EdgeS004G022082E2LogY * q11EdgeS004G022082E2LogY) = N3.frac (5405435913564334677969) (388474821531584394780625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G022082E2LogY ^ 2) = (q11EdgeS004G022082E2LogY * q11EdgeS004G022082E2LogY) := pow_two q11EdgeS004G022082E2LogY
  have hBridge10 : (q11EdgeS004G022082E2LogY ^ 2) = N3.frac (5405435913564334677969) (388474821531584394780625) := hBridge9.trans hBridge8
  have hInt11 : (58625779135190343515783463288653660835774400058162370389905383056640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (388474821531584394780625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (22774639086693152818345243245717345898700839859948948391712393352589296813325188964996337890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (157940012575566375527380820476389568109529587394804056906264644209 : Int) * (5405435913564334677969 : Int) * (22774639086693152818345243245717345898700839859948948391712393352589296813325188964996337890625 : Int) = (853734616164769138726200662641510917903381057326828330621742771607547686225376375731521 : Int) * 58625779135190343515783463288653660835774400058162370389905383056640625 * 388474821531584394780625 := rfl
  have hBridge15 : (q11EdgeS004G022082E2LogP3 * (q11EdgeS004G022082E2LogY ^ 2)) = N3.frac (853734616164769138726200662641510917903381057326828330621742771607547686225376375731521) (22774639086693152818345243245717345898700839859948948391712393352589296813325188964996337890625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (22774639086693152818345243245717345898700839859948948391712393352589296813325188964996337890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (22774639086693152818345243245717345898700839859948948391712393352589296813325188964996337890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (853734616164769138726200662641510917903381057326828330621742771607547686225376375731521 : Int) * 22774639086693152818345243245717345898700839859948948391712393352589296813325188964996337890625 = (853734616164769138726200662641510917903381057326828330621742771607547686225376375731521 : Int) * 22774639086693152818345243245717345898700839859948948391712393352589296813325188964996337890625 := rfl
  have hBridge19 : (q11EdgeS004G022082E2LogP3 * (q11EdgeS004G022082E2LogY ^ 2)) = q11EdgeS004G022082E2LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G022082E2LogY ^ 2) 3 q11EdgeS004G022082E2LogP3 q11EdgeS004G022082E2LogP4 q11EdgeS004G022082E2LogP3_exact hBridge19
theorem q11EdgeS004G022082E2LogP5_exact : (q11EdgeS004G022082E2LogY ^ 2) ^ (5 : Nat) = q11EdgeS004G022082E2LogP5 := by
  have hBridge1 : q11EdgeS004G022082E2LogP5 = N3.frac (4614807754870105477509016949633100498031202104144951782371436390241162073547403813276754093667941250337560849) (8847373854649368758279259628020795596970896820680707282024059608547072046978669936230749153511105578732395172119140625) := rfl
  have hBridge2 : q11EdgeS004G022082E2LogP4 = N3.frac (853734616164769138726200662641510917903381057326828330621742771607547686225376375731521) (22774639086693152818345243245717345898700839859948948391712393352589296813325188964996337890625) := rfl
  have hBridge3 : q11EdgeS004G022082E2LogY = N3.frac (73521669687) (623277483575) := rfl
  have hInt4 : (623277483575 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (623277483575 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (388474821531584394780625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (73521669687 : Int) * (73521669687 : Int) * (388474821531584394780625 : Int) = (5405435913564334677969 : Int) * 623277483575 * 623277483575 := rfl
  have hBridge8 : (q11EdgeS004G022082E2LogY * q11EdgeS004G022082E2LogY) = N3.frac (5405435913564334677969) (388474821531584394780625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G022082E2LogY ^ 2) = (q11EdgeS004G022082E2LogY * q11EdgeS004G022082E2LogY) := pow_two q11EdgeS004G022082E2LogY
  have hBridge10 : (q11EdgeS004G022082E2LogY ^ 2) = N3.frac (5405435913564334677969) (388474821531584394780625) := hBridge9.trans hBridge8
  have hInt11 : (22774639086693152818345243245717345898700839859948948391712393352589296813325188964996337890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (388474821531584394780625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (8847373854649368758279259628020795596970896820680707282024059608547072046978669936230749153511105578732395172119140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (853734616164769138726200662641510917903381057326828330621742771607547686225376375731521 : Int) * (5405435913564334677969 : Int) * (8847373854649368758279259628020795596970896820680707282024059608547072046978669936230749153511105578732395172119140625 : Int) = (4614807754870105477509016949633100498031202104144951782371436390241162073547403813276754093667941250337560849 : Int) * 22774639086693152818345243245717345898700839859948948391712393352589296813325188964996337890625 * 388474821531584394780625 := rfl
  have hBridge15 : (q11EdgeS004G022082E2LogP4 * (q11EdgeS004G022082E2LogY ^ 2)) = N3.frac (4614807754870105477509016949633100498031202104144951782371436390241162073547403813276754093667941250337560849) (8847373854649368758279259628020795596970896820680707282024059608547072046978669936230749153511105578732395172119140625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (8847373854649368758279259628020795596970896820680707282024059608547072046978669936230749153511105578732395172119140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (8847373854649368758279259628020795596970896820680707282024059608547072046978669936230749153511105578732395172119140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (4614807754870105477509016949633100498031202104144951782371436390241162073547403813276754093667941250337560849 : Int) * 8847373854649368758279259628020795596970896820680707282024059608547072046978669936230749153511105578732395172119140625 = (4614807754870105477509016949633100498031202104144951782371436390241162073547403813276754093667941250337560849 : Int) * 8847373854649368758279259628020795596970896820680707282024059608547072046978669936230749153511105578732395172119140625 := rfl
  have hBridge19 : (q11EdgeS004G022082E2LogP4 * (q11EdgeS004G022082E2LogY ^ 2)) = q11EdgeS004G022082E2LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G022082E2LogY ^ 2) 4 q11EdgeS004G022082E2LogP4 q11EdgeS004G022082E2LogP5 q11EdgeS004G022082E2LogP4_exact hBridge19
theorem q11EdgeS004G022082E2LogP6_exact : (q11EdgeS004G022082E2LogY ^ 2) ^ (6 : Nat) = q11EdgeS004G022082E2LogP6 := by
  have hBridge1 : q11EdgeS004G022082E2LogP6 = N3.frac (24945047572370064846458718866947587658161004110565740480040519133406277329637397893223023210403995159472474873535828751265357235681) (3436981979208119422057237641145981352872704378560782844481179852773677825983546440784875597756093913115511210690333713108158171176910400390625) := rfl
  have hBridge2 : q11EdgeS004G022082E2LogP5 = N3.frac (4614807754870105477509016949633100498031202104144951782371436390241162073547403813276754093667941250337560849) (8847373854649368758279259628020795596970896820680707282024059608547072046978669936230749153511105578732395172119140625) := rfl
  have hBridge3 : q11EdgeS004G022082E2LogY = N3.frac (73521669687) (623277483575) := rfl
  have hInt4 : (623277483575 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (623277483575 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (388474821531584394780625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (73521669687 : Int) * (73521669687 : Int) * (388474821531584394780625 : Int) = (5405435913564334677969 : Int) * 623277483575 * 623277483575 := rfl
  have hBridge8 : (q11EdgeS004G022082E2LogY * q11EdgeS004G022082E2LogY) = N3.frac (5405435913564334677969) (388474821531584394780625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G022082E2LogY ^ 2) = (q11EdgeS004G022082E2LogY * q11EdgeS004G022082E2LogY) := pow_two q11EdgeS004G022082E2LogY
  have hBridge10 : (q11EdgeS004G022082E2LogY ^ 2) = N3.frac (5405435913564334677969) (388474821531584394780625) := hBridge9.trans hBridge8
  have hInt11 : (8847373854649368758279259628020795596970896820680707282024059608547072046978669936230749153511105578732395172119140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (388474821531584394780625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (3436981979208119422057237641145981352872704378560782844481179852773677825983546440784875597756093913115511210690333713108158171176910400390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (4614807754870105477509016949633100498031202104144951782371436390241162073547403813276754093667941250337560849 : Int) * (5405435913564334677969 : Int) * (3436981979208119422057237641145981352872704378560782844481179852773677825983546440784875597756093913115511210690333713108158171176910400390625 : Int) = (24945047572370064846458718866947587658161004110565740480040519133406277329637397893223023210403995159472474873535828751265357235681 : Int) * 8847373854649368758279259628020795596970896820680707282024059608547072046978669936230749153511105578732395172119140625 * 388474821531584394780625 := rfl
  have hBridge15 : (q11EdgeS004G022082E2LogP5 * (q11EdgeS004G022082E2LogY ^ 2)) = N3.frac (24945047572370064846458718866947587658161004110565740480040519133406277329637397893223023210403995159472474873535828751265357235681) (3436981979208119422057237641145981352872704378560782844481179852773677825983546440784875597756093913115511210690333713108158171176910400390625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (3436981979208119422057237641145981352872704378560782844481179852773677825983546440784875597756093913115511210690333713108158171176910400390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (3436981979208119422057237641145981352872704378560782844481179852773677825983546440784875597756093913115511210690333713108158171176910400390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (24945047572370064846458718866947587658161004110565740480040519133406277329637397893223023210403995159472474873535828751265357235681 : Int) * 3436981979208119422057237641145981352872704378560782844481179852773677825983546440784875597756093913115511210690333713108158171176910400390625 = (24945047572370064846458718866947587658161004110565740480040519133406277329637397893223023210403995159472474873535828751265357235681 : Int) * 3436981979208119422057237641145981352872704378560782844481179852773677825983546440784875597756093913115511210690333713108158171176910400390625 := rfl
  have hBridge19 : (q11EdgeS004G022082E2LogP5 * (q11EdgeS004G022082E2LogY ^ 2)) = q11EdgeS004G022082E2LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G022082E2LogY ^ 2) 5 q11EdgeS004G022082E2LogP5 q11EdgeS004G022082E2LogP6 q11EdgeS004G022082E2LogP5_exact hBridge19
def q11EdgeS004G022082E2LogPositive : QI := ⟨((-501513834229 : Rat) / 1099511627776), ((-501513834223 : Rat) / 1099511627776)⟩
theorem q11EdgeS004G022082E2LogPositive_exact : logPos q11EdgeS004G022082E2LogArgument q11EdgeS004G022082E2LogK = q11EdgeS004G022082E2LogPositive := by
  refine q11LogPos082_exact q11EdgeS004G022082E2LogArgument q11EdgeS004G022082E2LogK q11EdgeS004G022082E2LogDown q11EdgeS004G022082E2LogUp q11EdgeS004G022082E2LogY q11EdgeS004G022082E2LogH0 q11EdgeS004G022082E2LogP6 q11EdgeS004G022082E2LogPositive
    q11EdgeS004G022082E2LogDown_exact q11EdgeS004G022082E2LogUp_exact q11EdgeS004G022082E2LogY_exact q11EdgeS004G022082E2LogH0_exact q11EdgeS004G022082E2LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G022082E2LogDown = N3.frac (348399576631) (274877906944) := rfl
  have hBridge5 : q11EdgeS004G022082E2LogUp = N3.frac (1393598306525) (1099511627776) := rfl
  have hBridge6 : q11EdgeS004G022082E2LogY = N3.frac (73521669687) (623277483575) := rfl
  have hBridge7 : q11EdgeS004G022082E2LogH0 = N3.frac (684434174157288498624151333813585846861122959635038190793612851125613274671616323955143659597680289821566038718643199068) (681247786808001394387502991357601260966759055192414460715852589858124547617357585089767684820355129562394428253173828125) := rfl
  have hBridge8 : q11EdgeS004G022082E2LogP6 = N3.frac (24945047572370064846458718866947587658161004110565740480040519133406277329637397893223023210403995159472474873535828751265357235681) (3436981979208119422057237641145981352872704378560782844481179852773677825983546440784875597756093913115511210690333713108158171176910400390625) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (274877906944 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 274877906943 rfl
  have hInt11 : (0 : Int) * 274877906944 < (348399576631 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 348399576630 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS004G022082E2LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt14 : 0 < (623277483575 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 623277483574 rfl
  have hInt15 : (0 : Int) * 623277483575 ≤ (73521669687 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 73521669687 rfl
  have hBridge16 : (0 : Rat) ≤ q11EdgeS004G022082E2LogY := by simpa only [hBridge1, hBridge6] using N3.le hInt13 hInt14 hInt15
  have hInt17 : (623277483575 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (681247786808001394387502991357601260966759055192414460715852589858124547617357585089767684820355129562394428253173828125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (424606406252729190768933992881150686883608455643672622503417295317418434307881897625689343076184671091492290193239066600799560546875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (73521669687 : Int) * (684434174157288498624151333813585846861122959635038190793612851125613274671616323955143659597680289821566038718643199068 : Int) * (424606406252729190768933992881150686883608455643672622503417295317418434307881897625689343076184671091492290193239066600799560546875 : Int) = (50320743274886796579409008325342932665941648000179111935158088429815645325708978764227257545573017579691606467729138010686482251716 : Int) * 623277483575 * 681247786808001394387502991357601260966759055192414460715852589858124547617357585089767684820355129562394428253173828125 := rfl
  have hBridge21 : (q11EdgeS004G022082E2LogY * q11EdgeS004G022082E2LogH0) = N3.frac (50320743274886796579409008325342932665941648000179111935158088429815645325708978764227257545573017579691606467729138010686482251716) (424606406252729190768933992881150686883608455643672622503417295317418434307881897625689343076184671091492290193239066600799560546875) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (424606406252729190768933992881150686883608455643672622503417295317418434307881897625689343076184671091492290193239066600799560546875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (424606406252729190768933992881150686883608455643672622503417295317418434307881897625689343076184671091492290193239066600799560546875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2 : Int) * (50320743274886796579409008325342932665941648000179111935158088429815645325708978764227257545573017579691606467729138010686482251716 : Int) * (424606406252729190768933992881150686883608455643672622503417295317418434307881897625689343076184671091492290193239066600799560546875 : Int) = (100641486549773593158818016650685865331883296000358223870316176859631290651417957528454515091146035159383212935458276021372964503432 : Int) * 1 * 424606406252729190768933992881150686883608455643672622503417295317418434307881897625689343076184671091492290193239066600799560546875 := rfl
  have hBridge26 : ((2 : Rat) * (q11EdgeS004G022082E2LogY * q11EdgeS004G022082E2LogH0)) = N3.frac (100641486549773593158818016650685865331883296000358223870316176859631290651417957528454515091146035159383212935458276021372964503432) (424606406252729190768933992881150686883608455643672622503417295317418434307881897625689343076184671091492290193239066600799560546875) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge21).trans (N3.mul hInt22 hInt23 hInt24 hInt25)
  have hInt27 : (623277483575 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (3436981979208119422057237641145981352872704378560782844481179852773677825983546440784875597756093913115511210690333713108158171176910400390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (2142193479093459644587918426589236136842373282374248911490260355083766899376801574966545010488842130788010515698772835283038816734218810498714447021484375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (73521669687 : Int) * (24945047572370064846458718866947587658161004110565740480040519133406277329637397893223023210403995159472474873535828751265357235681 : Int) * (2142193479093459644587918426589236136842373282374248911490260355083766899376801574966545010488842130788010515698772835283038816734218810498714447021484375 : Int) = (1834001547942293135368108300216915441744791214081263598272103864102299809001917183387732808298856833939882186820508299210329277967793892501847 : Int) * 623277483575 * 3436981979208119422057237641145981352872704378560782844481179852773677825983546440784875597756093913115511210690333713108158171176910400390625 := rfl
  have hBridge31 : (q11EdgeS004G022082E2LogY * q11EdgeS004G022082E2LogP6) = N3.frac (1834001547942293135368108300216915441744791214081263598272103864102299809001917183387732808298856833939882186820508299210329277967793892501847) (2142193479093459644587918426589236136842373282374248911490260355083766899376801574966545010488842130788010515698772835283038816734218810498714447021484375) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge8).trans (N3.mul hInt27 hInt28 hInt29 hInt30)
  have hInt32 : (623277483575 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (623277483575 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (388474821531584394780625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (73521669687 : Int) * (73521669687 : Int) * (388474821531584394780625 : Int) = (5405435913564334677969 : Int) * 623277483575 * 623277483575 := rfl
  have hBridge36 : (q11EdgeS004G022082E2LogY * q11EdgeS004G022082E2LogY) = N3.frac (5405435913564334677969) (388474821531584394780625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt32 hInt33 hInt34 hInt35)
  have hBridge37 : (q11EdgeS004G022082E2LogY ^ 2) = (q11EdgeS004G022082E2LogY * q11EdgeS004G022082E2LogY) := pow_two q11EdgeS004G022082E2LogY
  have hBridge38 : (q11EdgeS004G022082E2LogY ^ 2) = N3.frac (5405435913564334677969) (388474821531584394780625) := hBridge37.trans hBridge36
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (388474821531584394780625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (388474821531584394780625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((1 : Int) * 388474821531584394780625 - (5405435913564334677969 : Int) * 1) * (388474821531584394780625 : Int) = (383069385618020060102656 : Int) * 1 * 388474821531584394780625 := rfl
  have hBridge43 : ((1 : Rat) - (q11EdgeS004G022082E2LogY ^ 2)) = N3.frac (383069385618020060102656) (388474821531584394780625) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge38).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (2142193479093459644587918426589236136842373282374248911490260355083766899376801574966545010488842130788010515698772835283038816734218810498714447021484375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (388474821531584394780625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (2112385911333875355736203722618506129102019039406204757530582157377701600140294608574985876481823110823535461538165774949007535636480000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (383069385618020060102656 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (1834001547942293135368108300216915441744791214081263598272103864102299809001917183387732808298856833939882186820508299210329277967793892501847 : Int) * 388474821531584394780625 * (2112385911333875355736203722618506129102019039406204757530582157377701600140294608574985876481823110823535461538165774949007535636480000000000000000000000 : Int) = (1834001547942293135368108300216915441744791214081263598272103864102299809001917183387732808298856833939882186820508299210329277967793892501847 : Int) * 2142193479093459644587918426589236136842373282374248911490260355083766899376801574966545010488842130788010515698772835283038816734218810498714447021484375 * (383069385618020060102656 : Int) := rfl
  have hBridge49 : ((q11EdgeS004G022082E2LogY * q11EdgeS004G022082E2LogP6) / ((1 : Rat) - (q11EdgeS004G022082E2LogY ^ 2))) = N3.frac (1834001547942293135368108300216915441744791214081263598272103864102299809001917183387732808298856833939882186820508299210329277967793892501847) (2112385911333875355736203722618506129102019039406204757530582157377701600140294608574985876481823110823535461538165774949007535636480000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge31 hBridge43).trans (N3.div hInt44 hInt47 hInt45 hInt46 hInt48)
  have hInt50 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (2112385911333875355736203722618506129102019039406204757530582157377701600140294608574985876481823110823535461538165774949007535636480000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (1056192955666937677868101861309253064551009519703102378765291078688850800070147304287492938240911555411767730769082887474503767818240000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (2 : Int) * (1834001547942293135368108300216915441744791214081263598272103864102299809001917183387732808298856833939882186820508299210329277967793892501847 : Int) * (1056192955666937677868101861309253064551009519703102378765291078688850800070147304287492938240911555411767730769082887474503767818240000000000000000000000 : Int) = (1834001547942293135368108300216915441744791214081263598272103864102299809001917183387732808298856833939882186820508299210329277967793892501847 : Int) * 1 * 2112385911333875355736203722618506129102019039406204757530582157377701600140294608574985876481823110823535461538165774949007535636480000000000000000000000 := rfl
  have hBridge54 : ((2 : Rat) * ((q11EdgeS004G022082E2LogY * q11EdgeS004G022082E2LogP6) / ((1 : Rat) - (q11EdgeS004G022082E2LogY ^ 2)))) = N3.frac (1834001547942293135368108300216915441744791214081263598272103864102299809001917183387732808298856833939882186820508299210329277967793892501847) (1056192955666937677868101861309253064551009519703102378765291078688850800070147304287492938240911555411767730769082887474503767818240000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge49).trans (N3.mul hInt50 hInt51 hInt52 hInt53)
  have hInt55 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge56 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt55
  have hBridge57 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge58 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : (-1 : Rat) = N3.frac (-1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (-1 : Int)
  have hBridge60 : (q11EdgeS004G022082E2LogK : Rat) = (-1 : Rat) := by simp only [q11EdgeS004G022082E2LogK, Int.cast_ofNat, Int.cast_neg, Int.cast_one]
  have hBridge61 : (q11EdgeS004G022082E2LogK : Rat) = N3.frac (-1) (1) := hBridge60.trans hBridge59
  have hInt62 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : (-1 : Int) * 1 < (0 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hBridge65 : (q11EdgeS004G022082E2LogK : Rat) < (0 : Rat) := by simpa only [hBridge61, hBridge1] using N3.lt hInt62 hInt63 hInt64
  have hInt66 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt67 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : ((1393598306525 : Int) * 274877906944 - (348399576631 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 274877906944 := rfl
  have hBridge70 : (q11EdgeS004G022082E2LogUp - q11EdgeS004G022082E2LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt66 hInt67 hInt68 hInt69)
  have hInt71 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt72 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1393598306524 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (348399576631 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (1 : Int) * 274877906944 * (1393598306524 : Int) = (1 : Int) * 1099511627776 * (348399576631 : Int) := rfl
  have hBridge76 : ((q11EdgeS004G022082E2LogUp - q11EdgeS004G022082E2LogDown) / q11EdgeS004G022082E2LogDown) = N3.frac (1) (1393598306524) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge70 hBridge4).trans (N3.div hInt71 hInt74 hInt72 hInt73 hInt75)
  have hInt77 : (424606406252729190768933992881150686883608455643672622503417295317418434307881897625689343076184671091492290193239066600799560546875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt78 : (1056192955666937677868101861309253064551009519703102378765291078688850800070147304287492938240911555411767730769082887474503767818240000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (81326857586354201195843843320812485970427733017138883164927413059041511605401342430136956244550189766706115269219382335536790122004480000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : ((100641486549773593158818016650685865331883296000358223870316176859631290651417957528454515091146035159383212935458276021372964503432 : Int) * 1056192955666937677868101861309253064551009519703102378765291078688850800070147304287492938240911555411767730769082887474503767818240000000000000000000000 - (1834001547942293135368108300216915441744791214081263598272103864102299809001917183387732808298856833939882186820508299210329277967793892501847 : Int) * 424606406252729190768933992881150686883608455643672622503417295317418434307881897625689343076184671091492290193239066600799560546875) * (81326857586354201195843843320812485970427733017138883164927413059041511605401342430136956244550189766706115269219382335536790122004480000000000000000000000 : Int) = (19276336210011781774258616648066581870746724981728364724687392101537647756457145737881985410060846376578642612622057419291786535603010754275968815269515477 : Int) * 424606406252729190768933992881150686883608455643672622503417295317418434307881897625689343076184671091492290193239066600799560546875 * 1056192955666937677868101861309253064551009519703102378765291078688850800070147304287492938240911555411767730769082887474503767818240000000000000000000000 := rfl
  have hBridge81 : (((2 : Rat) * (q11EdgeS004G022082E2LogY * q11EdgeS004G022082E2LogH0)) - ((2 : Rat) * ((q11EdgeS004G022082E2LogY * q11EdgeS004G022082E2LogP6) / ((1 : Rat) - (q11EdgeS004G022082E2LogY ^ 2))))) = N3.frac (19276336210011781774258616648066581870746724981728364724687392101537647756457145737881985410060846376578642612622057419291786535603010754275968815269515477) (81326857586354201195843843320812485970427733017138883164927413059041511605401342430136956244550189766706115269219382335536790122004480000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge26 hBridge54).trans (N3.sub hInt77 hInt78 hInt79 hInt80)
  have hInt82 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt83 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (-1 : Int) * (693147180559945309418 : Int) * (500000000000000000000 : Int) = (-346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge86 : ((q11EdgeS004G022082E2LogK : Rat) * L2.hi) = N3.frac (-346573590279972654709) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge58).trans (N3.mul hInt82 hInt83 hInt84 hInt85)
  have hInt87 : (81326857586354201195843843320812485970427733017138883164927413059041511605401342430136956244550189766706115269219382335536790122004480000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (81326857586354201195843843320812485970427733017138883164927413059041511605401342430136956244550189766706115269219382335536790122004480000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : ((19276336210011781774258616648066581870746724981728364724687392101537647756457145737881985410060846376578642612622057419291786535603010754275968815269515477 : Int) * 500000000000000000000 + (-346573590279972654709 : Int) * 81326857586354201195843843320812485970427733017138883164927413059041511605401342430136956244550189766706115269219382335536790122004480000000000000000000000) * (81326857586354201195843843320812485970427733017138883164927413059041511605401342430136956244550189766706115269219382335536790122004480000000000000000000000 : Int) = (-37095145829769831700977894913267434552327481648763284771521645795896380946619360654174685431748118041149942360141171197023174736911241947078755708712677163 : Int) * 81326857586354201195843843320812485970427733017138883164927413059041511605401342430136956244550189766706115269219382335536790122004480000000000000000000000 * 500000000000000000000 := rfl
  have hBridge91 : ((((2 : Rat) * (q11EdgeS004G022082E2LogY * q11EdgeS004G022082E2LogH0)) - ((2 : Rat) * ((q11EdgeS004G022082E2LogY * q11EdgeS004G022082E2LogP6) / ((1 : Rat) - (q11EdgeS004G022082E2LogY ^ 2))))) + ((q11EdgeS004G022082E2LogK : Rat) * L2.hi)) = N3.frac (-37095145829769831700977894913267434552327481648763284771521645795896380946619360654174685431748118041149942360141171197023174736911241947078755708712677163) (81326857586354201195843843320812485970427733017138883164927413059041511605401342430136956244550189766706115269219382335536790122004480000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge81 hBridge86).trans (N3.add hInt87 hInt88 hInt89 hInt90)
  have hInt92 : (424606406252729190768933992881150686883608455643672622503417295317418434307881897625689343076184671091492290193239066600799560546875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (1056192955666937677868101861309253064551009519703102378765291078688850800070147304287492938240911555411767730769082887474503767818240000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (16265371517270840239168768664162497194085546603427776632985482611808302321080268486027391248910037953341223053843876467107358024400896000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : ((100641486549773593158818016650685865331883296000358223870316176859631290651417957528454515091146035159383212935458276021372964503432 : Int) * 1056192955666937677868101861309253064551009519703102378765291078688850800070147304287492938240911555411767730769082887474503767818240000000000000000000000 + (1834001547942293135368108300216915441744791214081263598272103864102299809001917183387732808298856833939882186820508299210329277967793892501847 : Int) * 424606406252729190768933992881150686883608455643672622503417295317418434307881897625689343076184671091492290193239066600799560546875) * (16265371517270840239168768664162497194085546603427776632985482611808302321080268486027391248910037953341223053843876467107358024400896000000000000000000000 : Int) = (3855267242058843602528345958182654109796025991951412514331181339134310350305779981693656131260511445811333313009759855212428962736280292616601814942959983 : Int) * 424606406252729190768933992881150686883608455643672622503417295317418434307881897625689343076184671091492290193239066600799560546875 * 1056192955666937677868101861309253064551009519703102378765291078688850800070147304287492938240911555411767730769082887474503767818240000000000000000000000 := rfl
  have hBridge96 : (((2 : Rat) * (q11EdgeS004G022082E2LogY * q11EdgeS004G022082E2LogH0)) + ((2 : Rat) * ((q11EdgeS004G022082E2LogY * q11EdgeS004G022082E2LogP6) / ((1 : Rat) - (q11EdgeS004G022082E2LogY ^ 2))))) = N3.frac (3855267242058843602528345958182654109796025991951412514331181339134310350305779981693656131260511445811333313009759855212428962736280292616601814942959983) (16265371517270840239168768664162497194085546603427776632985482611808302321080268486027391248910037953341223053843876467107358024400896000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge26 hBridge54).trans (N3.add hInt92 hInt93 hInt94 hInt95)
  have hInt97 : (16265371517270840239168768664162497194085546603427776632985482611808302321080268486027391248910037953341223053843876467107358024400896000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1393598306524 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (16265371517270840239168768664162497194085546603427776632985482611808302321080268486027391248910037953341223053843876467107358024400896000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : ((3855267242058843602528345958182654109796025991951412514331181339134310350305779981693656131260511445811333313009759855212428962736280292616601814942959983 : Int) * 1393598306524 + (1 : Int) * 16265371517270840239168768664162497194085546603427776632985482611808302321080268486027391248910037953341223053843876467107358024400896000000000000000000000) * (16265371517270840239168768664162497194085546603427776632985482611808302321080268486027391248910037953341223053843876467107358024400896000000000000000000000 : Int) = (3855267242070515094550922353607275655986152321647495934974116638609399828268206132826455344990641082790328111082044501677812023928984292616601814942959983 : Int) * 16265371517270840239168768664162497194085546603427776632985482611808302321080268486027391248910037953341223053843876467107358024400896000000000000000000000 * 1393598306524 := rfl
  have hBridge101 : ((((2 : Rat) * (q11EdgeS004G022082E2LogY * q11EdgeS004G022082E2LogH0)) + ((2 : Rat) * ((q11EdgeS004G022082E2LogY * q11EdgeS004G022082E2LogP6) / ((1 : Rat) - (q11EdgeS004G022082E2LogY ^ 2))))) + ((q11EdgeS004G022082E2LogUp - q11EdgeS004G022082E2LogDown) / q11EdgeS004G022082E2LogDown)) = N3.frac (3855267242070515094550922353607275655986152321647495934974116638609399828268206132826455344990641082790328111082044501677812023928984292616601814942959983) (16265371517270840239168768664162497194085546603427776632985482611808302321080268486027391248910037953341223053843876467107358024400896000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge96 hBridge76).trans (N3.add hInt97 hInt98 hInt99 hInt100)
  have hInt102 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (-1 : Int) * (693147180559945309417 : Int) * (1000000000000000000000 : Int) = (-693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge106 : ((q11EdgeS004G022082E2LogK : Rat) * L2.lo) = N3.frac (-693147180559945309417) (1000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge57).trans (N3.mul hInt102 hInt103 hInt104 hInt105)
  have hInt107 : (16265371517270840239168768664162497194085546603427776632985482611808302321080268486027391248910037953341223053843876467107358024400896000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (16265371517270840239168768664162497194085546603427776632985482611808302321080268486027391248910037953341223053843876467107358024400896000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : ((3855267242070515094550922353607275655986152321647495934974116638609399828268206132826455344990641082790328111082044501677812023928984292616601814942959983 : Int) * 1000000000000000000000 + (-693147180559945309417 : Int) * 16265371517270840239168768664162497194085546603427776632985482611808302321080268486027391248910037953341223053843876467107358024400896000000000000000000000) * (16265371517270840239168768664162497194085546603427776632985482611808302321080268486027391248910037953341223053843876467107358024400896000000000000000000000 : Int) = (-7419029165885807600480114587142256788389520235786671467073605394273978135714109662973070521050071532269361492221691183631839007520022371187235731829077649 : Int) * 16265371517270840239168768664162497194085546603427776632985482611808302321080268486027391248910037953341223053843876467107358024400896000000000000000000000 * 1000000000000000000000 := rfl
  have hBridge111 : (((((2 : Rat) * (q11EdgeS004G022082E2LogY * q11EdgeS004G022082E2LogH0)) + ((2 : Rat) * ((q11EdgeS004G022082E2LogY * q11EdgeS004G022082E2LogP6) / ((1 : Rat) - (q11EdgeS004G022082E2LogY ^ 2))))) + ((q11EdgeS004G022082E2LogUp - q11EdgeS004G022082E2LogDown) / q11EdgeS004G022082E2LogDown)) + ((q11EdgeS004G022082E2LogK : Rat) * L2.lo)) = N3.frac (-7419029165885807600480114587142256788389520235786671467073605394273978135714109662973070521050071532269361492221691183631839007520022371187235731829077649) (16265371517270840239168768664162497194085546603427776632985482611808302321080268486027391248910037953341223053843876467107358024400896000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge101 hBridge106).trans (N3.add hInt107 hInt108 hInt109 hInt110)
  have hInt112 : 0 < (81326857586354201195843843320812485970427733017138883164927413059041511605401342430136956244550189766706115269219382335536790122004480000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt113 : (-501513834229 : Int) * 81326857586354201195843843320812485970427733017138883164927413059041511605401342430136956244550189766706115269219382335536790122004480000000000000000000000 ≤ (-37095145829769831700977894913267434552327481648763284771521645795896380946619360654174685431748118041149942360141171197023174736911241947078755708712677163 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 50006058050370675883654651125347095531172331005208482245417565255983511373752898881843638680977201200460654864131356401159284249011582644671827023088320512 rfl
  have hInt114 : (-37095145829769831700977894913267434552327481648763284771521645795896380946619360654174685431748118041149942360141171197023174736911241947078755708712677163 : Int) * 1099511627776 < ((-501513834229 : Int)+1) * 81326857586354201195843843320812485970427733017138883164927413059041511605401342430136956244550189766706115269219382335536790122004480000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 31320799535983525312189192195465390439255402011930400919509847803058000231648443548293317563572988566245460405088025934377505872992897355328172976911679487 rfl
  have hBridge115 : (rdn ((((2 : Rat) * (q11EdgeS004G022082E2LogY * q11EdgeS004G022082E2LogH0)) - ((2 : Rat) * ((q11EdgeS004G022082E2LogY * q11EdgeS004G022082E2LogP6) / ((1 : Rat) - (q11EdgeS004G022082E2LogY ^ 2))))) + ((q11EdgeS004G022082E2LogK : Rat) * L2.hi))) = N3.frac (-501513834229) 1099511627776 := root129_rdn_cert (-501513834229 : Int) hInt112 hBridge91 hInt113 hInt114
  have hInt116 : 0 < (16265371517270840239168768664162497194085546603427776632985482611808302321080268486027391248910037953341223053843876467107358024400896000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt117 : ((-501513834223 : Int)-1) * 16265371517270840239168768664162497194085546603427776632985482611808302321080268486027391248910037953341223053843876467107358024400896000000000000000000000 < (-7419029165885807600480114587142256788389520235786671467073605394273978135714109662973070521050071532269361492221691183631839007520022371187235731829077649 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3615680875430890569211586116136600556409767824948362513787505403069634392861030876452471574794219926020852531782906401295001205051862822780220339310821375 rfl
  have hInt118 : (-7419029165885807600480114587142256788389520235786671467073605394273978135714109662973070521050071532269361492221691183631839007520022371187235731829077649 : Int) * 1099511627776 ≤ (-501513834223 : Int) * 16265371517270840239168768664162497194085546603427776632985482611808302321080268486027391248910037953341223053843876467107358024400896000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 12649690641839949669957182548025896637675778778479414119197977208738667928219237609574919674115818027320370522060970065812356819349033177219779660689178624 rfl
  have hBridge119 : (rup (((((2 : Rat) * (q11EdgeS004G022082E2LogY * q11EdgeS004G022082E2LogH0)) + ((2 : Rat) * ((q11EdgeS004G022082E2LogY * q11EdgeS004G022082E2LogP6) / ((1 : Rat) - (q11EdgeS004G022082E2LogY ^ 2))))) + ((q11EdgeS004G022082E2LogUp - q11EdgeS004G022082E2LogDown) / q11EdgeS004G022082E2LogDown)) + ((q11EdgeS004G022082E2LogK : Rat) * L2.lo))) = N3.frac (-501513834223) 1099511627776 := root129_rup_cert (-501513834223 : Int) hInt116 hBridge111 hInt117 hInt118
  have hBridge120 : q11EdgeS004G022082E2LogPositive.lo = N3.frac (-501513834229) (1099511627776) := rfl
  have hBridge121 : q11EdgeS004G022082E2LogPositive.hi = N3.frac (-501513834223) (1099511627776) := rfl
  have hInt122 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (-501513834229 : Int) * 1099511627776 = (-501513834229 : Int) * 1099511627776 := rfl
  have hBridge125 : (rdn ((((2 : Rat) * (q11EdgeS004G022082E2LogY * q11EdgeS004G022082E2LogH0)) - ((2 : Rat) * ((q11EdgeS004G022082E2LogY * q11EdgeS004G022082E2LogP6) / ((1 : Rat) - (q11EdgeS004G022082E2LogY ^ 2))))) + ((q11EdgeS004G022082E2LogK : Rat) * L2.hi))) = q11EdgeS004G022082E2LogPositive.lo := by simpa only [hBridge115, hBridge120] using N3.eq hInt122 hInt123 hInt124
  have hInt126 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (-501513834223 : Int) * 1099511627776 = (-501513834223 : Int) * 1099511627776 := rfl
  have hBridge129 : (rup (((((2 : Rat) * (q11EdgeS004G022082E2LogY * q11EdgeS004G022082E2LogH0)) + ((2 : Rat) * ((q11EdgeS004G022082E2LogY * q11EdgeS004G022082E2LogP6) / ((1 : Rat) - (q11EdgeS004G022082E2LogY ^ 2))))) + ((q11EdgeS004G022082E2LogUp - q11EdgeS004G022082E2LogDown) / q11EdgeS004G022082E2LogDown)) + ((q11EdgeS004G022082E2LogK : Rat) * L2.lo))) = q11EdgeS004G022082E2LogPositive.hi := by simpa only [hBridge119, hBridge121] using N3.eq hInt126 hInt127 hInt128
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_neg (not_le_of_gt hBridge65), abs_of_nonneg hBridge16]
  exact ⟨hBridge125, hBridge129⟩
def q11EdgeS004G022082E2LogValue : QI := ⟨((-501513834229 : Rat) / 1099511627776), ((-501513834223 : Rat) / 1099511627776)⟩
theorem q11EdgeS004G022082E2LogValue_exact : logI q11EdgeS004G022082E2LogArgument = q11EdgeS004G022082E2LogValue := by
  refine q11LogI082_exact q11EdgeS004G022082E2LogArgument q11EdgeS004G022082E2LogK q11EdgeS004G022082E2LogPositive q11EdgeS004G022082E2LogValue q11EdgeS004G022082E2LogK_exact q11EdgeS004G022082E2LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G022082E2LogArgument = N3.frac (21421487619348031654762080884324863671651361) (33801956577382884354898591649445684025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (33801956577382884354898591649445684025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 33801956577382884354898591649445684024999999 rfl
  have hInt7 : (0 : Int) * 33801956577382884354898591649445684025000000 < (21421487619348031654762080884324863671651361 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 21421487619348031654762080884324863671651360 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS004G022082E2LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS004G022082E2LogPositive.lo = N3.frac (-501513834229) (1099511627776) := rfl
  have hBridge10 : q11EdgeS004G022082E2LogPositive.hi = N3.frac (-501513834223) (1099511627776) := rfl
  have hBridge11 : q11EdgeS004G022082E2LogValue.lo = N3.frac (-501513834229) (1099511627776) := rfl
  have hBridge12 : q11EdgeS004G022082E2LogValue.hi = N3.frac (-501513834223) (1099511627776) := rfl
  have hInt13 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (-501513834229 : Int) * 1099511627776 = (-501513834229 : Int) * 1099511627776 := rfl
  have hBridge16 : q11EdgeS004G022082E2LogPositive.lo = q11EdgeS004G022082E2LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (-501513834223 : Int) * 1099511627776 = (-501513834223 : Int) * 1099511627776 := rfl
  have hBridge20 : q11EdgeS004G022082E2LogPositive.hi = q11EdgeS004G022082E2LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS004G022082E2AtanMagnitude : Rat := ((281855439853229370769 : Rat) / 4619745136950000000000)
def q11EdgeS004G022082E2AtanReduced : Rat := ((281855439853229370769 : Rat) / 4619745136950000000000)
def q11EdgeS004G022082E2AtanRatio : Rat := ((281855439853229370769 : Rat) / 4619745136950000000000)
def q11EdgeS004G022082E2AtanDown : Rat := ((8385293027 : Rat) / 137438953472)
def q11EdgeS004G022082E2AtanUp : Rat := ((67082344217 : Rat) / 1099511627776)
def q11EdgeS004G022082E2AtanIndex : Nat := 0
theorem q11EdgeS004G022082E2AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS004G022082E2AtanArgument = q11EdgeS004G022082E2AtanMagnitude := by
  have hBridge1 : q11EdgeS004G022082E2AtanArgument = N3.frac (281855439853229370769) (4619745136950000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (4619745136950000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4619745136949999999999 rfl
  have hInt5 : (0 : Int) * 4619745136950000000000 ≤ (281855439853229370769 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 281855439853229370769 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS004G022082E2AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS004G022082E2AtanMagnitude = N3.frac (281855439853229370769) (4619745136950000000000) := rfl
  have hInt8 : (4619745136950000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4619745136950000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (281855439853229370769 : Int) * 4619745136950000000000 = (281855439853229370769 : Int) * 4619745136950000000000 := rfl
  have hBridge11 : q11EdgeS004G022082E2AtanArgument = q11EdgeS004G022082E2AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS004G022082E2AtanReduced_exact : q11AtanPArg082 q11EdgeS004G022082E2AtanMagnitude = q11EdgeS004G022082E2AtanReduced := by
  have hBridge1 : q11EdgeS004G022082E2AtanMagnitude = N3.frac (281855439853229370769) (4619745136950000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (4619745136950000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4619745136949999999999 rfl
  have hInt4 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt5 : (281855439853229370769 : Int) * 1 ≤ (1 : Int) * 4619745136950000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4337889697096770629231 rfl
  have hBridge6 : q11EdgeS004G022082E2AtanMagnitude ≤ (1 : Rat) := by simpa only [hBridge1, hBridge2] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS004G022082E2AtanReduced = N3.frac (281855439853229370769) (4619745136950000000000) := rfl
  have hInt8 : (4619745136950000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4619745136950000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (281855439853229370769 : Int) * 4619745136950000000000 = (281855439853229370769 : Int) * 4619745136950000000000 := rfl
  have hBridge11 : q11EdgeS004G022082E2AtanMagnitude = q11EdgeS004G022082E2AtanReduced := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanPArg082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS004G022082E2AtanIndex_exact : atIdx q11EdgeS004G022082E2AtanReduced = q11EdgeS004G022082E2AtanIndex := by
  have hBridge1 : q11EdgeS004G022082E2AtanReduced = N3.frac (281855439853229370769) (4619745136950000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (4619745136950000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4619745136949999999999 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (281855439853229370769 : Int) * 8 < (1 : Int) * 4619745136950000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2364901618124165033847 rfl
  have hBridge13 : q11EdgeS004G022082E2AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS004G022082E2AtanIndex]
theorem q11EdgeS004G022082E2AtanRatio_exact : (q11EdgeS004G022082E2AtanReduced - (q11EdgeS004G022082E2AtanIndex : Rat) / 4) / (1 + q11EdgeS004G022082E2AtanReduced * ((q11EdgeS004G022082E2AtanIndex : Rat) / 4)) = q11EdgeS004G022082E2AtanRatio := by
  have hBridge1 : q11EdgeS004G022082E2AtanReduced = N3.frac (281855439853229370769) (4619745136950000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS004G022082E2AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS004G022082E2AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS004G022082E2AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS004G022082E2AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (4619745136950000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (4619745136950000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((281855439853229370769 : Int) * 1 - (0 : Int) * 4619745136950000000000) * (4619745136950000000000 : Int) = (281855439853229370769 : Int) * 4619745136950000000000 * 1 := rfl
  have hBridge16 : (q11EdgeS004G022082E2AtanReduced - ((q11EdgeS004G022082E2AtanIndex : Rat) / (4 : Rat))) = N3.frac (281855439853229370769) (4619745136950000000000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (4619745136950000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (281855439853229370769 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 4619745136950000000000 * 1 := rfl
  have hBridge22 : (q11EdgeS004G022082E2AtanReduced * ((q11EdgeS004G022082E2AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS004G022082E2AtanReduced * ((q11EdgeS004G022082E2AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (4619745136950000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (4619745136950000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (281855439853229370769 : Int) * 1 * (4619745136950000000000 : Int) = (281855439853229370769 : Int) * 4619745136950000000000 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS004G022082E2AtanReduced - ((q11EdgeS004G022082E2AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS004G022082E2AtanReduced * ((q11EdgeS004G022082E2AtanIndex : Rat) / (4 : Rat))))) = N3.frac (281855439853229370769) (4619745136950000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS004G022082E2AtanRatio = N3.frac (281855439853229370769) (4619745136950000000000) := rfl
  have hInt35 : (4619745136950000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (4619745136950000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (281855439853229370769 : Int) * 4619745136950000000000 = (281855439853229370769 : Int) * 4619745136950000000000 := rfl
  have hBridge38 : ((q11EdgeS004G022082E2AtanReduced - ((q11EdgeS004G022082E2AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS004G022082E2AtanReduced * ((q11EdgeS004G022082E2AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS004G022082E2AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS004G022082E2AtanDown_exact : rdn q11EdgeS004G022082E2AtanRatio = q11EdgeS004G022082E2AtanDown := by
  have hBridge1 : q11EdgeS004G022082E2AtanRatio = N3.frac (281855439853229370769) (4619745136950000000000) := rfl
  have hInt2 : 0 < (4619745136950000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (67082344216 : Int) * 4619745136950000000000 ≤ (281855439853229370769 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3472727603315422879744 rfl
  have hInt4 : (281855439853229370769 : Int) * 1099511627776 < ((67082344216 : Int)+1) * 4619745136950000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1147017533634577120255 rfl
  have hBridge5 : (rdn q11EdgeS004G022082E2AtanRatio) = N3.frac (67082344216) 1099511627776 := root129_rdn_cert (67082344216 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS004G022082E2AtanDown = N3.frac (8385293027) (137438953472) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (67082344216 : Int) * 137438953472 = (8385293027 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS004G022082E2AtanRatio) = q11EdgeS004G022082E2AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS004G022082E2AtanUp_exact : rup q11EdgeS004G022082E2AtanRatio = q11EdgeS004G022082E2AtanUp := by
  have hBridge1 : q11EdgeS004G022082E2AtanRatio = N3.frac (281855439853229370769) (4619745136950000000000) := rfl
  have hInt2 : 0 < (4619745136950000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((67082344217 : Int)-1) * 4619745136950000000000 < (281855439853229370769 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3472727603315422879743 rfl
  have hInt4 : (281855439853229370769 : Int) * 1099511627776 ≤ (67082344217 : Int) * 4619745136950000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1147017533634577120256 rfl
  have hBridge5 : (rup q11EdgeS004G022082E2AtanRatio) = N3.frac (67082344217) 1099511627776 := root129_rup_cert (67082344217 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS004G022082E2AtanUp = N3.frac (67082344217) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (67082344217 : Int) * 1099511627776 = (67082344217 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS004G022082E2AtanRatio) = q11EdgeS004G022082E2AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS004G022082E2AtanH0 : Rat := ((8322688437399860724555292703933301181125910571633384851678179003072201884130414625284515248279311870100025707792717 : Rat) / (3465 * 2 ^ 370))
def q11EdgeS004G022082E2AtanH1 : Rat := ((146720985862010785339926892192367940829876343457676548716035906403183623963515152610536253467 : Rat) / (3465 * 2 ^ 296))
def q11EdgeS004G022082E2AtanH2 : Rat := ((4658427764723052102904606627602420179289889476268631095587501458123197 : Rat) / (3465 * 2 ^ 222))
def q11EdgeS004G022082E2AtanH3 : Rat := ((35222422183758079389375474903730968343126361455 : Rat) / (693 * 2 ^ 148))
def q11EdgeS004G022082E2AtanH4 : Rat := ((207151306993926495998063 : Rat) / (99 * 2 ^ 74))
def q11EdgeS004G022082E2AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS004G022082E2AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS004G022082E2AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS004G022082E2AtanP1 : Rat := ((70313139148654822729 : Rat) / (1 * 2 ^ 74))
def q11EdgeS004G022082E2AtanP2 : Rat := ((4943937536938095449227328982590415007441 : Rat) / (1 * 2 ^ 148))
def q11EdgeS004G022082E2AtanP3 : Rat := ((347623767976986097853570093803378640415027137444683070926489 : Rat) / (1 * 2 ^ 222))
def q11EdgeS004G022082E2AtanP4 : Rat := ((24442518369145521904451570979959910707249973976080999681564759791135556085368481 : Rat) / (1 * 2 ^ 296))
def q11EdgeS004G022082E2AtanP5 : Rat := ((1718630195233280628110901770992722175977957065639479902373002986503840138957533026251147733699004649 : Rat) / (1 * 2 ^ 370))
def q11EdgeS004G022082E2AtanP6 : Rat := ((120842284062517465239479136212093319267175825511491224067469290748476621118416270106374398385640367832598846540841867121 : Rat) / (1 * 2 ^ 444))
theorem q11EdgeS004G022082E2AtanH6_exact : hsum (-q11EdgeS004G022082E2AtanDown ^ 2) 6 0 = q11EdgeS004G022082E2AtanH6 := by
  have hBridge1 : q11EdgeS004G022082E2AtanDown = N3.frac (8385293027) (137438953472) := rfl
  have hInt2 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (8385293027 : Int) * (8385293027 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (70313139148654822729 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS004G022082E2AtanDown * q11EdgeS004G022082E2AtanDown) = N3.frac (70313139148654822729) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G022082E2AtanDown ^ 2) = (q11EdgeS004G022082E2AtanDown * q11EdgeS004G022082E2AtanDown) := pow_two q11EdgeS004G022082E2AtanDown
  have hBridge8 : (q11EdgeS004G022082E2AtanDown ^ 2) = N3.frac (70313139148654822729) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G022082E2AtanDown ^ 2)) = N3.frac (-70313139148654822729) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (70313139148654822729) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G022082E2AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS004G022082E2AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS004G022082E2AtanH5_exact : hsum (-q11EdgeS004G022082E2AtanDown ^ 2) 5 1 = q11EdgeS004G022082E2AtanH5 := by
  have hBridge1 : q11EdgeS004G022082E2AtanDown = N3.frac (8385293027) (137438953472) := rfl
  have hInt2 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (8385293027 : Int) * (8385293027 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (70313139148654822729 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS004G022082E2AtanDown * q11EdgeS004G022082E2AtanDown) = N3.frac (70313139148654822729) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G022082E2AtanDown ^ 2) = (q11EdgeS004G022082E2AtanDown * q11EdgeS004G022082E2AtanDown) := pow_two q11EdgeS004G022082E2AtanDown
  have hBridge8 : (q11EdgeS004G022082E2AtanDown ^ 2) = N3.frac (70313139148654822729) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G022082E2AtanDown ^ 2)) = N3.frac (-70313139148654822729) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (70313139148654822729) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G022082E2AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G022082E2AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-70313139148654822729 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS004G022082E2AtanDown ^ 2)) * q11EdgeS004G022082E2AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS004G022082E2AtanDown ^ 2)) * q11EdgeS004G022082E2AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS004G022082E2AtanDown ^ 2)) * q11EdgeS004G022082E2AtanH6)) = q11EdgeS004G022082E2AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G022082E2AtanDown ^ 2) 5 0 q11EdgeS004G022082E2AtanH6 q11EdgeS004G022082E2AtanH5 q11EdgeS004G022082E2AtanH6_exact hBridge33
private theorem root158SharedFracBridge_044082c625e1057e : q11EdgeS004G022082E2AtanH4 = N3.frac (207151306993926495998063) (((99 * 2 ^ 74 : Nat) : Int)) := by simp only [q11EdgeS004G022082E2AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G022082E2AtanH4_exact : hsum (-q11EdgeS004G022082E2AtanDown ^ 2) 4 2 = q11EdgeS004G022082E2AtanH4 := by
  have hBridge1 : q11EdgeS004G022082E2AtanDown = N3.frac (8385293027) (137438953472) := rfl
  have hInt2 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (8385293027 : Int) * (8385293027 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (70313139148654822729 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS004G022082E2AtanDown * q11EdgeS004G022082E2AtanDown) = N3.frac (70313139148654822729) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G022082E2AtanDown ^ 2) = (q11EdgeS004G022082E2AtanDown * q11EdgeS004G022082E2AtanDown) := pow_two q11EdgeS004G022082E2AtanDown
  have hBridge8 : (q11EdgeS004G022082E2AtanDown ^ 2) = N3.frac (70313139148654822729) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G022082E2AtanDown ^ 2)) = N3.frac (-70313139148654822729) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (70313139148654822729) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G022082E2AtanH4 = N3.frac (207151306993926495998063) (((99 * 2 ^ 74 : Nat) : Int)) := root158SharedFracBridge_044082c625e1057e
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G022082E2AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-70313139148654822729 : Int) * (1 : Int) * (((11 * 2 ^ 74 : Nat) : Int) : Int) = (-70313139148654822729 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS004G022082E2AtanDown ^ 2)) * q11EdgeS004G022082E2AtanH5) = N3.frac (-70313139148654822729) (((11 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 74 : Nat) : Int) + (-70313139148654822729 : Int) * 9) * (((99 * 2 ^ 74 : Nat) : Int) : Int) = (207151306993926495998063 : Int) * 9 * ((11 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS004G022082E2AtanDown ^ 2)) * q11EdgeS004G022082E2AtanH5)) = N3.frac (207151306993926495998063) (((99 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (207151306993926495998063 : Int) * ((99 * 2 ^ 74 : Nat) : Int) = (207151306993926495998063 : Int) * ((99 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS004G022082E2AtanDown ^ 2)) * q11EdgeS004G022082E2AtanH5)) = q11EdgeS004G022082E2AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G022082E2AtanDown ^ 2) 4 1 q11EdgeS004G022082E2AtanH5 q11EdgeS004G022082E2AtanH4 q11EdgeS004G022082E2AtanH5_exact hBridge33
private theorem root158SharedFracBridge_e5dfa88d12e22c06 : q11EdgeS004G022082E2AtanH3 = N3.frac (35222422183758079389375474903730968343126361455) (((693 * 2 ^ 148 : Nat) : Int)) := by simp only [q11EdgeS004G022082E2AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G022082E2AtanH3_exact : hsum (-q11EdgeS004G022082E2AtanDown ^ 2) 3 3 = q11EdgeS004G022082E2AtanH3 := by
  have hBridge1 : q11EdgeS004G022082E2AtanDown = N3.frac (8385293027) (137438953472) := rfl
  have hInt2 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (8385293027 : Int) * (8385293027 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (70313139148654822729 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS004G022082E2AtanDown * q11EdgeS004G022082E2AtanDown) = N3.frac (70313139148654822729) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G022082E2AtanDown ^ 2) = (q11EdgeS004G022082E2AtanDown * q11EdgeS004G022082E2AtanDown) := pow_two q11EdgeS004G022082E2AtanDown
  have hBridge8 : (q11EdgeS004G022082E2AtanDown ^ 2) = N3.frac (70313139148654822729) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G022082E2AtanDown ^ 2)) = N3.frac (-70313139148654822729) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (70313139148654822729) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G022082E2AtanH3 = N3.frac (35222422183758079389375474903730968343126361455) (((693 * 2 ^ 148 : Nat) : Int)) := root158SharedFracBridge_e5dfa88d12e22c06
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G022082E2AtanH4 = N3.frac (207151306993926495998063) (((99 * 2 ^ 74 : Nat) : Int)) := root158SharedFracBridge_044082c625e1057e
  have hInt20 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-70313139148654822729 : Int) * (207151306993926495998063 : Int) * (((99 * 2 ^ 148 : Nat) : Int) : Int) = (-14565458673489666688157548592005183192373927 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * ((99 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G022082E2AtanDown ^ 2)) * q11EdgeS004G022082E2AtanH4) = N3.frac (-14565458673489666688157548592005183192373927) (((99 * 2 ^ 148 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 148 : Nat) : Int) + (-14565458673489666688157548592005183192373927 : Int) * 7) * (((693 * 2 ^ 148 : Nat) : Int) : Int) = (35222422183758079389375474903730968343126361455 : Int) * 7 * ((99 * 2 ^ 148 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS004G022082E2AtanDown ^ 2)) * q11EdgeS004G022082E2AtanH4)) = N3.frac (35222422183758079389375474903730968343126361455) (((693 * 2 ^ 148 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (35222422183758079389375474903730968343126361455 : Int) * ((693 * 2 ^ 148 : Nat) : Int) = (35222422183758079389375474903730968343126361455 : Int) * ((693 * 2 ^ 148 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS004G022082E2AtanDown ^ 2)) * q11EdgeS004G022082E2AtanH4)) = q11EdgeS004G022082E2AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G022082E2AtanDown ^ 2) 3 2 q11EdgeS004G022082E2AtanH4 q11EdgeS004G022082E2AtanH3 q11EdgeS004G022082E2AtanH4_exact hBridge33
private theorem root158SharedFracBridge_b6da3a2940497b80 : q11EdgeS004G022082E2AtanH2 = N3.frac (4658427764723052102904606627602420179289889476268631095587501458123197) (((3465 * 2 ^ 222 : Nat) : Int)) := by simp only [q11EdgeS004G022082E2AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G022082E2AtanH2_exact : hsum (-q11EdgeS004G022082E2AtanDown ^ 2) 2 4 = q11EdgeS004G022082E2AtanH2 := by
  have hBridge1 : q11EdgeS004G022082E2AtanDown = N3.frac (8385293027) (137438953472) := rfl
  have hInt2 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (8385293027 : Int) * (8385293027 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (70313139148654822729 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS004G022082E2AtanDown * q11EdgeS004G022082E2AtanDown) = N3.frac (70313139148654822729) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G022082E2AtanDown ^ 2) = (q11EdgeS004G022082E2AtanDown * q11EdgeS004G022082E2AtanDown) := pow_two q11EdgeS004G022082E2AtanDown
  have hBridge8 : (q11EdgeS004G022082E2AtanDown ^ 2) = N3.frac (70313139148654822729) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G022082E2AtanDown ^ 2)) = N3.frac (-70313139148654822729) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (70313139148654822729) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G022082E2AtanH2 = N3.frac (4658427764723052102904606627602420179289889476268631095587501458123197) (((3465 * 2 ^ 222 : Nat) : Int)) := root158SharedFracBridge_b6da3a2940497b80
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G022082E2AtanH3 = N3.frac (35222422183758079389375474903730968343126361455) (((693 * 2 ^ 148 : Nat) : Int)) := root158SharedFracBridge_e5dfa88d12e22c06
  have hInt20 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-70313139148654822729 : Int) * (35222422183758079389375474903730968343126361455 : Int) * (((693 * 2 ^ 222 : Nat) : Int) : Int) = (-2476599072159248304290747244746166983549158987304617352739803510695 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * ((693 * 2 ^ 148 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G022082E2AtanDown ^ 2)) * q11EdgeS004G022082E2AtanH3) = N3.frac (-2476599072159248304290747244746166983549158987304617352739803510695) (((693 * 2 ^ 222 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 222 : Nat) : Int) + (-2476599072159248304290747244746166983549158987304617352739803510695 : Int) * 5) * (((3465 * 2 ^ 222 : Nat) : Int) : Int) = (4658427764723052102904606627602420179289889476268631095587501458123197 : Int) * 5 * ((693 * 2 ^ 222 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS004G022082E2AtanDown ^ 2)) * q11EdgeS004G022082E2AtanH3)) = N3.frac (4658427764723052102904606627602420179289889476268631095587501458123197) (((3465 * 2 ^ 222 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (4658427764723052102904606627602420179289889476268631095587501458123197 : Int) * ((3465 * 2 ^ 222 : Nat) : Int) = (4658427764723052102904606627602420179289889476268631095587501458123197 : Int) * ((3465 * 2 ^ 222 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS004G022082E2AtanDown ^ 2)) * q11EdgeS004G022082E2AtanH3)) = q11EdgeS004G022082E2AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G022082E2AtanDown ^ 2) 2 3 q11EdgeS004G022082E2AtanH3 q11EdgeS004G022082E2AtanH2 q11EdgeS004G022082E2AtanH3_exact hBridge33
private theorem root158SharedFracBridge_02d9ed32c1080c1a : q11EdgeS004G022082E2AtanH1 = N3.frac (146720985862010785339926892192367940829876343457676548716035906403183623963515152610536253467) (((3465 * 2 ^ 296 : Nat) : Int)) := by simp only [q11EdgeS004G022082E2AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G022082E2AtanH1_exact : hsum (-q11EdgeS004G022082E2AtanDown ^ 2) 1 5 = q11EdgeS004G022082E2AtanH1 := by
  have hBridge1 : q11EdgeS004G022082E2AtanDown = N3.frac (8385293027) (137438953472) := rfl
  have hInt2 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (8385293027 : Int) * (8385293027 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (70313139148654822729 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS004G022082E2AtanDown * q11EdgeS004G022082E2AtanDown) = N3.frac (70313139148654822729) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G022082E2AtanDown ^ 2) = (q11EdgeS004G022082E2AtanDown * q11EdgeS004G022082E2AtanDown) := pow_two q11EdgeS004G022082E2AtanDown
  have hBridge8 : (q11EdgeS004G022082E2AtanDown ^ 2) = N3.frac (70313139148654822729) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G022082E2AtanDown ^ 2)) = N3.frac (-70313139148654822729) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (70313139148654822729) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G022082E2AtanH1 = N3.frac (146720985862010785339926892192367940829876343457676548716035906403183623963515152610536253467) (((3465 * 2 ^ 296 : Nat) : Int)) := root158SharedFracBridge_02d9ed32c1080c1a
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G022082E2AtanH2 = N3.frac (4658427764723052102904606627602420179289889476268631095587501458123197) (((3465 * 2 ^ 222 : Nat) : Int)) := root158SharedFracBridge_b6da3a2940497b80
  have hInt20 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-70313139148654822729 : Int) * (4658427764723052102904606627602420179289889476268631095587501458123197 : Int) * (((3465 * 2 ^ 296 : Nat) : Int) : Int) = (-327548679634929012576530939684045171026531210083224376760482284585776113150715867077744613 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * ((3465 * 2 ^ 222 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G022082E2AtanDown ^ 2)) * q11EdgeS004G022082E2AtanH2) = N3.frac (-327548679634929012576530939684045171026531210083224376760482284585776113150715867077744613) (((3465 * 2 ^ 296 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 296 : Nat) : Int) + (-327548679634929012576530939684045171026531210083224376760482284585776113150715867077744613 : Int) * 3) * (((3465 * 2 ^ 296 : Nat) : Int) : Int) = (146720985862010785339926892192367940829876343457676548716035906403183623963515152610536253467 : Int) * 3 * ((3465 * 2 ^ 296 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS004G022082E2AtanDown ^ 2)) * q11EdgeS004G022082E2AtanH2)) = N3.frac (146720985862010785339926892192367940829876343457676548716035906403183623963515152610536253467) (((3465 * 2 ^ 296 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (146720985862010785339926892192367940829876343457676548716035906403183623963515152610536253467 : Int) * ((3465 * 2 ^ 296 : Nat) : Int) = (146720985862010785339926892192367940829876343457676548716035906403183623963515152610536253467 : Int) * ((3465 * 2 ^ 296 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS004G022082E2AtanDown ^ 2)) * q11EdgeS004G022082E2AtanH2)) = q11EdgeS004G022082E2AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G022082E2AtanDown ^ 2) 1 4 q11EdgeS004G022082E2AtanH2 q11EdgeS004G022082E2AtanH1 q11EdgeS004G022082E2AtanH2_exact hBridge33
private theorem root158SharedFracBridge_527d6ff09bf819ad : q11EdgeS004G022082E2AtanH0 = N3.frac (8322688437399860724555292703933301181125910571633384851678179003072201884130414625284515248279311870100025707792717) (((3465 * 2 ^ 370 : Nat) : Int)) := by simp only [q11EdgeS004G022082E2AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G022082E2AtanH0_exact : hsum (-q11EdgeS004G022082E2AtanDown ^ 2) 0 6 = q11EdgeS004G022082E2AtanH0 := by
  have hBridge1 : q11EdgeS004G022082E2AtanDown = N3.frac (8385293027) (137438953472) := rfl
  have hInt2 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (8385293027 : Int) * (8385293027 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (70313139148654822729 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS004G022082E2AtanDown * q11EdgeS004G022082E2AtanDown) = N3.frac (70313139148654822729) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G022082E2AtanDown ^ 2) = (q11EdgeS004G022082E2AtanDown * q11EdgeS004G022082E2AtanDown) := pow_two q11EdgeS004G022082E2AtanDown
  have hBridge8 : (q11EdgeS004G022082E2AtanDown ^ 2) = N3.frac (70313139148654822729) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G022082E2AtanDown ^ 2)) = N3.frac (-70313139148654822729) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (70313139148654822729) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G022082E2AtanH0 = N3.frac (8322688437399860724555292703933301181125910571633384851678179003072201884130414625284515248279311870100025707792717) (((3465 * 2 ^ 370 : Nat) : Int)) := root158SharedFracBridge_527d6ff09bf819ad
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G022082E2AtanH1 = N3.frac (146720985862010785339926892192367940829876343457676548716035906403183623963515152610536253467) (((3465 * 2 ^ 296 : Nat) : Int)) := root158SharedFracBridge_02d9ed32c1080c1a
  have hInt20 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-70313139148654822729 : Int) * (146720985862010785339926892192367940829876343457676548716035906403183623963515152610536253467 : Int) * (((3465 * 2 ^ 370 : Nat) : Int) : Int) = (-10316413094943381313046770370752885927391221101159380770602530479520890420234469475642989829589051249764696651443 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * ((3465 * 2 ^ 296 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G022082E2AtanDown ^ 2)) * q11EdgeS004G022082E2AtanH1) = N3.frac (-10316413094943381313046770370752885927391221101159380770602530479520890420234469475642989829589051249764696651443) (((3465 * 2 ^ 370 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 370 : Nat) : Int) + (-10316413094943381313046770370752885927391221101159380770602530479520890420234469475642989829589051249764696651443 : Int) * 1) * (((3465 * 2 ^ 370 : Nat) : Int) : Int) = (8322688437399860724555292703933301181125910571633384851678179003072201884130414625284515248279311870100025707792717 : Int) * 1 * ((3465 * 2 ^ 370 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS004G022082E2AtanDown ^ 2)) * q11EdgeS004G022082E2AtanH1)) = N3.frac (8322688437399860724555292703933301181125910571633384851678179003072201884130414625284515248279311870100025707792717) (((3465 * 2 ^ 370 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (8322688437399860724555292703933301181125910571633384851678179003072201884130414625284515248279311870100025707792717 : Int) * ((3465 * 2 ^ 370 : Nat) : Int) = (8322688437399860724555292703933301181125910571633384851678179003072201884130414625284515248279311870100025707792717 : Int) * ((3465 * 2 ^ 370 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS004G022082E2AtanDown ^ 2)) * q11EdgeS004G022082E2AtanH1)) = q11EdgeS004G022082E2AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G022082E2AtanDown ^ 2) 0 5 q11EdgeS004G022082E2AtanH1 q11EdgeS004G022082E2AtanH0 q11EdgeS004G022082E2AtanH1_exact hBridge33
theorem q11EdgeS004G022082E2AtanP0_exact : (q11EdgeS004G022082E2AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS004G022082E2AtanP0 := by
  have hBridge1 : q11EdgeS004G022082E2AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS004G022082E2AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_fabbf170e7b0ff51 : q11EdgeS004G022082E2AtanP1 = N3.frac (70313139148654822729) (((1 * 2 ^ 74 : Nat) : Int)) := by simp only [q11EdgeS004G022082E2AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G022082E2AtanP1_exact : (q11EdgeS004G022082E2AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS004G022082E2AtanP1 := by
  have hBridge1 : q11EdgeS004G022082E2AtanP1 = N3.frac (70313139148654822729) (((1 * 2 ^ 74 : Nat) : Int)) := root158SharedFracBridge_fabbf170e7b0ff51
  have hBridge2 : q11EdgeS004G022082E2AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS004G022082E2AtanDown = N3.frac (8385293027) (137438953472) := rfl
  have hInt4 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (8385293027 : Int) * (8385293027 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (70313139148654822729 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge8 : (q11EdgeS004G022082E2AtanDown * q11EdgeS004G022082E2AtanDown) = N3.frac (70313139148654822729) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G022082E2AtanDown ^ 2) = (q11EdgeS004G022082E2AtanDown * q11EdgeS004G022082E2AtanDown) := pow_two q11EdgeS004G022082E2AtanDown
  have hBridge10 : (q11EdgeS004G022082E2AtanDown ^ 2) = N3.frac (70313139148654822729) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (70313139148654822729 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (70313139148654822729 : Int) * 1 * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G022082E2AtanP0 * (q11EdgeS004G022082E2AtanDown ^ 2)) = N3.frac (70313139148654822729) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (70313139148654822729 : Int) * ((1 * 2 ^ 74 : Nat) : Int) = (70313139148654822729 : Int) * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G022082E2AtanP0 * (q11EdgeS004G022082E2AtanDown ^ 2)) = q11EdgeS004G022082E2AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G022082E2AtanDown ^ 2) 0 q11EdgeS004G022082E2AtanP0 q11EdgeS004G022082E2AtanP1 q11EdgeS004G022082E2AtanP0_exact hBridge19
private theorem root158SharedFracBridge_79c32d830ad2dcc6 : q11EdgeS004G022082E2AtanP2 = N3.frac (4943937536938095449227328982590415007441) (((1 * 2 ^ 148 : Nat) : Int)) := by simp only [q11EdgeS004G022082E2AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G022082E2AtanP2_exact : (q11EdgeS004G022082E2AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS004G022082E2AtanP2 := by
  have hBridge1 : q11EdgeS004G022082E2AtanP2 = N3.frac (4943937536938095449227328982590415007441) (((1 * 2 ^ 148 : Nat) : Int)) := root158SharedFracBridge_79c32d830ad2dcc6
  have hBridge2 : q11EdgeS004G022082E2AtanP1 = N3.frac (70313139148654822729) (((1 * 2 ^ 74 : Nat) : Int)) := root158SharedFracBridge_fabbf170e7b0ff51
  have hBridge3 : q11EdgeS004G022082E2AtanDown = N3.frac (8385293027) (137438953472) := rfl
  have hInt4 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (8385293027 : Int) * (8385293027 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (70313139148654822729 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge8 : (q11EdgeS004G022082E2AtanDown * q11EdgeS004G022082E2AtanDown) = N3.frac (70313139148654822729) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G022082E2AtanDown ^ 2) = (q11EdgeS004G022082E2AtanDown * q11EdgeS004G022082E2AtanDown) := pow_two q11EdgeS004G022082E2AtanDown
  have hBridge10 : (q11EdgeS004G022082E2AtanDown ^ 2) = N3.frac (70313139148654822729) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (70313139148654822729 : Int) * (70313139148654822729 : Int) * (((1 * 2 ^ 148 : Nat) : Int) : Int) = (4943937536938095449227328982590415007441 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G022082E2AtanP1 * (q11EdgeS004G022082E2AtanDown ^ 2)) = N3.frac (4943937536938095449227328982590415007441) (((1 * 2 ^ 148 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (4943937536938095449227328982590415007441 : Int) * ((1 * 2 ^ 148 : Nat) : Int) = (4943937536938095449227328982590415007441 : Int) * ((1 * 2 ^ 148 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G022082E2AtanP1 * (q11EdgeS004G022082E2AtanDown ^ 2)) = q11EdgeS004G022082E2AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G022082E2AtanDown ^ 2) 1 q11EdgeS004G022082E2AtanP1 q11EdgeS004G022082E2AtanP2 q11EdgeS004G022082E2AtanP1_exact hBridge19
private theorem root158SharedFracBridge_49110378243ec785 : q11EdgeS004G022082E2AtanP3 = N3.frac (347623767976986097853570093803378640415027137444683070926489) (((1 * 2 ^ 222 : Nat) : Int)) := by simp only [q11EdgeS004G022082E2AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G022082E2AtanP3_exact : (q11EdgeS004G022082E2AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS004G022082E2AtanP3 := by
  have hBridge1 : q11EdgeS004G022082E2AtanP3 = N3.frac (347623767976986097853570093803378640415027137444683070926489) (((1 * 2 ^ 222 : Nat) : Int)) := root158SharedFracBridge_49110378243ec785
  have hBridge2 : q11EdgeS004G022082E2AtanP2 = N3.frac (4943937536938095449227328982590415007441) (((1 * 2 ^ 148 : Nat) : Int)) := root158SharedFracBridge_79c32d830ad2dcc6
  have hBridge3 : q11EdgeS004G022082E2AtanDown = N3.frac (8385293027) (137438953472) := rfl
  have hInt4 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (8385293027 : Int) * (8385293027 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (70313139148654822729 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge8 : (q11EdgeS004G022082E2AtanDown * q11EdgeS004G022082E2AtanDown) = N3.frac (70313139148654822729) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G022082E2AtanDown ^ 2) = (q11EdgeS004G022082E2AtanDown * q11EdgeS004G022082E2AtanDown) := pow_two q11EdgeS004G022082E2AtanDown
  have hBridge10 : (q11EdgeS004G022082E2AtanDown ^ 2) = N3.frac (70313139148654822729) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (4943937536938095449227328982590415007441 : Int) * (70313139148654822729 : Int) * (((1 * 2 ^ 222 : Nat) : Int) : Int) = (347623767976986097853570093803378640415027137444683070926489 : Int) * ((1 * 2 ^ 148 : Nat) : Int) * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G022082E2AtanP2 * (q11EdgeS004G022082E2AtanDown ^ 2)) = N3.frac (347623767976986097853570093803378640415027137444683070926489) (((1 * 2 ^ 222 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (347623767976986097853570093803378640415027137444683070926489 : Int) * ((1 * 2 ^ 222 : Nat) : Int) = (347623767976986097853570093803378640415027137444683070926489 : Int) * ((1 * 2 ^ 222 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G022082E2AtanP2 * (q11EdgeS004G022082E2AtanDown ^ 2)) = q11EdgeS004G022082E2AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G022082E2AtanDown ^ 2) 2 q11EdgeS004G022082E2AtanP2 q11EdgeS004G022082E2AtanP3 q11EdgeS004G022082E2AtanP2_exact hBridge19
private theorem root158SharedFracBridge_f02411d923716640 : q11EdgeS004G022082E2AtanP4 = N3.frac (24442518369145521904451570979959910707249973976080999681564759791135556085368481) (((1 * 2 ^ 296 : Nat) : Int)) := by simp only [q11EdgeS004G022082E2AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G022082E2AtanP4_exact : (q11EdgeS004G022082E2AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS004G022082E2AtanP4 := by
  have hBridge1 : q11EdgeS004G022082E2AtanP4 = N3.frac (24442518369145521904451570979959910707249973976080999681564759791135556085368481) (((1 * 2 ^ 296 : Nat) : Int)) := root158SharedFracBridge_f02411d923716640
  have hBridge2 : q11EdgeS004G022082E2AtanP3 = N3.frac (347623767976986097853570093803378640415027137444683070926489) (((1 * 2 ^ 222 : Nat) : Int)) := root158SharedFracBridge_49110378243ec785
  have hBridge3 : q11EdgeS004G022082E2AtanDown = N3.frac (8385293027) (137438953472) := rfl
  have hInt4 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (8385293027 : Int) * (8385293027 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (70313139148654822729 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge8 : (q11EdgeS004G022082E2AtanDown * q11EdgeS004G022082E2AtanDown) = N3.frac (70313139148654822729) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G022082E2AtanDown ^ 2) = (q11EdgeS004G022082E2AtanDown * q11EdgeS004G022082E2AtanDown) := pow_two q11EdgeS004G022082E2AtanDown
  have hBridge10 : (q11EdgeS004G022082E2AtanDown ^ 2) = N3.frac (70313139148654822729) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (347623767976986097853570093803378640415027137444683070926489 : Int) * (70313139148654822729 : Int) * (((1 * 2 ^ 296 : Nat) : Int) : Int) = (24442518369145521904451570979959910707249973976080999681564759791135556085368481 : Int) * ((1 * 2 ^ 222 : Nat) : Int) * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G022082E2AtanP3 * (q11EdgeS004G022082E2AtanDown ^ 2)) = N3.frac (24442518369145521904451570979959910707249973976080999681564759791135556085368481) (((1 * 2 ^ 296 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (24442518369145521904451570979959910707249973976080999681564759791135556085368481 : Int) * ((1 * 2 ^ 296 : Nat) : Int) = (24442518369145521904451570979959910707249973976080999681564759791135556085368481 : Int) * ((1 * 2 ^ 296 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G022082E2AtanP3 * (q11EdgeS004G022082E2AtanDown ^ 2)) = q11EdgeS004G022082E2AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G022082E2AtanDown ^ 2) 3 q11EdgeS004G022082E2AtanP3 q11EdgeS004G022082E2AtanP4 q11EdgeS004G022082E2AtanP3_exact hBridge19
private theorem root158SharedFracBridge_4c84efc11f45e92d : q11EdgeS004G022082E2AtanP5 = N3.frac (1718630195233280628110901770992722175977957065639479902373002986503840138957533026251147733699004649) (((1 * 2 ^ 370 : Nat) : Int)) := by simp only [q11EdgeS004G022082E2AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G022082E2AtanP5_exact : (q11EdgeS004G022082E2AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS004G022082E2AtanP5 := by
  have hBridge1 : q11EdgeS004G022082E2AtanP5 = N3.frac (1718630195233280628110901770992722175977957065639479902373002986503840138957533026251147733699004649) (((1 * 2 ^ 370 : Nat) : Int)) := root158SharedFracBridge_4c84efc11f45e92d
  have hBridge2 : q11EdgeS004G022082E2AtanP4 = N3.frac (24442518369145521904451570979959910707249973976080999681564759791135556085368481) (((1 * 2 ^ 296 : Nat) : Int)) := root158SharedFracBridge_f02411d923716640
  have hBridge3 : q11EdgeS004G022082E2AtanDown = N3.frac (8385293027) (137438953472) := rfl
  have hInt4 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (8385293027 : Int) * (8385293027 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (70313139148654822729 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge8 : (q11EdgeS004G022082E2AtanDown * q11EdgeS004G022082E2AtanDown) = N3.frac (70313139148654822729) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G022082E2AtanDown ^ 2) = (q11EdgeS004G022082E2AtanDown * q11EdgeS004G022082E2AtanDown) := pow_two q11EdgeS004G022082E2AtanDown
  have hBridge10 : (q11EdgeS004G022082E2AtanDown ^ 2) = N3.frac (70313139148654822729) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (24442518369145521904451570979959910707249973976080999681564759791135556085368481 : Int) * (70313139148654822729 : Int) * (((1 * 2 ^ 370 : Nat) : Int) : Int) = (1718630195233280628110901770992722175977957065639479902373002986503840138957533026251147733699004649 : Int) * ((1 * 2 ^ 296 : Nat) : Int) * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G022082E2AtanP4 * (q11EdgeS004G022082E2AtanDown ^ 2)) = N3.frac (1718630195233280628110901770992722175977957065639479902373002986503840138957533026251147733699004649) (((1 * 2 ^ 370 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1718630195233280628110901770992722175977957065639479902373002986503840138957533026251147733699004649 : Int) * ((1 * 2 ^ 370 : Nat) : Int) = (1718630195233280628110901770992722175977957065639479902373002986503840138957533026251147733699004649 : Int) * ((1 * 2 ^ 370 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G022082E2AtanP4 * (q11EdgeS004G022082E2AtanDown ^ 2)) = q11EdgeS004G022082E2AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G022082E2AtanDown ^ 2) 4 q11EdgeS004G022082E2AtanP4 q11EdgeS004G022082E2AtanP5 q11EdgeS004G022082E2AtanP4_exact hBridge19
private theorem root158SharedFracBridge_ed7581eb4519792c : q11EdgeS004G022082E2AtanP6 = N3.frac (120842284062517465239479136212093319267175825511491224067469290748476621118416270106374398385640367832598846540841867121) (((1 * 2 ^ 444 : Nat) : Int)) := by simp only [q11EdgeS004G022082E2AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G022082E2AtanP6_exact : (q11EdgeS004G022082E2AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS004G022082E2AtanP6 := by
  have hBridge1 : q11EdgeS004G022082E2AtanP6 = N3.frac (120842284062517465239479136212093319267175825511491224067469290748476621118416270106374398385640367832598846540841867121) (((1 * 2 ^ 444 : Nat) : Int)) := root158SharedFracBridge_ed7581eb4519792c
  have hBridge2 : q11EdgeS004G022082E2AtanP5 = N3.frac (1718630195233280628110901770992722175977957065639479902373002986503840138957533026251147733699004649) (((1 * 2 ^ 370 : Nat) : Int)) := root158SharedFracBridge_4c84efc11f45e92d
  have hBridge3 : q11EdgeS004G022082E2AtanDown = N3.frac (8385293027) (137438953472) := rfl
  have hInt4 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (8385293027 : Int) * (8385293027 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (70313139148654822729 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge8 : (q11EdgeS004G022082E2AtanDown * q11EdgeS004G022082E2AtanDown) = N3.frac (70313139148654822729) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G022082E2AtanDown ^ 2) = (q11EdgeS004G022082E2AtanDown * q11EdgeS004G022082E2AtanDown) := pow_two q11EdgeS004G022082E2AtanDown
  have hBridge10 : (q11EdgeS004G022082E2AtanDown ^ 2) = N3.frac (70313139148654822729) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 444 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 444 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1718630195233280628110901770992722175977957065639479902373002986503840138957533026251147733699004649 : Int) * (70313139148654822729 : Int) * (((1 * 2 ^ 444 : Nat) : Int) : Int) = (120842284062517465239479136212093319267175825511491224067469290748476621118416270106374398385640367832598846540841867121 : Int) * ((1 * 2 ^ 370 : Nat) : Int) * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G022082E2AtanP5 * (q11EdgeS004G022082E2AtanDown ^ 2)) = N3.frac (120842284062517465239479136212093319267175825511491224067469290748476621118416270106374398385640367832598846540841867121) (((1 * 2 ^ 444 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 444 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 444 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 444 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 444 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (120842284062517465239479136212093319267175825511491224067469290748476621118416270106374398385640367832598846540841867121 : Int) * ((1 * 2 ^ 444 : Nat) : Int) = (120842284062517465239479136212093319267175825511491224067469290748476621118416270106374398385640367832598846540841867121 : Int) * ((1 * 2 ^ 444 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G022082E2AtanP5 * (q11EdgeS004G022082E2AtanDown ^ 2)) = q11EdgeS004G022082E2AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G022082E2AtanDown ^ 2) 5 q11EdgeS004G022082E2AtanP5 q11EdgeS004G022082E2AtanP6 q11EdgeS004G022082E2AtanP5_exact hBridge19
def q11EdgeS004G022082E2AtanSeries : QI := ⟨((17137399155037409500150816313190101224049664721534006274544185279195646990541839485128349416556762078013370369672741454705519306352559359177819054773 : Rat) / (45045 * 2 ^ 481)), ((17137399155293201290554876864080174656464153861594487669087690706238088044478043689723233262297400157186646299295231366976767989534644395937590254923 : Rat) / (45045 * 2 ^ 481))⟩
def q11EdgeS004G022082E2AtanShifted : QI := ⟨((17137399155037409500150816313190101224049664721534006274544185279195646990541839485128349416556762078013370369672741454705519306352559359177819054773 : Rat) / (45045 * 2 ^ 481)), ((17137399155293201290554876864080174656464153861594487669087690706238088044478043689723233262297400157186646299295231366976767989534644395937590254923 : Rat) / (45045 * 2 ^ 481))⟩
def q11EdgeS004G022082E2AtanPositive : QI := ⟨((17137399155037409500150816313190101224049664721534006274544185279195646990541839485128349416556762078013370369672741454705519306352559359177819054773 : Rat) / (45045 * 2 ^ 481)), ((17137399155293201290554876864080174656464153861594487669087690706238088044478043689723233262297400157186646299295231366976767989534644395937590254923 : Rat) / (45045 * 2 ^ 481))⟩
def q11EdgeS004G022082E2AtanValue : QI := ⟨((66999295041 : Rat) / 1099511627776), ((66999295043 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_38e5e7701429ee39 : q11EdgeS004G022082E2AtanSeries.lo = N3.frac (17137399155037409500150816313190101224049664721534006274544185279195646990541839485128349416556762078013370369672741454705519306352559359177819054773) (((45045 * 2 ^ 481 : Nat) : Int)) := by simp only [q11EdgeS004G022082E2AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_05419393e75aaf9a : q11EdgeS004G022082E2AtanSeries.hi = N3.frac (17137399155293201290554876864080174656464153861594487669087690706238088044478043689723233262297400157186646299295231366976767989534644395937590254923) (((45045 * 2 ^ 481 : Nat) : Int)) := by simp only [q11EdgeS004G022082E2AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G022082E2AtanSeries_exact : atser q11EdgeS004G022082E2AtanRatio = q11EdgeS004G022082E2AtanSeries := by
  refine q11Atser082_exact q11EdgeS004G022082E2AtanRatio q11EdgeS004G022082E2AtanDown q11EdgeS004G022082E2AtanUp q11EdgeS004G022082E2AtanH0 q11EdgeS004G022082E2AtanP6 q11EdgeS004G022082E2AtanSeries
    q11EdgeS004G022082E2AtanDown_exact q11EdgeS004G022082E2AtanUp_exact q11EdgeS004G022082E2AtanH0_exact q11EdgeS004G022082E2AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G022082E2AtanDown = N3.frac (8385293027) (137438953472) := rfl
  have hBridge5 : q11EdgeS004G022082E2AtanUp = N3.frac (67082344217) (1099511627776) := rfl
  have hBridge6 : q11EdgeS004G022082E2AtanH0 = N3.frac (8322688437399860724555292703933301181125910571633384851678179003072201884130414625284515248279311870100025707792717) (((3465 * 2 ^ 370 : Nat) : Int)) := root158SharedFracBridge_527d6ff09bf819ad
  have hBridge7 : q11EdgeS004G022082E2AtanP6 = N3.frac (120842284062517465239479136212093319267175825511491224067469290748476621118416270106374398385640367832598846540841867121) (((1 * 2 ^ 444 : Nat) : Int)) := root158SharedFracBridge_ed7581eb4519792c
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (137438953472 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 137438953471 rfl
  have hInt10 : (0 : Int) * 137438953472 ≤ (8385293027 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 8385293027 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS004G022082E2AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((3465 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt14 : (((3465 * 2 ^ 407 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 407 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt15 : (8385293027 : Int) * (8322688437399860724555292703933301181125910571633384851678179003072201884130414625284515248279311870100025707792717 : Int) * (((3465 * 2 ^ 407 : Nat) : Int) : Int) = (69788181320022578144384663586235885867185961925343005997184463642519146036535027716017063602471687572708075360075009421484359 : Int) * 137438953472 * ((3465 * 2 ^ 370 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS004G022082E2AtanDown * q11EdgeS004G022082E2AtanH0) = N3.frac (69788181320022578144384663586235885867185961925343005997184463642519146036535027716017063602471687572708075360075009421484359) (((3465 * 2 ^ 407 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 444 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 444 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (8385293027 : Int) * (120842284062517465239479136212093319267175825511491224067469290748476621118416270106374398385640367832598846540841867121 : Int) * (((1 * 2 ^ 481 : Nat) : Int) : Int) = (1013297961916180933338319285991249303124334199644476069544644821249836621936776891006329791034430233316406211187164379079381865267 : Int) * 137438953472 * ((1 * 2 ^ 444 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS004G022082E2AtanDown * q11EdgeS004G022082E2AtanP6) = N3.frac (1013297961916180933338319285991249303124334199644476069544644821249836621936776891006329791034430233316406211187164379079381865267) (((1 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1013297961916180933338319285991249303124334199644476069544644821249836621936776891006329791034430233316406211187164379079381865267 : Int) * 1 * (((13 * 2 ^ 481 : Nat) : Int) : Int) = (1013297961916180933338319285991249303124334199644476069544644821249836621936776891006329791034430233316406211187164379079381865267 : Int) * ((1 * 2 ^ 481 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS004G022082E2AtanDown * q11EdgeS004G022082E2AtanP6) / (13 : Rat)) = N3.frac (1013297961916180933338319285991249303124334199644476069544644821249836621936776891006329791034430233316406211187164379079381865267) (((13 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((3465 * 2 ^ 407 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 407 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt30 : (((13 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((45045 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : ((69788181320022578144384663586235885867185961925343005997184463642519146036535027716017063602471687572708075360075009421484359 : Int) * ((13 * 2 ^ 481 : Nat) : Int) - (1013297961916180933338319285991249303124334199644476069544644821249836621936776891006329791034430233316406211187164379079381865267 : Int) * ((3465 * 2 ^ 407 : Nat) : Int)) * (((45045 * 2 ^ 481 : Nat) : Int) : Int) = (17137399155037409500150816313190101224049664721534006274544185279195646990541839485128349416556762078013370369672741454705519306352559359177819054773 : Int) * ((3465 * 2 ^ 407 : Nat) : Int) * ((13 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS004G022082E2AtanDown * q11EdgeS004G022082E2AtanH0) - ((q11EdgeS004G022082E2AtanDown * q11EdgeS004G022082E2AtanP6) / (13 : Rat))) = N3.frac (17137399155037409500150816313190101224049664721534006274544185279195646990541839485128349416556762078013370369672741454705519306352559359177819054773) (((45045 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((3465 * 2 ^ 407 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 407 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt35 : (((13 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((45045 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt37 : ((69788181320022578144384663586235885867185961925343005997184463642519146036535027716017063602471687572708075360075009421484359 : Int) * ((13 * 2 ^ 481 : Nat) : Int) + (1013297961916180933338319285991249303124334199644476069544644821249836621936776891006329791034430233316406211187164379079381865267 : Int) * ((3465 * 2 ^ 407 : Nat) : Int)) * (((45045 * 2 ^ 481 : Nat) : Int) : Int) = (17137399155037416522305692392323969258602316640891676926180188815414808934930450746496139438420616751878822238274258337400562833401706379294145355083 : Int) * ((3465 * 2 ^ 407 : Nat) : Int) * ((13 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS004G022082E2AtanDown * q11EdgeS004G022082E2AtanH0) + ((q11EdgeS004G022082E2AtanDown * q11EdgeS004G022082E2AtanP6) / (13 : Rat))) = N3.frac (17137399155037416522305692392323969258602316640891676926180188815414808934930450746496139438420616751878822238274258337400562833401706379294145355083) (((45045 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((67082344217 : Int) * 137438953472 - (8385293027 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 137438953472 := rfl
  have hBridge43 : (q11EdgeS004G022082E2AtanUp - q11EdgeS004G022082E2AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((45045 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((45045 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt47 : ((17137399155037416522305692392323969258602316640891676926180188815414808934930450746496139438420616751878822238274258337400562833401706379294145355083 : Int) * 1099511627776 + (1 : Int) * ((45045 * 2 ^ 481 : Nat) : Int)) * (((45045 * 2 ^ 481 : Nat) : Int) : Int) = (17137399155293201290554876864080174656464153861594487669087690706238088044478043689723233262297400157186646299295231366976767989534644395937590254923 : Int) * ((45045 * 2 ^ 481 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS004G022082E2AtanDown * q11EdgeS004G022082E2AtanH0) + ((q11EdgeS004G022082E2AtanDown * q11EdgeS004G022082E2AtanP6) / (13 : Rat))) + (q11EdgeS004G022082E2AtanUp - q11EdgeS004G022082E2AtanDown)) = N3.frac (17137399155293201290554876864080174656464153861594487669087690706238088044478043689723233262297400157186646299295231366976767989534644395937590254923) (((45045 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS004G022082E2AtanSeries.lo = N3.frac (17137399155037409500150816313190101224049664721534006274544185279195646990541839485128349416556762078013370369672741454705519306352559359177819054773) (((45045 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_38e5e7701429ee39
  have hBridge52 : q11EdgeS004G022082E2AtanSeries.hi = N3.frac (17137399155293201290554876864080174656464153861594487669087690706238088044478043689723233262297400157186646299295231366976767989534644395937590254923) (((45045 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_05419393e75aaf9a
  have hInt53 : (((45045 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt54 : (((45045 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt55 : (17137399155037409500150816313190101224049664721534006274544185279195646990541839485128349416556762078013370369672741454705519306352559359177819054773 : Int) * ((45045 * 2 ^ 481 : Nat) : Int) = (17137399155037409500150816313190101224049664721534006274544185279195646990541839485128349416556762078013370369672741454705519306352559359177819054773 : Int) * ((45045 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS004G022082E2AtanDown * q11EdgeS004G022082E2AtanH0) - ((q11EdgeS004G022082E2AtanDown * q11EdgeS004G022082E2AtanP6) / (13 : Rat))) = q11EdgeS004G022082E2AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((45045 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt58 : (((45045 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt59 : (17137399155293201290554876864080174656464153861594487669087690706238088044478043689723233262297400157186646299295231366976767989534644395937590254923 : Int) * ((45045 * 2 ^ 481 : Nat) : Int) = (17137399155293201290554876864080174656464153861594487669087690706238088044478043689723233262297400157186646299295231366976767989534644395937590254923 : Int) * ((45045 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS004G022082E2AtanDown * q11EdgeS004G022082E2AtanH0) + ((q11EdgeS004G022082E2AtanDown * q11EdgeS004G022082E2AtanP6) / (13 : Rat))) + (q11EdgeS004G022082E2AtanUp - q11EdgeS004G022082E2AtanDown)) = q11EdgeS004G022082E2AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_3ef84ad5f40c4bd4 : q11EdgeS004G022082E2AtanShifted.lo = N3.frac (17137399155037409500150816313190101224049664721534006274544185279195646990541839485128349416556762078013370369672741454705519306352559359177819054773) (((45045 * 2 ^ 481 : Nat) : Int)) := by simp only [q11EdgeS004G022082E2AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_864a239b47d1c375 : q11EdgeS004G022082E2AtanShifted.hi = N3.frac (17137399155293201290554876864080174656464153861594487669087690706238088044478043689723233262297400157186646299295231366976767989534644395937590254923) (((45045 * 2 ^ 481 : Nat) : Int)) := by simp only [q11EdgeS004G022082E2AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G022082E2AtanShifted_exact : atanS q11EdgeS004G022082E2AtanReduced = q11EdgeS004G022082E2AtanShifted := by
  refine q11AtanS082_exact q11EdgeS004G022082E2AtanReduced q11EdgeS004G022082E2AtanRatio q11EdgeS004G022082E2AtanIndex q11EdgeS004G022082E2AtanSeries q11EdgeS004G022082E2AtanShifted
    q11EdgeS004G022082E2AtanIndex_exact q11EdgeS004G022082E2AtanRatio_exact q11EdgeS004G022082E2AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G022082E2AtanSeries.lo = N3.frac (17137399155037409500150816313190101224049664721534006274544185279195646990541839485128349416556762078013370369672741454705519306352559359177819054773) (((45045 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_38e5e7701429ee39
  have hBridge5 : q11EdgeS004G022082E2AtanSeries.hi = N3.frac (17137399155293201290554876864080174656464153861594487669087690706238088044478043689723233262297400157186646299295231366976767989534644395937590254923) (((45045 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_05419393e75aaf9a
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((45045 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt8 : (((45045 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt9 : ((0 : Int) * ((45045 * 2 ^ 481 : Nat) : Int) + (17137399155037409500150816313190101224049664721534006274544185279195646990541839485128349416556762078013370369672741454705519306352559359177819054773 : Int) * 1) * (((45045 * 2 ^ 481 : Nat) : Int) : Int) = (17137399155037409500150816313190101224049664721534006274544185279195646990541839485128349416556762078013370369672741454705519306352559359177819054773 : Int) * 1 * ((45045 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS004G022082E2AtanSeries.lo) = N3.frac (17137399155037409500150816313190101224049664721534006274544185279195646990541839485128349416556762078013370369672741454705519306352559359177819054773) (((45045 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((45045 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt13 : (((45045 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt14 : ((0 : Int) * ((45045 * 2 ^ 481 : Nat) : Int) + (17137399155293201290554876864080174656464153861594487669087690706238088044478043689723233262297400157186646299295231366976767989534644395937590254923 : Int) * 1) * (((45045 * 2 ^ 481 : Nat) : Int) : Int) = (17137399155293201290554876864080174656464153861594487669087690706238088044478043689723233262297400157186646299295231366976767989534644395937590254923 : Int) * 1 * ((45045 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS004G022082E2AtanSeries.hi) = N3.frac (17137399155293201290554876864080174656464153861594487669087690706238088044478043689723233262297400157186646299295231366976767989534644395937590254923) (((45045 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS004G022082E2AtanShifted.lo = N3.frac (17137399155037409500150816313190101224049664721534006274544185279195646990541839485128349416556762078013370369672741454705519306352559359177819054773) (((45045 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_3ef84ad5f40c4bd4
  have hBridge17 : q11EdgeS004G022082E2AtanShifted.hi = N3.frac (17137399155293201290554876864080174656464153861594487669087690706238088044478043689723233262297400157186646299295231366976767989534644395937590254923) (((45045 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_864a239b47d1c375
  have hInt18 : (((45045 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt19 : (((45045 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt20 : (17137399155037409500150816313190101224049664721534006274544185279195646990541839485128349416556762078013370369672741454705519306352559359177819054773 : Int) * ((45045 * 2 ^ 481 : Nat) : Int) = (17137399155037409500150816313190101224049664721534006274544185279195646990541839485128349416556762078013370369672741454705519306352559359177819054773 : Int) * ((45045 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS004G022082E2AtanSeries.lo) = q11EdgeS004G022082E2AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((45045 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt23 : (((45045 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt24 : (17137399155293201290554876864080174656464153861594487669087690706238088044478043689723233262297400157186646299295231366976767989534644395937590254923 : Int) * ((45045 * 2 ^ 481 : Nat) : Int) = (17137399155293201290554876864080174656464153861594487669087690706238088044478043689723233262297400157186646299295231366976767989534644395937590254923 : Int) * ((45045 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS004G022082E2AtanSeries.hi) = q11EdgeS004G022082E2AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS004G022082E2AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_eb872f9d7747e6ca : q11EdgeS004G022082E2AtanPositive.lo = N3.frac (17137399155037409500150816313190101224049664721534006274544185279195646990541839485128349416556762078013370369672741454705519306352559359177819054773) (((45045 * 2 ^ 481 : Nat) : Int)) := by simp only [q11EdgeS004G022082E2AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_9840ee53dbcce12b : q11EdgeS004G022082E2AtanPositive.hi = N3.frac (17137399155293201290554876864080174656464153861594487669087690706238088044478043689723233262297400157186646299295231366976767989534644395937590254923) (((45045 * 2 ^ 481 : Nat) : Int)) := by simp only [q11EdgeS004G022082E2AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G022082E2AtanPositive_exact : atanP q11EdgeS004G022082E2AtanMagnitude = q11EdgeS004G022082E2AtanPositive := by
  refine q11AtanP082_exact q11EdgeS004G022082E2AtanMagnitude q11EdgeS004G022082E2AtanReduced q11EdgeS004G022082E2AtanShifted q11EdgeS004G022082E2AtanPositive
    q11EdgeS004G022082E2AtanReduced_exact q11EdgeS004G022082E2AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G022082E2AtanMagnitude = N3.frac (281855439853229370769) (4619745136950000000000) := rfl
  have hInt5 : 0 < (4619745136950000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4619745136949999999999 rfl
  have hInt6 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt7 : (281855439853229370769 : Int) * 1 ≤ (1 : Int) * 4619745136950000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4337889697096770629231 rfl
  have hBridge8 : q11EdgeS004G022082E2AtanMagnitude ≤ (1 : Rat) := by simpa only [hBridge4, hBridge2] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS004G022082E2AtanShifted.lo = N3.frac (17137399155037409500150816313190101224049664721534006274544185279195646990541839485128349416556762078013370369672741454705519306352559359177819054773) (((45045 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_3ef84ad5f40c4bd4
  have hBridge10 : q11EdgeS004G022082E2AtanShifted.hi = N3.frac (17137399155293201290554876864080174656464153861594487669087690706238088044478043689723233262297400157186646299295231366976767989534644395937590254923) (((45045 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_864a239b47d1c375
  have hBridge11 : q11EdgeS004G022082E2AtanPositive.lo = N3.frac (17137399155037409500150816313190101224049664721534006274544185279195646990541839485128349416556762078013370369672741454705519306352559359177819054773) (((45045 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_eb872f9d7747e6ca
  have hBridge12 : q11EdgeS004G022082E2AtanPositive.hi = N3.frac (17137399155293201290554876864080174656464153861594487669087690706238088044478043689723233262297400157186646299295231366976767989534644395937590254923) (((45045 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_9840ee53dbcce12b
  have hInt13 : (((45045 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt14 : (((45045 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt15 : (17137399155037409500150816313190101224049664721534006274544185279195646990541839485128349416556762078013370369672741454705519306352559359177819054773 : Int) * ((45045 * 2 ^ 481 : Nat) : Int) = (17137399155037409500150816313190101224049664721534006274544185279195646990541839485128349416556762078013370369672741454705519306352559359177819054773 : Int) * ((45045 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge16 : q11EdgeS004G022082E2AtanShifted.lo = q11EdgeS004G022082E2AtanPositive.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (((45045 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt18 : (((45045 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt19 : (17137399155293201290554876864080174656464153861594487669087690706238088044478043689723233262297400157186646299295231366976767989534644395937590254923 : Int) * ((45045 * 2 ^ 481 : Nat) : Int) = (17137399155293201290554876864080174656464153861594487669087690706238088044478043689723233262297400157186646299295231366976767989534644395937590254923 : Int) * ((45045 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge20 : q11EdgeS004G022082E2AtanShifted.hi = q11EdgeS004G022082E2AtanPositive.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, q11AtanPFinish082, if_neg (not_lt_of_ge hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
theorem q11EdgeS004G022082E2AtanValue_exact : atanI q11EdgeS004G022082E2AtanArgument = q11EdgeS004G022082E2AtanValue := by
  refine q11AtanI082_exact q11EdgeS004G022082E2AtanArgument q11EdgeS004G022082E2AtanMagnitude q11EdgeS004G022082E2AtanPositive q11EdgeS004G022082E2AtanValue
    q11EdgeS004G022082E2AtanMagnitude_exact q11EdgeS004G022082E2AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G022082E2AtanArgument = N3.frac (281855439853229370769) (4619745136950000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (4619745136950000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4619745136949999999999 rfl
  have hInt7 : (0 : Int) * 4619745136950000000000 ≤ (281855439853229370769 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 281855439853229370769 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS004G022082E2AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS004G022082E2AtanPositive.lo = N3.frac (17137399155037409500150816313190101224049664721534006274544185279195646990541839485128349416556762078013370369672741454705519306352559359177819054773) (((45045 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_eb872f9d7747e6ca
  have hBridge10 : q11EdgeS004G022082E2AtanPositive.hi = N3.frac (17137399155293201290554876864080174656464153861594487669087690706238088044478043689723233262297400157186646299295231366976767989534644395937590254923) (((45045 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_9840ee53dbcce12b
  have hInt11 : 0 < ((45045 * 2 ^ 481) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 45045 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt12 : (66999295041 : Int) * ((45045 * 2 ^ 481 : Nat) : Int) ≤ (17137399155037409500150816313190101224049664721534006274544185279195646990541839485128349416556762078013370369672741454705519306352559359177819054773 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 128082185738959133437060334761127485991015953874041771062248121743889336793555120681584082936125006550556098973693372587186164001654623148558839185408 rfl
  have hInt13 : (17137399155037409500150816313190101224049664721534006274544185279195646990541839485128349416556762078013370369672741454705519306352559359177819054773 : Int) * 1099511627776 < ((66999295041 : Int)+1) * ((45045 * 2 ^ 481 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 153156141159008606688107759670938866493875252798645479918653328748760403156717564035054293888864985131232709251034150069464744127292458474684842770431 rfl
  have hBridge14 : (rdn q11EdgeS004G022082E2AtanPositive.lo) = N3.frac (66999295041) 1099511627776 := root129_rdn_cert (66999295041 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((45045 * 2 ^ 481) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 45045 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt16 : ((66999295043 : Int)-1) * ((45045 * 2 ^ 481 : Nat) : Int) < (17137399155293201290554876864080174656464153861594487669087690706238088044478043689723233262297400157186646299295231366976767989534644395937590254923 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 128089906679897426381104165643287609821499096406046656617871043901164493896138511836881564855833596606390791368465926820166090042096370475566752595967 rfl
  have hInt17 : (17137399155293201290554876864080174656464153861594487669087690706238088044478043689723233262297400157186646299295231366976767989534644395937590254923 : Int) * 1099511627776 ≤ (66999295043 : Int) * ((45045 * 2 ^ 481 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 153148420218070313744063928788778742663392110266640594363030406591485246054134172879756811969156395075398016856261595836484818086850711147676929359872 rfl
  have hBridge18 : (rup q11EdgeS004G022082E2AtanPositive.hi) = N3.frac (66999295043) 1099511627776 := root129_rup_cert (66999295043 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS004G022082E2AtanValue.lo = N3.frac (66999295041) (1099511627776) := rfl
  have hBridge20 : q11EdgeS004G022082E2AtanValue.hi = N3.frac (66999295043) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (66999295041 : Int) * 1099511627776 = (66999295041 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS004G022082E2AtanPositive.lo) = q11EdgeS004G022082E2AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (66999295043 : Int) * 1099511627776 = (66999295043 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS004G022082E2AtanPositive.hi) = q11EdgeS004G022082E2AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS004G022082E2 : EV := ⟨⟨((-6111243491 : Rat) / 549755813888), ((-3055621745 : Rat) / 274877906944)⟩, ⟨((-501513834229 : Rat) / 2199023255552), ((-501513834223 : Rat) / 2199023255552)⟩, ⟨((66999295041 : Rat) / 1099511627776), ((66999295043 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS004G022082E2AtU_exact : edge q11EdgeS004G022082E2U q11EdgeS004G022082Y = q11EdgeS004G022082E2 := by
  refine q11Edge082_exact q11EdgeS004G022082E2U q11EdgeS004G022082Y q11EdgeS004G022082E2LogArgument q11EdgeS004G022082E2AtanArgument q11EdgeS004G022082E2LogValue q11EdgeS004G022082E2AtanValue q11EdgeS004G022082E2
    q11EdgeS004G022082E2LogArgument_exact q11EdgeS004G022082E2AtanArgument_exact q11EdgeS004G022082E2LogValue_exact q11EdgeS004G022082E2AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G022082E2U = N3.frac (281855439853229370769) (5813945009834792405000) := rfl
  have hBridge5 : q11EdgeS004G022082Y = N3.frac (923949027390000000) (1162789001966958481) := rfl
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
  have hInt17 : 0 < (5813945009834792405000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5813945009834792404999 rfl
  have hInt18 : (0 : Int) * 5813945009834792405000 ≤ (281855439853229370769 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 281855439853229370769 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS004G022082E2U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (1162789001966958481 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1162789001966958480 rfl
  have hInt22 : (0 : Int) * 1162789001966958481 ≤ (923949027390000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 923949027390000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS004G022082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS004G022082E2LogValue.lo = N3.frac (-501513834229) (1099511627776) := rfl
  have hBridge25 : q11EdgeS004G022082E2LogValue.hi = N3.frac (-501513834223) (1099511627776) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (-501513834229 : Int) * (2199023255552 : Int) = (-501513834229 : Int) * 2 * 1099511627776 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G022082E2LogValue.lo) = N3.frac (-501513834229) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (-501513834223 : Int) * (2199023255552 : Int) = (-501513834223 : Int) * 2 * 1099511627776 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G022082E2LogValue.hi) = N3.frac (-501513834223) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS004G022082E2AtanValue.lo = N3.frac (66999295041) (1099511627776) := rfl
  have hBridge37 : q11EdgeS004G022082E2AtanValue.hi = N3.frac (66999295043) (1099511627776) := rfl
  have hInt38 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((-501513834229 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-2700537089781 : Int) * 2199023255552 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G022082E2LogValue.lo) - (1 : Rat)) = N3.frac (-2700537089781) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (5813945009834792405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (12785000283127209852121183682560000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (281855439853229370769 : Int) * (-2700537089781 : Int) * (12785000283127209852121183682560000 : Int) = (-761161069280183730711189090011589 : Int) * 5813945009834792405000 * 2199023255552 := rfl
  have hBridge47 : (q11EdgeS004G022082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G022082E2LogValue.lo) - (1 : Rat))) = N3.frac (-761161069280183730711189090011589) (12785000283127209852121183682560000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (1162789001966958481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (9988281471193132696969674752 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (923949027390000000 : Int) * (66999295041 : Int) * (9988281471193132696969674752 : Int) = (483624480382403126351484375 : Int) * 1162789001966958481 * 1099511627776 := rfl
  have hBridge52 : (q11EdgeS004G022082Y * q11EdgeS004G022082E2AtanValue.lo) = N3.frac (483624480382403126351484375) (9988281471193132696969674752) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (12785000283127209852121183682560000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (9988281471193132696969674752 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (12785000283127209852121183682560000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-761161069280183730711189090011589 : Int) * 9988281471193132696969674752 + (483624480382403126351484375 : Int) * 12785000283127209852121183682560000) * (12785000283127209852121183682560000 : Int) = (-142121734390707728981289090011589 : Int) * 12785000283127209852121183682560000 * 9988281471193132696969674752 := rfl
  have hBridge57 : ((q11EdgeS004G022082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G022082E2LogValue.lo) - (1 : Rat))) + (q11EdgeS004G022082Y * q11EdgeS004G022082E2AtanValue.lo)) = N3.frac (-142121734390707728981289090011589) (12785000283127209852121183682560000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((-501513834223 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-2700537089775 : Int) * 2199023255552 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G022082E2LogValue.hi) - (1 : Rat)) = N3.frac (-2700537089775) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (5813945009834792405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (511400011325088394084847347302400 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (281855439853229370769 : Int) * (-2700537089775 : Int) * (511400011325088394084847347302400 : Int) = (-30446442771139703922882788551479 : Int) * 5813945009834792405000 * 2199023255552 := rfl
  have hBridge67 : (q11EdgeS004G022082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G022082E2LogValue.hi) - (1 : Rat))) = N3.frac (-30446442771139703922882788551479) (511400011325088394084847347302400) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (1162789001966958481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (9988281471193132696969674752 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (923949027390000000 : Int) * (66999295043 : Int) * (9988281471193132696969674752 : Int) = (483624480396839829904453125 : Int) * 1162789001966958481 * 1099511627776 := rfl
  have hBridge72 : (q11EdgeS004G022082Y * q11EdgeS004G022082E2AtanValue.hi) = N3.frac (483624480396839829904453125) (9988281471193132696969674752) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (511400011325088394084847347302400 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (9988281471193132696969674752 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (511400011325088394084847347302400 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-30446442771139703922882788551479 : Int) * 9988281471193132696969674752 + (483624480396839829904453125 : Int) * 511400011325088394084847347302400) * (511400011325088394084847347302400 : Int) = (-5684869374821504631774788551479 : Int) * 511400011325088394084847347302400 * 9988281471193132696969674752 := rfl
  have hBridge77 : ((q11EdgeS004G022082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G022082E2LogValue.hi) - (1 : Rat))) + (q11EdgeS004G022082Y * q11EdgeS004G022082E2AtanValue.hi)) = N3.frac (-5684869374821504631774788551479) (511400011325088394084847347302400) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (12785000283127209852121183682560000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-12222486982 : Int) * 12785000283127209852121183682560000 ≤ (-142121734390707728981289090011589 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3113262006651895041048416339623936 rfl
  have hInt80 : (-142121734390707728981289090011589 : Int) * 1099511627776 < ((-12222486982 : Int)+1) * 12785000283127209852121183682560000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 9671738276475314811072767342936063 rfl
  have hBridge81 : (rdn ((q11EdgeS004G022082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G022082E2LogValue.lo) - (1 : Rat))) + (q11EdgeS004G022082Y * q11EdgeS004G022082E2AtanValue.lo))) = N3.frac (-12222486982) 1099511627776 := root129_rdn_cert (-12222486982 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (511400011325088394084847347302400 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-12222486980 : Int)-1) * 511400011325088394084847347302400 < (-5684869374821504631774788551479 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 500221428244022859701085007773695 rfl
  have hInt84 : (-5684869374821504631774788551479 : Int) * 1099511627776 ≤ (-12222486980 : Int) * 511400011325088394084847347302400 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 11178583081065534383762339528704 rfl
  have hBridge85 : (rup ((q11EdgeS004G022082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G022082E2LogValue.hi) - (1 : Rat))) + (q11EdgeS004G022082Y * q11EdgeS004G022082E2AtanValue.hi))) = N3.frac (-12222486980) 1099511627776 := root129_rup_cert (-12222486980 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS004G022082E2.g.lo = N3.frac (-6111243491) (549755813888) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-12222486982 : Int) * 549755813888 = (-6111243491 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS004G022082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G022082E2LogValue.lo) - (1 : Rat))) + (q11EdgeS004G022082Y * q11EdgeS004G022082E2AtanValue.lo))) = q11EdgeS004G022082E2.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS004G022082E2.g.hi = N3.frac (-3055621745) (274877906944) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-12222486980 : Int) * 274877906944 = (-3055621745 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS004G022082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G022082E2LogValue.hi) - (1 : Rat))) + (q11EdgeS004G022082Y * q11EdgeS004G022082E2AtanValue.hi))) = q11EdgeS004G022082E2.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS004G022082E2.l.lo = N3.frac (-501513834229) (2199023255552) := rfl
  have hInt97 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (-501513834229 : Int) * 2199023255552 = (-501513834229 : Int) * 2199023255552 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G022082E2LogValue.lo) = q11EdgeS004G022082E2.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS004G022082E2.l.hi = N3.frac (-501513834223) (2199023255552) := rfl
  have hInt102 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (-501513834223 : Int) * 2199023255552 = (-501513834223 : Int) * 2199023255552 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G022082E2LogValue.hi) = q11EdgeS004G022082E2.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS004G022082E2.a.lo = N3.frac (66999295041) (1099511627776) := rfl
  have hInt107 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (66999295041 : Int) * 1099511627776 = (66999295041 : Int) * 1099511627776 := rfl
  have hBridge110 : q11EdgeS004G022082E2AtanValue.lo = q11EdgeS004G022082E2.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS004G022082E2.a.hi = N3.frac (66999295043) (1099511627776) := rfl
  have hInt112 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (66999295043 : Int) * 1099511627776 = (66999295043 : Int) * 1099511627776 := rfl
  have hBridge115 : q11EdgeS004G022082E2AtanValue.hi = q11EdgeS004G022082E2.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS004G022082E2_exact : edge (q11EdgeS004G022082X - 2) q11EdgeS004G022082Y = q11EdgeS004G022082E2 := by
  rw [q11EdgeS004G022082E2U_exact]
  exact q11EdgeS004G022082E2AtU_exact

end Li2Lean.P0.Q11Data
end
