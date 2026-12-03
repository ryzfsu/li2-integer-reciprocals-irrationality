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
def q11EdgeS003G033082E0U : Rat := ((2999838223325144953561 : Rat) / 1304339391976398445000)
def q11EdgeS003G033082E0LogArgument : Rat := ((9355230872951851105302039765032184846580721 : Rat) / 1701301249461360788202647913398418025000000)
def q11EdgeS003G033082E0AtanArgument : Rat := ((2999838223325144953561 : Rat) / 596826194825000000000)
theorem q11EdgeS003G033082E0U_exact : q11EdgeS003G033082X = q11EdgeS003G033082E0U := by
  have hBridge1 : q11EdgeS003G033082X = N3.frac (2999838223325144953561) (1304339391976398445000) := rfl
  have hBridge2 : q11EdgeS003G033082E0U = N3.frac (2999838223325144953561) (1304339391976398445000) := rfl
  have hInt3 : (1304339391976398445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1304339391976398445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2999838223325144953561 : Int) * 1304339391976398445000 = (2999838223325144953561 : Int) * 1304339391976398445000 := rfl
  have hBridge6 : q11EdgeS003G033082X = q11EdgeS003G033082E0U := by simpa only [hBridge1, hBridge2] using N3.eq hInt3 hInt4 hInt5
  exact hBridge6
theorem q11EdgeS003G033082E0LogArgument_exact : q11EdgeS003G033082E0U ^ 2 + q11EdgeS003G033082Y ^ 2 = q11EdgeS003G033082E0LogArgument := by
  have hBridge1 : q11EdgeS003G033082E0U = N3.frac (2999838223325144953561) (1304339391976398445000) := rfl
  have hInt2 : (1304339391976398445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1304339391976398445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1701301249461360788202647913398418025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2999838223325144953561 : Int) * (2999838223325144953561 : Int) * (1701301249461360788202647913398418025000000 : Int) = (8999029366122562248521414765032184846580721 : Int) * 1304339391976398445000 * 1304339391976398445000 := rfl
  have hBridge6 : (q11EdgeS003G033082E0U * q11EdgeS003G033082E0U) = N3.frac (8999029366122562248521414765032184846580721) (1701301249461360788202647913398418025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G033082E0U ^ 2) = (q11EdgeS003G033082E0U * q11EdgeS003G033082E0U) := pow_two q11EdgeS003G033082E0U
  have hBridge8 : (q11EdgeS003G033082E0U ^ 2) = N3.frac (8999029366122562248521414765032184846580721) (1701301249461360788202647913398418025000000) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G033082Y = N3.frac (119365238965000000) (260867878395279689) := rfl
  have hInt10 : (260867878395279689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (260867878395279689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (68052049978454431528105916535936721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (119365238965000000 : Int) * (119365238965000000 : Int) * (68052049978454431528105916535936721 : Int) = (14248060273171554271225000000000000 : Int) * 260867878395279689 * 260867878395279689 := rfl
  have hBridge14 : (q11EdgeS003G033082Y * q11EdgeS003G033082Y) = N3.frac (14248060273171554271225000000000000) (68052049978454431528105916535936721) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS003G033082Y ^ 2) = (q11EdgeS003G033082Y * q11EdgeS003G033082Y) := pow_two q11EdgeS003G033082Y
  have hBridge16 : (q11EdgeS003G033082Y ^ 2) = N3.frac (14248060273171554271225000000000000) (68052049978454431528105916535936721) := hBridge15.trans hBridge14
  have hInt17 : (1701301249461360788202647913398418025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (68052049978454431528105916535936721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1701301249461360788202647913398418025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((8999029366122562248521414765032184846580721 : Int) * 68052049978454431528105916535936721 + (14248060273171554271225000000000000 : Int) * 1701301249461360788202647913398418025000000) * (1701301249461360788202647913398418025000000 : Int) = (9355230872951851105302039765032184846580721 : Int) * 1701301249461360788202647913398418025000000 * 68052049978454431528105916535936721 := rfl
  have hBridge21 : ((q11EdgeS003G033082E0U ^ 2) + (q11EdgeS003G033082Y ^ 2)) = N3.frac (9355230872951851105302039765032184846580721) (1701301249461360788202647913398418025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS003G033082E0LogArgument = N3.frac (9355230872951851105302039765032184846580721) (1701301249461360788202647913398418025000000) := rfl
  have hInt23 : (1701301249461360788202647913398418025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1701301249461360788202647913398418025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (9355230872951851105302039765032184846580721 : Int) * 1701301249461360788202647913398418025000000 = (9355230872951851105302039765032184846580721 : Int) * 1701301249461360788202647913398418025000000 := rfl
  have hBridge26 : ((q11EdgeS003G033082E0U ^ 2) + (q11EdgeS003G033082Y ^ 2)) = q11EdgeS003G033082E0LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS003G033082E0AtanArgument_exact : q11EdgeS003G033082E0U / q11EdgeS003G033082Y = q11EdgeS003G033082E0AtanArgument := by
  have hBridge1 : q11EdgeS003G033082E0U = N3.frac (2999838223325144953561) (1304339391976398445000) := rfl
  have hBridge2 : q11EdgeS003G033082Y = N3.frac (119365238965000000) (260867878395279689) := rfl
  have hInt3 : (1304339391976398445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (260867878395279689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (596826194825000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (119365238965000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (2999838223325144953561 : Int) * 260867878395279689 * (596826194825000000000 : Int) = (2999838223325144953561 : Int) * 1304339391976398445000 * (119365238965000000 : Int) := rfl
  have hBridge8 : (q11EdgeS003G033082E0U / q11EdgeS003G033082Y) = N3.frac (2999838223325144953561) (596826194825000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS003G033082E0AtanArgument = N3.frac (2999838223325144953561) (596826194825000000000) := rfl
  have hInt10 : (596826194825000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (596826194825000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (2999838223325144953561 : Int) * 596826194825000000000 = (2999838223325144953561 : Int) * 596826194825000000000 := rfl
  have hBridge13 : (q11EdgeS003G033082E0U / q11EdgeS003G033082Y) = q11EdgeS003G033082E0AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS003G033082E0LogK : Int := 3
def q11EdgeS003G033082E0LogDown : Rat := ((94469831627 : Rat) / 137438953472)
def q11EdgeS003G033082E0LogUp : Rat := ((755758653017 : Rat) / 1099511627776)
def q11EdgeS003G033082E0LogY : Rat := ((-42969121845 : Rat) / 231908785099)
theorem q11EdgeS003G033082E0LogK_exact : logRed q11EdgeS003G033082E0LogArgument = q11EdgeS003G033082E0LogK := by
  have hBridge1 : q11EdgeS003G033082E0LogArgument = N3.frac (9355230872951851105302039765032184846580721) (1701301249461360788202647913398418025000000) := rfl
  have hInt2 : (1701301249461360788202647913398418025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (-365923756077688444499371303554832075750319 : Int) * 9355230872951851105302039765032184846580721 + (2012166405619419385476236996144086786916867 : Int) * 1701301249461360788202647913398418025000000 = 1 := rfl
  have hBridge4 : q11EdgeS003G033082E0LogArgument.num = (9355230872951851105302039765032184846580721 : Int) ∧ q11EdgeS003G033082E0LogArgument.den = (1701301249461360788202647913398418025000000 : Nat) := N3.canonical hInt2 (-365923756077688444499371303554832075750319) (2012166405619419385476236996144086786916867) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 142 ≤ 9355230872951851105302039765032184846580721 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (9355230872951851105302039765032184846580721 : Nat) < 2 ^ (142 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 9355230872951851105302039765032184846580721 = 142 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 140 ≤ 1701301249461360788202647913398418025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (1701301249461360788202647913398418025000000 : Nat) < 2 ^ (140 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 1701301249461360788202647913398418025000000 = 140 := N3.log2 hInt8 hInt9
  have hBridge11 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt12 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt13 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge14 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (2 : Int) = (4 : Rat) := hBridge14
  have hBridge16 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge15.trans hBridge11
  have hInt17 : (1701301249461360788202647913398418025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (6805204997845443152810591653593672100000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (9355230872951851105302039765032184846580721 : Int) * 1 * (6805204997845443152810591653593672100000000 : Int) = (9355230872951851105302039765032184846580721 : Int) * 1701301249461360788202647913398418025000000 * (4 : Int) := rfl
  have hBridge22 : (q11EdgeS003G033082E0LogArgument / pow2z (2 : Int)) = N3.frac (9355230872951851105302039765032184846580721) (6805204997845443152810591653593672100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt40 : 0 < (6805204997845443152810591653593672100000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6805204997845443152810591653593672099999999 rfl
  have hInt41 : (4 : Int) * 6805204997845443152810591653593672100000000 < (9355230872951851105302039765032184846580721 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 844872627473780704663752680721866139742162 rfl
  have hBridge42 : ((4 : Rat) / (3 : Rat)) < (q11EdgeS003G033082E0LogArgument / pow2z (2 : Int)) := by simpa only [hBridge30, hBridge22] using N3.lt hInt39 hInt40 hInt41
  have hInt43 : (142 : Int) - 140 = 2 := rfl
  have he : (Nat.log2 q11EdgeS003G033082E0LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS003G033082E0LogArgument.den : Int) = 2 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 9355230872951851105302039765032184846580721 : Int) - (Nat.log2 1701301249461360788202647913398418025000000 : Int)) = 2
    rw [hBridge7, hBridge10]
    exact hInt43
  exact root129_logRed_upper q11EdgeS003G033082E0LogArgument (2) he hBridge42
theorem q11EdgeS003G033082E0LogDown_exact : rdn (q11EdgeS003G033082E0LogArgument / pow2z q11EdgeS003G033082E0LogK) = q11EdgeS003G033082E0LogDown := by
  have hBridge1 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt2 : 0 ≤ (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3 rfl
  have hInt3 : ((2 : Int) ^ 3) = 8 := rfl
  have hBridge4 : pow2z (3 : Int) = (8 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (3 : Int) = (8 : Rat) := hBridge4
  have hBridge6 : pow2z (3 : Int) = N3.frac (8) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS003G033082E0LogK = pow2z (3 : Int) := by simp only [q11EdgeS003G033082E0LogK]
  have hBridge8 : pow2z q11EdgeS003G033082E0LogK = N3.frac (8) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G033082E0LogArgument = N3.frac (9355230872951851105302039765032184846580721) (1701301249461360788202647913398418025000000) := rfl
  have hInt10 : (1701301249461360788202647913398418025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (13610409995690886305621183307187344200000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9355230872951851105302039765032184846580721 : Int) * 1 * (13610409995690886305621183307187344200000000 : Int) = (9355230872951851105302039765032184846580721 : Int) * 1701301249461360788202647913398418025000000 * (8 : Int) := rfl
  have hBridge15 : (q11EdgeS003G033082E0LogArgument / pow2z q11EdgeS003G033082E0LogK) = N3.frac (9355230872951851105302039765032184846580721) (13610409995690886305621183307187344200000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (13610409995690886305621183307187344200000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (755758653016 : Int) * 13610409995690886305621183307187344200000000 ≤ (9355230872951851105302039765032184846580721 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 732660219564520787686721539329267289706496 rfl
  have hInt18 : (9355230872951851105302039765032184846580721 : Int) * 1099511627776 < ((755758653016 : Int)+1) * 13610409995690886305621183307187344200000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 12877749776126365517934461767858076910293503 rfl
  have hBridge19 : (rdn (q11EdgeS003G033082E0LogArgument / pow2z q11EdgeS003G033082E0LogK)) = N3.frac (755758653016) 1099511627776 := root129_rdn_cert (755758653016 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS003G033082E0LogDown = N3.frac (94469831627) (137438953472) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (755758653016 : Int) * 137438953472 = (94469831627 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS003G033082E0LogArgument / pow2z q11EdgeS003G033082E0LogK)) = q11EdgeS003G033082E0LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS003G033082E0LogUp_exact : rup (q11EdgeS003G033082E0LogArgument / pow2z q11EdgeS003G033082E0LogK) = q11EdgeS003G033082E0LogUp := by
  have hBridge1 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt2 : 0 ≤ (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3 rfl
  have hInt3 : ((2 : Int) ^ 3) = 8 := rfl
  have hBridge4 : pow2z (3 : Int) = (8 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (3 : Int) = (8 : Rat) := hBridge4
  have hBridge6 : pow2z (3 : Int) = N3.frac (8) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS003G033082E0LogK = pow2z (3 : Int) := by simp only [q11EdgeS003G033082E0LogK]
  have hBridge8 : pow2z q11EdgeS003G033082E0LogK = N3.frac (8) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G033082E0LogArgument = N3.frac (9355230872951851105302039765032184846580721) (1701301249461360788202647913398418025000000) := rfl
  have hInt10 : (1701301249461360788202647913398418025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (13610409995690886305621183307187344200000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9355230872951851105302039765032184846580721 : Int) * 1 * (13610409995690886305621183307187344200000000 : Int) = (9355230872951851105302039765032184846580721 : Int) * 1701301249461360788202647913398418025000000 * (8 : Int) := rfl
  have hBridge15 : (q11EdgeS003G033082E0LogArgument / pow2z q11EdgeS003G033082E0LogK) = N3.frac (9355230872951851105302039765032184846580721) (13610409995690886305621183307187344200000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (13610409995690886305621183307187344200000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((755758653017 : Int)-1) * 13610409995690886305621183307187344200000000 < (9355230872951851105302039765032184846580721 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 732660219564520787686721539329267289706495 rfl
  have hInt18 : (9355230872951851105302039765032184846580721 : Int) * 1099511627776 ≤ (755758653017 : Int) * 13610409995690886305621183307187344200000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 12877749776126365517934461767858076910293504 rfl
  have hBridge19 : (rup (q11EdgeS003G033082E0LogArgument / pow2z q11EdgeS003G033082E0LogK)) = N3.frac (755758653017) 1099511627776 := root129_rup_cert (755758653017 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS003G033082E0LogUp = N3.frac (755758653017) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (755758653017 : Int) * 1099511627776 = (755758653017 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS003G033082E0LogArgument / pow2z q11EdgeS003G033082E0LogK)) = q11EdgeS003G033082E0LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS003G033082E0LogY_exact : logCoordinate q11EdgeS003G033082E0LogDown = q11EdgeS003G033082E0LogY := by
  have hBridge1 : q11EdgeS003G033082E0LogDown = N3.frac (94469831627) (137438953472) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((94469831627 : Int) * 1 - (1 : Int) * 137438953472) * (137438953472 : Int) = (-42969121845 : Int) * 137438953472 * 1 := rfl
  have hBridge7 : (q11EdgeS003G033082E0LogDown - (1 : Rat)) = N3.frac (-42969121845) (137438953472) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((94469831627 : Int) * 1 + (1 : Int) * 137438953472) * (137438953472 : Int) = (231908785099 : Int) * 137438953472 * 1 := rfl
  have hBridge13 : (q11EdgeS003G033082E0LogDown + (1 : Rat)) = N3.frac (231908785099) (137438953472) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (231908785099 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (231908785099 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-42969121845 : Int) * 137438953472 * (231908785099 : Int) = (-42969121845 : Int) * 137438953472 * (231908785099 : Int) := rfl
  have hBridge19 : ((q11EdgeS003G033082E0LogDown - (1 : Rat)) / (q11EdgeS003G033082E0LogDown + (1 : Rat))) = N3.frac (-42969121845) (231908785099) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS003G033082E0LogDown = ((q11EdgeS003G033082E0LogDown - (1 : Rat)) / (q11EdgeS003G033082E0LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS003G033082E0LogDown = N3.frac (-42969121845) (231908785099) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS003G033082E0LogY = N3.frac (-42969121845) (231908785099) := rfl
  have hInt23 : (231908785099 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (231908785099 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-42969121845 : Int) * 231908785099 = (-42969121845 : Int) * 231908785099 := rfl
  have hBridge26 : logCoordinate q11EdgeS003G033082E0LogDown = q11EdgeS003G033082E0LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS003G033082E0LogH0 : Rat := ((35051619763380212508417121599955512371312645094368842852863387612606808501781676019277984977046760087899666670037052 : Rat) / 34646768385046594700732610770587002297894189215134041649558514736675714908267509873518265002985241208885303660123077)
def q11EdgeS003G033082E0LogH1 : Rat := ((657815224532175919457747363267806087797116469373974610065967185731551205555639560478225124557 : Rat) / 1932633868135881997044196069996236648432086233807406143626652204966962712871715771241469815431)
def q11EdgeS003G033082E0LogH2 : Rat := ((12280055975090311465479450442103621570397231486239042551592093202342752 : Rat) / 59891326768298162752166048264549332298131184107609272417523521614169385)
def q11EdgeS003G033082E0LogH3 : Rat := ((32690591498087066805750236803102326639071378311 : Rat) / 222720159128342723512354303286637197783774809277)
def q11EdgeS003G033082E0LogH4 : Rat := ((608215639556209914674036 : Rat) / 5324386776003322279540299)
def q11EdgeS003G033082E0LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS003G033082E0LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS003G033082E0LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS003G033082E0LogP1 : Rat := ((1846345432130456204025 : Rat) / 53781684606094164439801)
def q11EdgeS003G033082E0LogP2 : Rat := ((3408991454749001056772256348768612426200625 : Rat) / 2892469599069386019640964977748535036152919601)
def q11EdgeS003G033082E0LogP3 : Rat := ((6294175800647576892474845410909148460288520744483578990582515625 : Rat) / 155561887709865357797833891596232031943197880798985123162398757439401)
def q11EdgeS003G033082E0LogP4 : Rat := ((11621222738551710519708184017544843146769442510888909140880993417345011211972750390625 : Rat) / 8366380381540614705819030606044314495376996683148944344704122099424081008102665676369999201)
def q11EdgeS003G033082E0LogP5 : Rat := ((21456791519095541618450022714381118636849339974307925063564698466729489364712514148691714022699773447265625 : Rat) / 449958030974631100009514425592038990881742717079662878565694996580204089717759868487250194843964171543964982599001)
def q11EdgeS003G033082E0LogP6 : Rat := ((39616649009457565610928104019838213969690033248274982181385893580770204065192799430719318343314496443166054735532761953369140625 : Rat) / 24199500907856758653831235579973324163712299302957646961818704046918858696041092332699850313526869804650014741667302480507401642187238801)
theorem q11EdgeS003G033082E0LogH6_exact : hsum (q11EdgeS003G033082E0LogY ^ 2) 6 0 = q11EdgeS003G033082E0LogH6 := by
  have hBridge1 : q11EdgeS003G033082E0LogY = N3.frac (-42969121845) (231908785099) := rfl
  have hInt2 : (231908785099 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (231908785099 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (53781684606094164439801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-42969121845 : Int) * (-42969121845 : Int) * (53781684606094164439801 : Int) = (1846345432130456204025 : Int) * 231908785099 * 231908785099 := rfl
  have hBridge6 : (q11EdgeS003G033082E0LogY * q11EdgeS003G033082E0LogY) = N3.frac (1846345432130456204025) (53781684606094164439801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G033082E0LogY ^ 2) = (q11EdgeS003G033082E0LogY * q11EdgeS003G033082E0LogY) := pow_two q11EdgeS003G033082E0LogY
  have hBridge8 : (q11EdgeS003G033082E0LogY ^ 2) = N3.frac (1846345432130456204025) (53781684606094164439801) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G033082E0LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS003G033082E0LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS003G033082E0LogH5_exact : hsum (q11EdgeS003G033082E0LogY ^ 2) 5 1 = q11EdgeS003G033082E0LogH5 := by
  have hBridge1 : q11EdgeS003G033082E0LogY = N3.frac (-42969121845) (231908785099) := rfl
  have hInt2 : (231908785099 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (231908785099 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (53781684606094164439801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-42969121845 : Int) * (-42969121845 : Int) * (53781684606094164439801 : Int) = (1846345432130456204025 : Int) * 231908785099 * 231908785099 := rfl
  have hBridge6 : (q11EdgeS003G033082E0LogY * q11EdgeS003G033082E0LogY) = N3.frac (1846345432130456204025) (53781684606094164439801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G033082E0LogY ^ 2) = (q11EdgeS003G033082E0LogY * q11EdgeS003G033082E0LogY) := pow_two q11EdgeS003G033082E0LogY
  have hBridge8 : (q11EdgeS003G033082E0LogY ^ 2) = N3.frac (1846345432130456204025) (53781684606094164439801) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G033082E0LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G033082E0LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (53781684606094164439801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1846345432130456204025 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 53781684606094164439801 * 1 := rfl
  have hBridge23 : ((q11EdgeS003G033082E0LogY ^ 2) * q11EdgeS003G033082E0LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS003G033082E0LogY ^ 2) * q11EdgeS003G033082E0LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS003G033082E0LogY ^ 2) * q11EdgeS003G033082E0LogH6)) = q11EdgeS003G033082E0LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G033082E0LogY ^ 2) 5 0 q11EdgeS003G033082E0LogH6 q11EdgeS003G033082E0LogH5 q11EdgeS003G033082E0LogH6_exact hBridge32
theorem q11EdgeS003G033082E0LogH4_exact : hsum (q11EdgeS003G033082E0LogY ^ 2) 4 2 = q11EdgeS003G033082E0LogH4 := by
  have hBridge1 : q11EdgeS003G033082E0LogY = N3.frac (-42969121845) (231908785099) := rfl
  have hInt2 : (231908785099 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (231908785099 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (53781684606094164439801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-42969121845 : Int) * (-42969121845 : Int) * (53781684606094164439801 : Int) = (1846345432130456204025 : Int) * 231908785099 * 231908785099 := rfl
  have hBridge6 : (q11EdgeS003G033082E0LogY * q11EdgeS003G033082E0LogY) = N3.frac (1846345432130456204025) (53781684606094164439801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G033082E0LogY ^ 2) = (q11EdgeS003G033082E0LogY * q11EdgeS003G033082E0LogY) := pow_two q11EdgeS003G033082E0LogY
  have hBridge8 : (q11EdgeS003G033082E0LogY ^ 2) = N3.frac (1846345432130456204025) (53781684606094164439801) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G033082E0LogH4 = N3.frac (608215639556209914674036) (5324386776003322279540299) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G033082E0LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (53781684606094164439801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (591598530667035808837811 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1846345432130456204025 : Int) * (1 : Int) * (591598530667035808837811 : Int) = (1846345432130456204025 : Int) * 53781684606094164439801 * 11 := rfl
  have hBridge23 : ((q11EdgeS003G033082E0LogY ^ 2) * q11EdgeS003G033082E0LogH5) = N3.frac (1846345432130456204025) (591598530667035808837811) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (591598530667035808837811 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (5324386776003322279540299 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 591598530667035808837811 + (1846345432130456204025 : Int) * 9) * (5324386776003322279540299 : Int) = (608215639556209914674036 : Int) * 9 * 591598530667035808837811 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS003G033082E0LogY ^ 2) * q11EdgeS003G033082E0LogH5)) = N3.frac (608215639556209914674036) (5324386776003322279540299) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (5324386776003322279540299 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (5324386776003322279540299 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (608215639556209914674036 : Int) * 5324386776003322279540299 = (608215639556209914674036 : Int) * 5324386776003322279540299 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS003G033082E0LogY ^ 2) * q11EdgeS003G033082E0LogH5)) = q11EdgeS003G033082E0LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G033082E0LogY ^ 2) 4 1 q11EdgeS003G033082E0LogH5 q11EdgeS003G033082E0LogH4 q11EdgeS003G033082E0LogH5_exact hBridge32
theorem q11EdgeS003G033082E0LogH3_exact : hsum (q11EdgeS003G033082E0LogY ^ 2) 3 3 = q11EdgeS003G033082E0LogH3 := by
  have hBridge1 : q11EdgeS003G033082E0LogY = N3.frac (-42969121845) (231908785099) := rfl
  have hInt2 : (231908785099 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (231908785099 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (53781684606094164439801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-42969121845 : Int) * (-42969121845 : Int) * (53781684606094164439801 : Int) = (1846345432130456204025 : Int) * 231908785099 * 231908785099 := rfl
  have hBridge6 : (q11EdgeS003G033082E0LogY * q11EdgeS003G033082E0LogY) = N3.frac (1846345432130456204025) (53781684606094164439801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G033082E0LogY ^ 2) = (q11EdgeS003G033082E0LogY * q11EdgeS003G033082E0LogY) := pow_two q11EdgeS003G033082E0LogY
  have hBridge8 : (q11EdgeS003G033082E0LogY ^ 2) = N3.frac (1846345432130456204025) (53781684606094164439801) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G033082E0LogH3 = N3.frac (32690591498087066805750236803102326639071378311) (222720159128342723512354303286637197783774809277) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G033082E0LogH4 = N3.frac (608215639556209914674036) (5324386776003322279540299) := rfl
  have hInt19 : (53781684606094164439801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (5324386776003322279540299 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (31817165589763246216050614755233885397682115611 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1846345432130456204025 : Int) * (608215639556209914674036 : Int) * (31817165589763246216050614755233885397682115611 : Int) = (124775129760545798528517435409777320198466100 : Int) * 53781684606094164439801 * 5324386776003322279540299 := rfl
  have hBridge23 : ((q11EdgeS003G033082E0LogY ^ 2) * q11EdgeS003G033082E0LogH4) = N3.frac (124775129760545798528517435409777320198466100) (31817165589763246216050614755233885397682115611) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (31817165589763246216050614755233885397682115611 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (222720159128342723512354303286637197783774809277 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 31817165589763246216050614755233885397682115611 + (124775129760545798528517435409777320198466100 : Int) * 7) * (222720159128342723512354303286637197783774809277 : Int) = (32690591498087066805750236803102326639071378311 : Int) * 7 * 31817165589763246216050614755233885397682115611 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS003G033082E0LogY ^ 2) * q11EdgeS003G033082E0LogH4)) = N3.frac (32690591498087066805750236803102326639071378311) (222720159128342723512354303286637197783774809277) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (222720159128342723512354303286637197783774809277 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (222720159128342723512354303286637197783774809277 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (32690591498087066805750236803102326639071378311 : Int) * 222720159128342723512354303286637197783774809277 = (32690591498087066805750236803102326639071378311 : Int) * 222720159128342723512354303286637197783774809277 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS003G033082E0LogY ^ 2) * q11EdgeS003G033082E0LogH4)) = q11EdgeS003G033082E0LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G033082E0LogY ^ 2) 3 2 q11EdgeS003G033082E0LogH4 q11EdgeS003G033082E0LogH3 q11EdgeS003G033082E0LogH4_exact hBridge32
theorem q11EdgeS003G033082E0LogH2_exact : hsum (q11EdgeS003G033082E0LogY ^ 2) 2 4 = q11EdgeS003G033082E0LogH2 := by
  have hBridge1 : q11EdgeS003G033082E0LogY = N3.frac (-42969121845) (231908785099) := rfl
  have hInt2 : (231908785099 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (231908785099 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (53781684606094164439801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-42969121845 : Int) * (-42969121845 : Int) * (53781684606094164439801 : Int) = (1846345432130456204025 : Int) * 231908785099 * 231908785099 := rfl
  have hBridge6 : (q11EdgeS003G033082E0LogY * q11EdgeS003G033082E0LogY) = N3.frac (1846345432130456204025) (53781684606094164439801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G033082E0LogY ^ 2) = (q11EdgeS003G033082E0LogY * q11EdgeS003G033082E0LogY) := pow_two q11EdgeS003G033082E0LogY
  have hBridge8 : (q11EdgeS003G033082E0LogY ^ 2) = N3.frac (1846345432130456204025) (53781684606094164439801) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G033082E0LogH2 = N3.frac (12280055975090311465479450442103621570397231486239042551592093202342752) (59891326768298162752166048264549332298131184107609272417523521614169385) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G033082E0LogH3 = N3.frac (32690591498087066805750236803102326639071378311) (222720159128342723512354303286637197783774809277) := rfl
  have hInt19 : (53781684606094164439801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (222720159128342723512354303286637197783774809277 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (11978265353659632550433209652909866459626236821521854483504704322833877 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1846345432130456204025 : Int) * (32690591498087066805750236803102326639071378311 : Int) * (11978265353659632550433209652909866459626236821521854483504704322833877 : Int) = (60358124286135783009248157838751022154198932943437613617477775901775 : Int) * 53781684606094164439801 * 222720159128342723512354303286637197783774809277 := rfl
  have hBridge23 : ((q11EdgeS003G033082E0LogY ^ 2) * q11EdgeS003G033082E0LogH3) = N3.frac (60358124286135783009248157838751022154198932943437613617477775901775) (11978265353659632550433209652909866459626236821521854483504704322833877) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (11978265353659632550433209652909866459626236821521854483504704322833877 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (59891326768298162752166048264549332298131184107609272417523521614169385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 11978265353659632550433209652909866459626236821521854483504704322833877 + (60358124286135783009248157838751022154198932943437613617477775901775 : Int) * 5) * (59891326768298162752166048264549332298131184107609272417523521614169385 : Int) = (12280055975090311465479450442103621570397231486239042551592093202342752 : Int) * 5 * 11978265353659632550433209652909866459626236821521854483504704322833877 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS003G033082E0LogY ^ 2) * q11EdgeS003G033082E0LogH3)) = N3.frac (12280055975090311465479450442103621570397231486239042551592093202342752) (59891326768298162752166048264549332298131184107609272417523521614169385) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (59891326768298162752166048264549332298131184107609272417523521614169385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (59891326768298162752166048264549332298131184107609272417523521614169385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (12280055975090311465479450442103621570397231486239042551592093202342752 : Int) * 59891326768298162752166048264549332298131184107609272417523521614169385 = (12280055975090311465479450442103621570397231486239042551592093202342752 : Int) * 59891326768298162752166048264549332298131184107609272417523521614169385 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS003G033082E0LogY ^ 2) * q11EdgeS003G033082E0LogH3)) = q11EdgeS003G033082E0LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G033082E0LogY ^ 2) 2 3 q11EdgeS003G033082E0LogH3 q11EdgeS003G033082E0LogH2 q11EdgeS003G033082E0LogH3_exact hBridge32
theorem q11EdgeS003G033082E0LogH1_exact : hsum (q11EdgeS003G033082E0LogY ^ 2) 1 5 = q11EdgeS003G033082E0LogH1 := by
  have hBridge1 : q11EdgeS003G033082E0LogY = N3.frac (-42969121845) (231908785099) := rfl
  have hInt2 : (231908785099 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (231908785099 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (53781684606094164439801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-42969121845 : Int) * (-42969121845 : Int) * (53781684606094164439801 : Int) = (1846345432130456204025 : Int) * 231908785099 * 231908785099 := rfl
  have hBridge6 : (q11EdgeS003G033082E0LogY * q11EdgeS003G033082E0LogY) = N3.frac (1846345432130456204025) (53781684606094164439801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G033082E0LogY ^ 2) = (q11EdgeS003G033082E0LogY * q11EdgeS003G033082E0LogY) := pow_two q11EdgeS003G033082E0LogY
  have hBridge8 : (q11EdgeS003G033082E0LogY ^ 2) = N3.frac (1846345432130456204025) (53781684606094164439801) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G033082E0LogH1 = N3.frac (657815224532175919457747363267806087797116469373974610065967185731551205555639560478225124557) (1932633868135881997044196069996236648432086233807406143626652204966962712871715771241469815431) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G033082E0LogH2 = N3.frac (12280055975090311465479450442103621570397231486239042551592093202342752) (59891326768298162752166048264549332298131184107609272417523521614169385) := rfl
  have hInt19 : (53781684606094164439801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (59891326768298162752166048264549332298131184107609272417523521614169385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (644211289378627332348065356665412216144028744602468714542217401655654237623905257080489938477 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1846345432130456204025 : Int) * (12280055975090311465479450442103621570397231486239042551592093202342752 : Int) * (644211289378627332348065356665412216144028744602468714542217401655654237623905257080489938477 : Int) = (4534645051182862369894002200797957217695908257168631841249928025298989310578101132578395360 : Int) * 53781684606094164439801 * 59891326768298162752166048264549332298131184107609272417523521614169385 := rfl
  have hBridge23 : ((q11EdgeS003G033082E0LogY ^ 2) * q11EdgeS003G033082E0LogH2) = N3.frac (4534645051182862369894002200797957217695908257168631841249928025298989310578101132578395360) (644211289378627332348065356665412216144028744602468714542217401655654237623905257080489938477) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (644211289378627332348065356665412216144028744602468714542217401655654237623905257080489938477 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1932633868135881997044196069996236648432086233807406143626652204966962712871715771241469815431 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 644211289378627332348065356665412216144028744602468714542217401655654237623905257080489938477 + (4534645051182862369894002200797957217695908257168631841249928025298989310578101132578395360 : Int) * 3) * (1932633868135881997044196069996236648432086233807406143626652204966962712871715771241469815431 : Int) = (657815224532175919457747363267806087797116469373974610065967185731551205555639560478225124557 : Int) * 3 * 644211289378627332348065356665412216144028744602468714542217401655654237623905257080489938477 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS003G033082E0LogY ^ 2) * q11EdgeS003G033082E0LogH2)) = N3.frac (657815224532175919457747363267806087797116469373974610065967185731551205555639560478225124557) (1932633868135881997044196069996236648432086233807406143626652204966962712871715771241469815431) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1932633868135881997044196069996236648432086233807406143626652204966962712871715771241469815431 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1932633868135881997044196069996236648432086233807406143626652204966962712871715771241469815431 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (657815224532175919457747363267806087797116469373974610065967185731551205555639560478225124557 : Int) * 1932633868135881997044196069996236648432086233807406143626652204966962712871715771241469815431 = (657815224532175919457747363267806087797116469373974610065967185731551205555639560478225124557 : Int) * 1932633868135881997044196069996236648432086233807406143626652204966962712871715771241469815431 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS003G033082E0LogY ^ 2) * q11EdgeS003G033082E0LogH2)) = q11EdgeS003G033082E0LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G033082E0LogY ^ 2) 1 4 q11EdgeS003G033082E0LogH2 q11EdgeS003G033082E0LogH1 q11EdgeS003G033082E0LogH2_exact hBridge32
theorem q11EdgeS003G033082E0LogH0_exact : hsum (q11EdgeS003G033082E0LogY ^ 2) 0 6 = q11EdgeS003G033082E0LogH0 := by
  have hBridge1 : q11EdgeS003G033082E0LogY = N3.frac (-42969121845) (231908785099) := rfl
  have hInt2 : (231908785099 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (231908785099 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (53781684606094164439801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-42969121845 : Int) * (-42969121845 : Int) * (53781684606094164439801 : Int) = (1846345432130456204025 : Int) * 231908785099 * 231908785099 := rfl
  have hBridge6 : (q11EdgeS003G033082E0LogY * q11EdgeS003G033082E0LogY) = N3.frac (1846345432130456204025) (53781684606094164439801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G033082E0LogY ^ 2) = (q11EdgeS003G033082E0LogY * q11EdgeS003G033082E0LogY) := pow_two q11EdgeS003G033082E0LogY
  have hBridge8 : (q11EdgeS003G033082E0LogY ^ 2) = N3.frac (1846345432130456204025) (53781684606094164439801) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G033082E0LogH0 = N3.frac (35051619763380212508417121599955512371312645094368842852863387612606808501781676019277984977046760087899666670037052) (34646768385046594700732610770587002297894189215134041649558514736675714908267509873518265002985241208885303660123077) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G033082E0LogH1 = N3.frac (657815224532175919457747363267806087797116469373974610065967185731551205555639560478225124557) (1932633868135881997044196069996236648432086233807406143626652204966962712871715771241469815431) := rfl
  have hInt19 : (53781684606094164439801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1932633868135881997044196069996236648432086233807406143626652204966962712871715771241469815431 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (34646768385046594700732610770587002297894189215134041649558514736675714908267509873518265002985241208885303660123077 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1846345432130456204025 : Int) * (657815224532175919457747363267806087797116469373974610065967185731551205555639560478225124557 : Int) * (34646768385046594700732610770587002297894189215134041649558514736675714908267509873518265002985241208885303660123077 : Int) = (404851378333617807684510829368510073418455879234801203304872875931093593514166145759719974061518879014363009913975 : Int) * 53781684606094164439801 * 1932633868135881997044196069996236648432086233807406143626652204966962712871715771241469815431 := rfl
  have hBridge23 : ((q11EdgeS003G033082E0LogY ^ 2) * q11EdgeS003G033082E0LogH1) = N3.frac (404851378333617807684510829368510073418455879234801203304872875931093593514166145759719974061518879014363009913975) (34646768385046594700732610770587002297894189215134041649558514736675714908267509873518265002985241208885303660123077) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (34646768385046594700732610770587002297894189215134041649558514736675714908267509873518265002985241208885303660123077 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (34646768385046594700732610770587002297894189215134041649558514736675714908267509873518265002985241208885303660123077 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 34646768385046594700732610770587002297894189215134041649558514736675714908267509873518265002985241208885303660123077 + (404851378333617807684510829368510073418455879234801203304872875931093593514166145759719974061518879014363009913975 : Int) * 1) * (34646768385046594700732610770587002297894189215134041649558514736675714908267509873518265002985241208885303660123077 : Int) = (35051619763380212508417121599955512371312645094368842852863387612606808501781676019277984977046760087899666670037052 : Int) * 1 * 34646768385046594700732610770587002297894189215134041649558514736675714908267509873518265002985241208885303660123077 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS003G033082E0LogY ^ 2) * q11EdgeS003G033082E0LogH1)) = N3.frac (35051619763380212508417121599955512371312645094368842852863387612606808501781676019277984977046760087899666670037052) (34646768385046594700732610770587002297894189215134041649558514736675714908267509873518265002985241208885303660123077) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (34646768385046594700732610770587002297894189215134041649558514736675714908267509873518265002985241208885303660123077 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (34646768385046594700732610770587002297894189215134041649558514736675714908267509873518265002985241208885303660123077 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (35051619763380212508417121599955512371312645094368842852863387612606808501781676019277984977046760087899666670037052 : Int) * 34646768385046594700732610770587002297894189215134041649558514736675714908267509873518265002985241208885303660123077 = (35051619763380212508417121599955512371312645094368842852863387612606808501781676019277984977046760087899666670037052 : Int) * 34646768385046594700732610770587002297894189215134041649558514736675714908267509873518265002985241208885303660123077 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS003G033082E0LogY ^ 2) * q11EdgeS003G033082E0LogH1)) = q11EdgeS003G033082E0LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G033082E0LogY ^ 2) 0 5 q11EdgeS003G033082E0LogH1 q11EdgeS003G033082E0LogH0 q11EdgeS003G033082E0LogH1_exact hBridge32
theorem q11EdgeS003G033082E0LogP0_exact : (q11EdgeS003G033082E0LogY ^ 2) ^ (0 : Nat) = q11EdgeS003G033082E0LogP0 := by
  have hBridge1 : q11EdgeS003G033082E0LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS003G033082E0LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS003G033082E0LogP1_exact : (q11EdgeS003G033082E0LogY ^ 2) ^ (1 : Nat) = q11EdgeS003G033082E0LogP1 := by
  have hBridge1 : q11EdgeS003G033082E0LogP1 = N3.frac (1846345432130456204025) (53781684606094164439801) := rfl
  have hBridge2 : q11EdgeS003G033082E0LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS003G033082E0LogY = N3.frac (-42969121845) (231908785099) := rfl
  have hInt4 : (231908785099 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (231908785099 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (53781684606094164439801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-42969121845 : Int) * (-42969121845 : Int) * (53781684606094164439801 : Int) = (1846345432130456204025 : Int) * 231908785099 * 231908785099 := rfl
  have hBridge8 : (q11EdgeS003G033082E0LogY * q11EdgeS003G033082E0LogY) = N3.frac (1846345432130456204025) (53781684606094164439801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G033082E0LogY ^ 2) = (q11EdgeS003G033082E0LogY * q11EdgeS003G033082E0LogY) := pow_two q11EdgeS003G033082E0LogY
  have hBridge10 : (q11EdgeS003G033082E0LogY ^ 2) = N3.frac (1846345432130456204025) (53781684606094164439801) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (53781684606094164439801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (53781684606094164439801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (1846345432130456204025 : Int) * (53781684606094164439801 : Int) = (1846345432130456204025 : Int) * 1 * 53781684606094164439801 := rfl
  have hBridge15 : (q11EdgeS003G033082E0LogP0 * (q11EdgeS003G033082E0LogY ^ 2)) = N3.frac (1846345432130456204025) (53781684606094164439801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (53781684606094164439801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (53781684606094164439801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1846345432130456204025 : Int) * 53781684606094164439801 = (1846345432130456204025 : Int) * 53781684606094164439801 := rfl
  have hBridge19 : (q11EdgeS003G033082E0LogP0 * (q11EdgeS003G033082E0LogY ^ 2)) = q11EdgeS003G033082E0LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G033082E0LogY ^ 2) 0 q11EdgeS003G033082E0LogP0 q11EdgeS003G033082E0LogP1 q11EdgeS003G033082E0LogP0_exact hBridge19
theorem q11EdgeS003G033082E0LogP2_exact : (q11EdgeS003G033082E0LogY ^ 2) ^ (2 : Nat) = q11EdgeS003G033082E0LogP2 := by
  have hBridge1 : q11EdgeS003G033082E0LogP2 = N3.frac (3408991454749001056772256348768612426200625) (2892469599069386019640964977748535036152919601) := rfl
  have hBridge2 : q11EdgeS003G033082E0LogP1 = N3.frac (1846345432130456204025) (53781684606094164439801) := rfl
  have hBridge3 : q11EdgeS003G033082E0LogY = N3.frac (-42969121845) (231908785099) := rfl
  have hInt4 : (231908785099 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (231908785099 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (53781684606094164439801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-42969121845 : Int) * (-42969121845 : Int) * (53781684606094164439801 : Int) = (1846345432130456204025 : Int) * 231908785099 * 231908785099 := rfl
  have hBridge8 : (q11EdgeS003G033082E0LogY * q11EdgeS003G033082E0LogY) = N3.frac (1846345432130456204025) (53781684606094164439801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G033082E0LogY ^ 2) = (q11EdgeS003G033082E0LogY * q11EdgeS003G033082E0LogY) := pow_two q11EdgeS003G033082E0LogY
  have hBridge10 : (q11EdgeS003G033082E0LogY ^ 2) = N3.frac (1846345432130456204025) (53781684606094164439801) := hBridge9.trans hBridge8
  have hInt11 : (53781684606094164439801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (53781684606094164439801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2892469599069386019640964977748535036152919601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1846345432130456204025 : Int) * (1846345432130456204025 : Int) * (2892469599069386019640964977748535036152919601 : Int) = (3408991454749001056772256348768612426200625 : Int) * 53781684606094164439801 * 53781684606094164439801 := rfl
  have hBridge15 : (q11EdgeS003G033082E0LogP1 * (q11EdgeS003G033082E0LogY ^ 2)) = N3.frac (3408991454749001056772256348768612426200625) (2892469599069386019640964977748535036152919601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (2892469599069386019640964977748535036152919601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2892469599069386019640964977748535036152919601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (3408991454749001056772256348768612426200625 : Int) * 2892469599069386019640964977748535036152919601 = (3408991454749001056772256348768612426200625 : Int) * 2892469599069386019640964977748535036152919601 := rfl
  have hBridge19 : (q11EdgeS003G033082E0LogP1 * (q11EdgeS003G033082E0LogY ^ 2)) = q11EdgeS003G033082E0LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G033082E0LogY ^ 2) 1 q11EdgeS003G033082E0LogP1 q11EdgeS003G033082E0LogP2 q11EdgeS003G033082E0LogP1_exact hBridge19
theorem q11EdgeS003G033082E0LogP3_exact : (q11EdgeS003G033082E0LogY ^ 2) ^ (3 : Nat) = q11EdgeS003G033082E0LogP3 := by
  have hBridge1 : q11EdgeS003G033082E0LogP3 = N3.frac (6294175800647576892474845410909148460288520744483578990582515625) (155561887709865357797833891596232031943197880798985123162398757439401) := rfl
  have hBridge2 : q11EdgeS003G033082E0LogP2 = N3.frac (3408991454749001056772256348768612426200625) (2892469599069386019640964977748535036152919601) := rfl
  have hBridge3 : q11EdgeS003G033082E0LogY = N3.frac (-42969121845) (231908785099) := rfl
  have hInt4 : (231908785099 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (231908785099 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (53781684606094164439801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-42969121845 : Int) * (-42969121845 : Int) * (53781684606094164439801 : Int) = (1846345432130456204025 : Int) * 231908785099 * 231908785099 := rfl
  have hBridge8 : (q11EdgeS003G033082E0LogY * q11EdgeS003G033082E0LogY) = N3.frac (1846345432130456204025) (53781684606094164439801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G033082E0LogY ^ 2) = (q11EdgeS003G033082E0LogY * q11EdgeS003G033082E0LogY) := pow_two q11EdgeS003G033082E0LogY
  have hBridge10 : (q11EdgeS003G033082E0LogY ^ 2) = N3.frac (1846345432130456204025) (53781684606094164439801) := hBridge9.trans hBridge8
  have hInt11 : (2892469599069386019640964977748535036152919601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (53781684606094164439801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (155561887709865357797833891596232031943197880798985123162398757439401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3408991454749001056772256348768612426200625 : Int) * (1846345432130456204025 : Int) * (155561887709865357797833891596232031943197880798985123162398757439401 : Int) = (6294175800647576892474845410909148460288520744483578990582515625 : Int) * 2892469599069386019640964977748535036152919601 * 53781684606094164439801 := rfl
  have hBridge15 : (q11EdgeS003G033082E0LogP2 * (q11EdgeS003G033082E0LogY ^ 2)) = N3.frac (6294175800647576892474845410909148460288520744483578990582515625) (155561887709865357797833891596232031943197880798985123162398757439401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (155561887709865357797833891596232031943197880798985123162398757439401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (155561887709865357797833891596232031943197880798985123162398757439401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (6294175800647576892474845410909148460288520744483578990582515625 : Int) * 155561887709865357797833891596232031943197880798985123162398757439401 = (6294175800647576892474845410909148460288520744483578990582515625 : Int) * 155561887709865357797833891596232031943197880798985123162398757439401 := rfl
  have hBridge19 : (q11EdgeS003G033082E0LogP2 * (q11EdgeS003G033082E0LogY ^ 2)) = q11EdgeS003G033082E0LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G033082E0LogY ^ 2) 2 q11EdgeS003G033082E0LogP2 q11EdgeS003G033082E0LogP3 q11EdgeS003G033082E0LogP2_exact hBridge19
theorem q11EdgeS003G033082E0LogP4_exact : (q11EdgeS003G033082E0LogY ^ 2) ^ (4 : Nat) = q11EdgeS003G033082E0LogP4 := by
  have hBridge1 : q11EdgeS003G033082E0LogP4 = N3.frac (11621222738551710519708184017544843146769442510888909140880993417345011211972750390625) (8366380381540614705819030606044314495376996683148944344704122099424081008102665676369999201) := rfl
  have hBridge2 : q11EdgeS003G033082E0LogP3 = N3.frac (6294175800647576892474845410909148460288520744483578990582515625) (155561887709865357797833891596232031943197880798985123162398757439401) := rfl
  have hBridge3 : q11EdgeS003G033082E0LogY = N3.frac (-42969121845) (231908785099) := rfl
  have hInt4 : (231908785099 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (231908785099 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (53781684606094164439801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-42969121845 : Int) * (-42969121845 : Int) * (53781684606094164439801 : Int) = (1846345432130456204025 : Int) * 231908785099 * 231908785099 := rfl
  have hBridge8 : (q11EdgeS003G033082E0LogY * q11EdgeS003G033082E0LogY) = N3.frac (1846345432130456204025) (53781684606094164439801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G033082E0LogY ^ 2) = (q11EdgeS003G033082E0LogY * q11EdgeS003G033082E0LogY) := pow_two q11EdgeS003G033082E0LogY
  have hBridge10 : (q11EdgeS003G033082E0LogY ^ 2) = N3.frac (1846345432130456204025) (53781684606094164439801) := hBridge9.trans hBridge8
  have hInt11 : (155561887709865357797833891596232031943197880798985123162398757439401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (53781684606094164439801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (8366380381540614705819030606044314495376996683148944344704122099424081008102665676369999201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (6294175800647576892474845410909148460288520744483578990582515625 : Int) * (1846345432130456204025 : Int) * (8366380381540614705819030606044314495376996683148944344704122099424081008102665676369999201 : Int) = (11621222738551710519708184017544843146769442510888909140880993417345011211972750390625 : Int) * 155561887709865357797833891596232031943197880798985123162398757439401 * 53781684606094164439801 := rfl
  have hBridge15 : (q11EdgeS003G033082E0LogP3 * (q11EdgeS003G033082E0LogY ^ 2)) = N3.frac (11621222738551710519708184017544843146769442510888909140880993417345011211972750390625) (8366380381540614705819030606044314495376996683148944344704122099424081008102665676369999201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (8366380381540614705819030606044314495376996683148944344704122099424081008102665676369999201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (8366380381540614705819030606044314495376996683148944344704122099424081008102665676369999201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (11621222738551710519708184017544843146769442510888909140880993417345011211972750390625 : Int) * 8366380381540614705819030606044314495376996683148944344704122099424081008102665676369999201 = (11621222738551710519708184017544843146769442510888909140880993417345011211972750390625 : Int) * 8366380381540614705819030606044314495376996683148944344704122099424081008102665676369999201 := rfl
  have hBridge19 : (q11EdgeS003G033082E0LogP3 * (q11EdgeS003G033082E0LogY ^ 2)) = q11EdgeS003G033082E0LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G033082E0LogY ^ 2) 3 q11EdgeS003G033082E0LogP3 q11EdgeS003G033082E0LogP4 q11EdgeS003G033082E0LogP3_exact hBridge19
theorem q11EdgeS003G033082E0LogP5_exact : (q11EdgeS003G033082E0LogY ^ 2) ^ (5 : Nat) = q11EdgeS003G033082E0LogP5 := by
  have hBridge1 : q11EdgeS003G033082E0LogP5 = N3.frac (21456791519095541618450022714381118636849339974307925063564698466729489364712514148691714022699773447265625) (449958030974631100009514425592038990881742717079662878565694996580204089717759868487250194843964171543964982599001) := rfl
  have hBridge2 : q11EdgeS003G033082E0LogP4 = N3.frac (11621222738551710519708184017544843146769442510888909140880993417345011211972750390625) (8366380381540614705819030606044314495376996683148944344704122099424081008102665676369999201) := rfl
  have hBridge3 : q11EdgeS003G033082E0LogY = N3.frac (-42969121845) (231908785099) := rfl
  have hInt4 : (231908785099 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (231908785099 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (53781684606094164439801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-42969121845 : Int) * (-42969121845 : Int) * (53781684606094164439801 : Int) = (1846345432130456204025 : Int) * 231908785099 * 231908785099 := rfl
  have hBridge8 : (q11EdgeS003G033082E0LogY * q11EdgeS003G033082E0LogY) = N3.frac (1846345432130456204025) (53781684606094164439801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G033082E0LogY ^ 2) = (q11EdgeS003G033082E0LogY * q11EdgeS003G033082E0LogY) := pow_two q11EdgeS003G033082E0LogY
  have hBridge10 : (q11EdgeS003G033082E0LogY ^ 2) = N3.frac (1846345432130456204025) (53781684606094164439801) := hBridge9.trans hBridge8
  have hInt11 : (8366380381540614705819030606044314495376996683148944344704122099424081008102665676369999201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (53781684606094164439801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (449958030974631100009514425592038990881742717079662878565694996580204089717759868487250194843964171543964982599001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11621222738551710519708184017544843146769442510888909140880993417345011211972750390625 : Int) * (1846345432130456204025 : Int) * (449958030974631100009514425592038990881742717079662878565694996580204089717759868487250194843964171543964982599001 : Int) = (21456791519095541618450022714381118636849339974307925063564698466729489364712514148691714022699773447265625 : Int) * 8366380381540614705819030606044314495376996683148944344704122099424081008102665676369999201 * 53781684606094164439801 := rfl
  have hBridge15 : (q11EdgeS003G033082E0LogP4 * (q11EdgeS003G033082E0LogY ^ 2)) = N3.frac (21456791519095541618450022714381118636849339974307925063564698466729489364712514148691714022699773447265625) (449958030974631100009514425592038990881742717079662878565694996580204089717759868487250194843964171543964982599001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (449958030974631100009514425592038990881742717079662878565694996580204089717759868487250194843964171543964982599001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (449958030974631100009514425592038990881742717079662878565694996580204089717759868487250194843964171543964982599001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (21456791519095541618450022714381118636849339974307925063564698466729489364712514148691714022699773447265625 : Int) * 449958030974631100009514425592038990881742717079662878565694996580204089717759868487250194843964171543964982599001 = (21456791519095541618450022714381118636849339974307925063564698466729489364712514148691714022699773447265625 : Int) * 449958030974631100009514425592038990881742717079662878565694996580204089717759868487250194843964171543964982599001 := rfl
  have hBridge19 : (q11EdgeS003G033082E0LogP4 * (q11EdgeS003G033082E0LogY ^ 2)) = q11EdgeS003G033082E0LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G033082E0LogY ^ 2) 4 q11EdgeS003G033082E0LogP4 q11EdgeS003G033082E0LogP5 q11EdgeS003G033082E0LogP4_exact hBridge19
theorem q11EdgeS003G033082E0LogP6_exact : (q11EdgeS003G033082E0LogY ^ 2) ^ (6 : Nat) = q11EdgeS003G033082E0LogP6 := by
  have hBridge1 : q11EdgeS003G033082E0LogP6 = N3.frac (39616649009457565610928104019838213969690033248274982181385893580770204065192799430719318343314496443166054735532761953369140625) (24199500907856758653831235579973324163712299302957646961818704046918858696041092332699850313526869804650014741667302480507401642187238801) := rfl
  have hBridge2 : q11EdgeS003G033082E0LogP5 = N3.frac (21456791519095541618450022714381118636849339974307925063564698466729489364712514148691714022699773447265625) (449958030974631100009514425592038990881742717079662878565694996580204089717759868487250194843964171543964982599001) := rfl
  have hBridge3 : q11EdgeS003G033082E0LogY = N3.frac (-42969121845) (231908785099) := rfl
  have hInt4 : (231908785099 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (231908785099 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (53781684606094164439801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-42969121845 : Int) * (-42969121845 : Int) * (53781684606094164439801 : Int) = (1846345432130456204025 : Int) * 231908785099 * 231908785099 := rfl
  have hBridge8 : (q11EdgeS003G033082E0LogY * q11EdgeS003G033082E0LogY) = N3.frac (1846345432130456204025) (53781684606094164439801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G033082E0LogY ^ 2) = (q11EdgeS003G033082E0LogY * q11EdgeS003G033082E0LogY) := pow_two q11EdgeS003G033082E0LogY
  have hBridge10 : (q11EdgeS003G033082E0LogY ^ 2) = N3.frac (1846345432130456204025) (53781684606094164439801) := hBridge9.trans hBridge8
  have hInt11 : (449958030974631100009514425592038990881742717079662878565694996580204089717759868487250194843964171543964982599001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (53781684606094164439801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (24199500907856758653831235579973324163712299302957646961818704046918858696041092332699850313526869804650014741667302480507401642187238801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (21456791519095541618450022714381118636849339974307925063564698466729489364712514148691714022699773447265625 : Int) * (1846345432130456204025 : Int) * (24199500907856758653831235579973324163712299302957646961818704046918858696041092332699850313526869804650014741667302480507401642187238801 : Int) = (39616649009457565610928104019838213969690033248274982181385893580770204065192799430719318343314496443166054735532761953369140625 : Int) * 449958030974631100009514425592038990881742717079662878565694996580204089717759868487250194843964171543964982599001 * 53781684606094164439801 := rfl
  have hBridge15 : (q11EdgeS003G033082E0LogP5 * (q11EdgeS003G033082E0LogY ^ 2)) = N3.frac (39616649009457565610928104019838213969690033248274982181385893580770204065192799430719318343314496443166054735532761953369140625) (24199500907856758653831235579973324163712299302957646961818704046918858696041092332699850313526869804650014741667302480507401642187238801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (24199500907856758653831235579973324163712299302957646961818704046918858696041092332699850313526869804650014741667302480507401642187238801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (24199500907856758653831235579973324163712299302957646961818704046918858696041092332699850313526869804650014741667302480507401642187238801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (39616649009457565610928104019838213969690033248274982181385893580770204065192799430719318343314496443166054735532761953369140625 : Int) * 24199500907856758653831235579973324163712299302957646961818704046918858696041092332699850313526869804650014741667302480507401642187238801 = (39616649009457565610928104019838213969690033248274982181385893580770204065192799430719318343314496443166054735532761953369140625 : Int) * 24199500907856758653831235579973324163712299302957646961818704046918858696041092332699850313526869804650014741667302480507401642187238801 := rfl
  have hBridge19 : (q11EdgeS003G033082E0LogP5 * (q11EdgeS003G033082E0LogY ^ 2)) = q11EdgeS003G033082E0LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G033082E0LogY ^ 2) 5 q11EdgeS003G033082E0LogP5 q11EdgeS003G033082E0LogP6 q11EdgeS003G033082E0LogP5_exact hBridge19
def q11EdgeS003G033082E0LogPositive : QI := ⟨((937082005807 : Rat) / 549755813888), ((937082006499 : Rat) / 549755813888)⟩
theorem q11EdgeS003G033082E0LogPositive_exact : logPos q11EdgeS003G033082E0LogArgument q11EdgeS003G033082E0LogK = q11EdgeS003G033082E0LogPositive := by
  refine q11LogPos082_exact q11EdgeS003G033082E0LogArgument q11EdgeS003G033082E0LogK q11EdgeS003G033082E0LogDown q11EdgeS003G033082E0LogUp q11EdgeS003G033082E0LogY q11EdgeS003G033082E0LogH0 q11EdgeS003G033082E0LogP6 q11EdgeS003G033082E0LogPositive
    q11EdgeS003G033082E0LogDown_exact q11EdgeS003G033082E0LogUp_exact q11EdgeS003G033082E0LogY_exact q11EdgeS003G033082E0LogH0_exact q11EdgeS003G033082E0LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G033082E0LogDown = N3.frac (94469831627) (137438953472) := rfl
  have hBridge5 : q11EdgeS003G033082E0LogUp = N3.frac (755758653017) (1099511627776) := rfl
  have hBridge6 : q11EdgeS003G033082E0LogY = N3.frac (-42969121845) (231908785099) := rfl
  have hBridge7 : q11EdgeS003G033082E0LogH0 = N3.frac (35051619763380212508417121599955512371312645094368842852863387612606808501781676019277984977046760087899666670037052) (34646768385046594700732610770587002297894189215134041649558514736675714908267509873518265002985241208885303660123077) := rfl
  have hBridge8 : q11EdgeS003G033082E0LogP6 = N3.frac (39616649009457565610928104019838213969690033248274982181385893580770204065192799430719318343314496443166054735532761953369140625) (24199500907856758653831235579973324163712299302957646961818704046918858696041092332699850313526869804650014741667302480507401642187238801) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (137438953472 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 137438953471 rfl
  have hInt11 : (0 : Int) * 137438953472 < (94469831627 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 94469831626 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS003G033082E0LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (231908785099 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 231908785098 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-42969121845 : Int) * 1 < (0 : Int) * 231908785099 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 42969121844 rfl
  have hBridge16 : q11EdgeS003G033082E0LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS003G033082E0LogY) = N3.frac (42969121845) (231908785099) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-42969121845) (231908785099))
  have hInt18 : (231908785099 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (34646768385046594700732610770587002297894189215134041649558514736675714908267509873518265002985241208885303660123077 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (8034889963782598015553951249057273905984962706933363943386781062293352942313600445661607989628636896980060855854840799883629623 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-42969121845 : Int) * (35051619763380212508417121599955512371312645094368842852863387612606808501781676019277984977046760087899666670037052 : Int) * (8034889963782598015553951249057273905984962706933363943386781062293352942313600445661607989628636896980060855854840799883629623 : Int) = (-1506137320477294420336168386112669757662337929649176331916344309465565612589638736460670305404801762479443687279707498052600940 : Int) * 231908785099 * 34646768385046594700732610770587002297894189215134041649558514736675714908267509873518265002985241208885303660123077 := rfl
  have hBridge22 : (q11EdgeS003G033082E0LogY * q11EdgeS003G033082E0LogH0) = N3.frac (-1506137320477294420336168386112669757662337929649176331916344309465565612589638736460670305404801762479443687279707498052600940) (8034889963782598015553951249057273905984962706933363943386781062293352942313600445661607989628636896980060855854840799883629623) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (8034889963782598015553951249057273905984962706933363943386781062293352942313600445661607989628636896980060855854840799883629623 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (8034889963782598015553951249057273905984962706933363943386781062293352942313600445661607989628636896980060855854840799883629623 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-1506137320477294420336168386112669757662337929649176331916344309465565612589638736460670305404801762479443687279707498052600940 : Int) * (8034889963782598015553951249057273905984962706933363943386781062293352942313600445661607989628636896980060855854840799883629623 : Int) = (-3012274640954588840672336772225339515324675859298352663832688618931131225179277472921340610809603524958887374559414996105201880 : Int) * 1 * 8034889963782598015553951249057273905984962706933363943386781062293352942313600445661607989628636896980060855854840799883629623 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS003G033082E0LogY * q11EdgeS003G033082E0LogH0)) = N3.frac (-3012274640954588840672336772225339515324675859298352663832688618931131225179277472921340610809603524958887374559414996105201880) (8034889963782598015553951249057273905984962706933363943386781062293352942313600445661607989628636896980060855854840799883629623) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (231908785099 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (24199500907856758653831235579973324163712299302957646961818704046918858696041092332699850313526869804650014741667302480507401642187238801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (5612076855543208443326056545129676261635019513112772444367124095015587214430541043857306196829170622288732379632504451907020643916880055421303426299 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (42969121845 : Int) * (39616649009457565610928104019838213969690033248274982181385893580770204065192799430719318343314496443166054735532761953369140625 : Int) * (5612076855543208443326056545129676261635019513112772444367124095015587214430541043857306196829170622288732379632504451907020643916880055421303426299 : Int) = (1702292618377980694093051565163262513250792175527228845417174352236318247422783722155225025889224138821221323499046499363698811778564453125 : Int) * 231908785099 * 24199500907856758653831235579973324163712299302957646961818704046918858696041092332699850313526869804650014741667302480507401642187238801 := rfl
  have hBridge32 : ((-q11EdgeS003G033082E0LogY) * q11EdgeS003G033082E0LogP6) = N3.frac (1702292618377980694093051565163262513250792175527228845417174352236318247422783722155225025889224138821221323499046499363698811778564453125) (5612076855543208443326056545129676261635019513112772444367124095015587214430541043857306196829170622288732379632504451907020643916880055421303426299) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (231908785099 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (231908785099 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (53781684606094164439801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-42969121845 : Int) * (-42969121845 : Int) * (53781684606094164439801 : Int) = (1846345432130456204025 : Int) * 231908785099 * 231908785099 := rfl
  have hBridge37 : (q11EdgeS003G033082E0LogY * q11EdgeS003G033082E0LogY) = N3.frac (1846345432130456204025) (53781684606094164439801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS003G033082E0LogY ^ 2) = (q11EdgeS003G033082E0LogY * q11EdgeS003G033082E0LogY) := pow_two q11EdgeS003G033082E0LogY
  have hBridge39 : (q11EdgeS003G033082E0LogY ^ 2) = N3.frac (1846345432130456204025) (53781684606094164439801) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (53781684606094164439801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (53781684606094164439801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 53781684606094164439801 - (1846345432130456204025 : Int) * 1) * (53781684606094164439801 : Int) = (51935339173963708235776 : Int) * 1 * 53781684606094164439801 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS003G033082E0LogY ^ 2)) = N3.frac (51935339173963708235776) (53781684606094164439801) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (5612076855543208443326056545129676261635019513112772444367124095015587214430541043857306196829170622288732379632504451907020643916880055421303426299 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (53781684606094164439801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (5419412149279561085773537709990594984099564283655288623474352601090554953277878399959068907937000508403922593979197055915842969719744404533568077824 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (51935339173963708235776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1702292618377980694093051565163262513250792175527228845417174352236318247422783722155225025889224138821221323499046499363698811778564453125 : Int) * 53781684606094164439801 * (5419412149279561085773537709990594984099564283655288623474352601090554953277878399959068907937000508403922593979197055915842969719744404533568077824 : Int) = (1702292618377980694093051565163262513250792175527228845417174352236318247422783722155225025889224138821221323499046499363698811778564453125 : Int) * 5612076855543208443326056545129676261635019513112772444367124095015587214430541043857306196829170622288732379632504451907020643916880055421303426299 * (51935339173963708235776 : Int) := rfl
  have hBridge50 : (((-q11EdgeS003G033082E0LogY) * q11EdgeS003G033082E0LogP6) / ((1 : Rat) - (q11EdgeS003G033082E0LogY ^ 2))) = N3.frac (1702292618377980694093051565163262513250792175527228845417174352236318247422783722155225025889224138821221323499046499363698811778564453125) (5419412149279561085773537709990594984099564283655288623474352601090554953277878399959068907937000508403922593979197055915842969719744404533568077824) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (5419412149279561085773537709990594984099564283655288623474352601090554953277878399959068907937000508403922593979197055915842969719744404533568077824 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (2709706074639780542886768854995297492049782141827644311737176300545277476638939199979534453968500254201961296989598527957921484859872202266784038912 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (1702292618377980694093051565163262513250792175527228845417174352236318247422783722155225025889224138821221323499046499363698811778564453125 : Int) * (2709706074639780542886768854995297492049782141827644311737176300545277476638939199979534453968500254201961296989598527957921484859872202266784038912 : Int) = (1702292618377980694093051565163262513250792175527228845417174352236318247422783722155225025889224138821221323499046499363698811778564453125 : Int) * 1 * 5419412149279561085773537709990594984099564283655288623474352601090554953277878399959068907937000508403922593979197055915842969719744404533568077824 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS003G033082E0LogY) * q11EdgeS003G033082E0LogP6) / ((1 : Rat) - (q11EdgeS003G033082E0LogY ^ 2)))) = N3.frac (1702292618377980694093051565163262513250792175527228845417174352236318247422783722155225025889224138821221323499046499363698811778564453125) (2709706074639780542886768854995297492049782141827644311737176300545277476638939199979534453968500254201961296989598527957921484859872202266784038912) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge61 : (q11EdgeS003G033082E0LogK : Rat) = (3 : Rat) := by simp only [q11EdgeS003G033082E0LogK, Int.cast_ofNat]
  have hBridge62 : (q11EdgeS003G033082E0LogK : Rat) = N3.frac (3) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (3 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS003G033082E0LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((755758653017 : Int) * 137438953472 - (94469831627 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 137438953472 := rfl
  have hBridge71 : (q11EdgeS003G033082E0LogUp - q11EdgeS003G033082E0LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (755758653016 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (94469831627 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 137438953472 * (755758653016 : Int) = (1 : Int) * 1099511627776 * (94469831627 : Int) := rfl
  have hBridge77 : ((q11EdgeS003G033082E0LogUp - q11EdgeS003G033082E0LogDown) / q11EdgeS003G033082E0LogDown) = N3.frac (1) (755758653016) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (8034889963782598015553951249057273905984962706933363943386781062293352942313600445661607989628636896980060855854840799883629623 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (2709706074639780542886768854995297492049782141827644311737176300545277476638939199979534453968500254201961296989598527957921484859872202266784038912 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (208647367747263101802281201834637906887833224920728612003762575141986365701198318398424152955574519573551019868199086652759954334210159574542370996224 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-3012274640954588840672336772225339515324675859298352663832688618931131225179277472921340610809603524958887374559414996105201880 : Int) * 2709706074639780542886768854995297492049782141827644311737176300545277476638939199979534453968500254201961296989598527957921484859872202266784038912 - (1702292618377980694093051565163262513250792175527228845417174352236318247422783722155225025889224138821221323499046499363698811778564453125 : Int) * 8034889963782598015553951249057273905984962706933363943386781062293352942313600445661607989628636896980060855854840799883629623) * (208647367747263101802281201834637906887833224920728612003762575141986365701198318398424152955574519573551019868199086652759954334210159574542370996224 : Int) = (-78221752712629692520597412581254394786528755655701664357857723996907684752019348909109153933451903977100404652497476608353914430317022134485022120065 : Int) * 8034889963782598015553951249057273905984962706933363943386781062293352942313600445661607989628636896980060855854840799883629623 * 2709706074639780542886768854995297492049782141827644311737176300545277476638939199979534453968500254201961296989598527957921484859872202266784038912 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS003G033082E0LogY * q11EdgeS003G033082E0LogH0)) - ((2 : Rat) * (((-q11EdgeS003G033082E0LogY) * q11EdgeS003G033082E0LogP6) / ((1 : Rat) - (q11EdgeS003G033082E0LogY ^ 2))))) = N3.frac (-78221752712629692520597412581254394786528755655701664357857723996907684752019348909109153933451903977100404652497476608353914430317022134485022120065) (208647367747263101802281201834637906887833224920728612003762575141986365701198318398424152955574519573551019868199086652759954334210159574542370996224) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (3 : Int) * (693147180559945309417 : Int) * (1000000000000000000000 : Int) = (2079441541679835928251 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS003G033082E0LogK : Rat) * L2.lo) = N3.frac (2079441541679835928251) (1000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (208647367747263101802281201834637906887833224920728612003762575141986365701198318398424152955574519573551019868199086652759954334210159574542370996224 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (99490817903167296315327263753241494602123844585766130449181830950730498171424063872539593198573360239768514570331137968425728957276420390387712000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-78221752712629692520597412581254394786528755655701664357857723996907684752019348909109153933451903977100404652497476608353914430317022134485022120065 : Int) * 1000000000000000000000 + (2079441541679835928251 : Int) * 208647367747263101802281201834637906887833224920728612003762575141986365701198318398424152955574519573551019868199086652759954334210159574542370996224) * (99490817903167296315327263753241494602123844585766130449181830950730498171424063872539593198573360239768514570331137968425728957276420390387712000000000000000000000 : Int) = (169586301490392097164710262611185280517530739478120637146043693965580696448772653054417956329126651394572543918438184402493785220981611812083914143271726491895848587 : Int) * 208647367747263101802281201834637906887833224920728612003762575141986365701198318398424152955574519573551019868199086652759954334210159574542370996224 * 1000000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS003G033082E0LogY * q11EdgeS003G033082E0LogH0)) - ((2 : Rat) * (((-q11EdgeS003G033082E0LogY) * q11EdgeS003G033082E0LogP6) / ((1 : Rat) - (q11EdgeS003G033082E0LogY ^ 2))))) + ((q11EdgeS003G033082E0LogK : Rat) * L2.lo)) = N3.frac (169586301490392097164710262611185280517530739478120637146043693965580696448772653054417956329126651394572543918438184402493785220981611812083914143271726491895848587) (99490817903167296315327263753241494602123844585766130449181830950730498171424063872539593198573360239768514570331137968425728957276420390387712000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (8034889963782598015553951249057273905984962706933363943386781062293352942313600445661607989628636896980060855854840799883629623 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (2709706074639780542886768854995297492049782141827644311737176300545277476638939199979534453968500254201961296989598527957921484859872202266784038912 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (208647367747263101802281201834637906887833224920728612003762575141986365701198318398424152955574519573551019868199086652759954334210159574542370996224 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-3012274640954588840672336772225339515324675859298352663832688618931131225179277472921340610809603524958887374559414996105201880 : Int) * 2709706074639780542886768854995297492049782141827644311737176300545277476638939199979534453968500254201961296989598527957921484859872202266784038912 + (1702292618377980694093051565163262513250792175527228845417174352236318247422783722155225025889224138821221323499046499363698811778564453125 : Int) * 8034889963782598015553951249057273905984962706933363943386781062293352942313600445661607989628636896980060855854840799883629623) * (208647367747263101802281201834637906887833224920728612003762575141986365701198318398424152955574519573551019868199086652759954334210159574542370996224 : Int) = (-78221752450476629290388385690924453751386328615079669326664481802662834507626338806000460721547249990159887274029392789500753528307405120586096338815 : Int) * 8034889963782598015553951249057273905984962706933363943386781062293352942313600445661607989628636896980060855854840799883629623 * 2709706074639780542886768854995297492049782141827644311737176300545277476638939199979534453968500254201961296989598527957921484859872202266784038912 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS003G033082E0LogY * q11EdgeS003G033082E0LogH0)) + ((2 : Rat) * (((-q11EdgeS003G033082E0LogY) * q11EdgeS003G033082E0LogP6) / ((1 : Rat) - (q11EdgeS003G033082E0LogY ^ 2))))) = N3.frac (-78221752450476629290388385690924453751386328615079669326664481802662834507626338806000460721547249990159887274029392789500753528307405120586096338815) (208647367747263101802281201834637906887833224920728612003762575141986365701198318398424152955574519573551019868199086652759954334210159574542370996224) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (208647367747263101802281201834637906887833224920728612003762575141986365701198318398424152955574519573551019868199086652759954334210159574542370996224 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (755758653016 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (208647367747263101802281201834637906887833224920728612003762575141986365701198318398424152955574519573551019868199086652759954334210159574542370996224 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-78221752450476629290388385690924453751386328615079669326664481802662834507626338806000460721547249990159887274029392789500753528307405120586096338815 : Int) * 755758653016 + (1 : Int) * 208647367747263101802281201834637906887833224920728612003762575141986365701198318398424152955574519573551019868199086652759954334210159574542370996224) * (208647367747263101802281201834637906887833224920728612003762575141986365701198318398424152955574519573551019868199086652759954334210159574542370996224 : Int) = (-78221752450200552573417146627478703991880093877022712578712014357957939946496242088837082413626228938974068852768686529180863037437111761893601863551 : Int) * 208647367747263101802281201834637906887833224920728612003762575141986365701198318398424152955574519573551019868199086652759954334210159574542370996224 * 755758653016 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS003G033082E0LogY * q11EdgeS003G033082E0LogH0)) + ((2 : Rat) * (((-q11EdgeS003G033082E0LogY) * q11EdgeS003G033082E0LogP6) / ((1 : Rat) - (q11EdgeS003G033082E0LogY ^ 2))))) + ((q11EdgeS003G033082E0LogUp - q11EdgeS003G033082E0LogDown) / q11EdgeS003G033082E0LogDown)) = N3.frac (-78221752450200552573417146627478703991880093877022712578712014357957939946496242088837082413626228938974068852768686529180863037437111761893601863551) (208647367747263101802281201834637906887833224920728612003762575141986365701198318398424152955574519573551019868199086652759954334210159574542370996224) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (3 : Int) * (693147180559945309418 : Int) * (500000000000000000000 : Int) = (1039720770839917964127 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS003G033082E0LogK : Rat) * L2.hi) = N3.frac (1039720770839917964127) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (208647367747263101802281201834637906887833224920728612003762575141986365701198318398424152955574519573551019868199086652759954334210159574542370996224 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (99490817903167296315327263753241494602123844585766130449181830950730498171424063872539593198573360239768514570331137968425728957276420390387712000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-78221752450200552573417146627478703991880093877022712578712014357957939946496242088837082413626228938974068852768686529180863037437111761893601863551 : Int) * 500000000000000000000 + (1039720770839917964127 : Int) * 208647367747263101802281201834637906887833224920728612003762575141986365701198318398424152955574519573551019868199086652759954334210159574542370996224) * (99490817903167296315327263753241494602123844585766130449181830950730498171424063872539593198573360239768514570331137968425728957276420390387712000000000000000000000 : Int) = (169586301615528062487112362247748333696344437953091867414431111431606969528422766420400980266795103654266456547849649874664474065893429187529137054875954739883417973 : Int) * 208647367747263101802281201834637906887833224920728612003762575141986365701198318398424152955574519573551019868199086652759954334210159574542370996224 * 500000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS003G033082E0LogY * q11EdgeS003G033082E0LogH0)) + ((2 : Rat) * (((-q11EdgeS003G033082E0LogY) * q11EdgeS003G033082E0LogP6) / ((1 : Rat) - (q11EdgeS003G033082E0LogY ^ 2))))) + ((q11EdgeS003G033082E0LogUp - q11EdgeS003G033082E0LogDown) / q11EdgeS003G033082E0LogDown)) + ((q11EdgeS003G033082E0LogK : Rat) * L2.hi)) = N3.frac (169586301615528062487112362247748333696344437953091867414431111431606969528422766420400980266795103654266456547849649874664474065893429187529137054875954739883417973) (99490817903167296315327263753241494602123844585766130449181830950730498171424063872539593198573360239768514570331137968425728957276420390387712000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (99490817903167296315327263753241494602123844585766130449181830950730498171424063872539593198573360239768514570331137968425728957276420390387712000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (1874164011614 : Int) * 99490817903167296315327263753241494602123844585766130449181830950730498171424063872539593198573360239768514570331137968425728957276420390387712000000000000000000000 ≤ (169586301490392097164710262611185280517530739478120637146043693965580696448772653054417956329126651394572543918438184402493785220981611812083914143271726491895848587 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 54517719152949875995826246919851694401281359496496931772962032740947350683813508595447546674034049617602432737521491263802617729591179643237305382266552149199552512 rfl
  have hInt115 : (169586301490392097164710262611185280517530739478120637146043693965580696448772653054417956329126651394572543918438184402493785220981611812083914143271726491895848587 : Int) * 1099511627776 < ((1874164011614 : Int)+1) * 99490817903167296315327263753241494602123844585766130449181830950730498171424063872539593198573360239768514570331137968425728957276420390387712000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 44973098750217420319501016833389800200842485089269198676219798209783147487610555277092046524539310622166081832809646704623111227685240747150406617733447850800447487 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS003G033082E0LogY * q11EdgeS003G033082E0LogH0)) - ((2 : Rat) * (((-q11EdgeS003G033082E0LogY) * q11EdgeS003G033082E0LogP6) / ((1 : Rat) - (q11EdgeS003G033082E0LogY ^ 2))))) + ((q11EdgeS003G033082E0LogK : Rat) * L2.lo))) = N3.frac (1874164011614) 1099511627776 := root129_rdn_cert (1874164011614 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (99490817903167296315327263753241494602123844585766130449181830950730498171424063872539593198573360239768514570331137968425728957276420390387712000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((1874164012998 : Int)-1) * 99490817903167296315327263753241494602123844585766130449181830950730498171424063872539593198573360239768514570331137968425728957276420390387712000000000000000000000 < (169586301615528062487112362247748333696344437953091867414431111431606969528422766420400980266795103654266456547849649874664474065893429187529137054875954739883417973 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 47165484028000281695801082884765466526470484545909253221890520069453027179262248961803259305676188700271436153572200915217007470518955998166769811319563963804418047 rfl
  have hInt119 : (169586301615528062487112362247748333696344437953091867414431111431606969528422766420400980266795103654266456547849649874664474065893429187529137054875954739883417973 : Int) * 1099511627776 ≤ (1874164012998 : Int) * 99490817903167296315327263753241494602123844585766130449181830950730498171424063872539593198573360239768514570331137968425728957276420390387712000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 52325333875167014619526180868476028075653360039856877227291310881277470992161814910736333892897171539497078416758937053208721486757464392220942188680436036195581952 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS003G033082E0LogY * q11EdgeS003G033082E0LogH0)) + ((2 : Rat) * (((-q11EdgeS003G033082E0LogY) * q11EdgeS003G033082E0LogP6) / ((1 : Rat) - (q11EdgeS003G033082E0LogY ^ 2))))) + ((q11EdgeS003G033082E0LogUp - q11EdgeS003G033082E0LogDown) / q11EdgeS003G033082E0LogDown)) + ((q11EdgeS003G033082E0LogK : Rat) * L2.hi))) = N3.frac (1874164012998) 1099511627776 := root129_rup_cert (1874164012998 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS003G033082E0LogPositive.lo = N3.frac (937082005807) (549755813888) := rfl
  have hBridge122 : q11EdgeS003G033082E0LogPositive.hi = N3.frac (937082006499) (549755813888) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (1874164011614 : Int) * 549755813888 = (937082005807 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS003G033082E0LogY * q11EdgeS003G033082E0LogH0)) - ((2 : Rat) * (((-q11EdgeS003G033082E0LogY) * q11EdgeS003G033082E0LogP6) / ((1 : Rat) - (q11EdgeS003G033082E0LogY ^ 2))))) + ((q11EdgeS003G033082E0LogK : Rat) * L2.lo))) = q11EdgeS003G033082E0LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (1874164012998 : Int) * 549755813888 = (937082006499 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS003G033082E0LogY * q11EdgeS003G033082E0LogH0)) + ((2 : Rat) * (((-q11EdgeS003G033082E0LogY) * q11EdgeS003G033082E0LogP6) / ((1 : Rat) - (q11EdgeS003G033082E0LogY ^ 2))))) + ((q11EdgeS003G033082E0LogUp - q11EdgeS003G033082E0LogDown) / q11EdgeS003G033082E0LogDown)) + ((q11EdgeS003G033082E0LogK : Rat) * L2.hi))) = q11EdgeS003G033082E0LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS003G033082E0LogValue : QI := ⟨((937082005807 : Rat) / 549755813888), ((937082006499 : Rat) / 549755813888)⟩
theorem q11EdgeS003G033082E0LogValue_exact : logI q11EdgeS003G033082E0LogArgument = q11EdgeS003G033082E0LogValue := by
  refine q11LogI082_exact q11EdgeS003G033082E0LogArgument q11EdgeS003G033082E0LogK q11EdgeS003G033082E0LogPositive q11EdgeS003G033082E0LogValue q11EdgeS003G033082E0LogK_exact q11EdgeS003G033082E0LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G033082E0LogArgument = N3.frac (9355230872951851105302039765032184846580721) (1701301249461360788202647913398418025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (1701301249461360788202647913398418025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1701301249461360788202647913398418024999999 rfl
  have hInt7 : (0 : Int) * 1701301249461360788202647913398418025000000 < (9355230872951851105302039765032184846580721 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 9355230872951851105302039765032184846580720 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS003G033082E0LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS003G033082E0LogPositive.lo = N3.frac (937082005807) (549755813888) := rfl
  have hBridge10 : q11EdgeS003G033082E0LogPositive.hi = N3.frac (937082006499) (549755813888) := rfl
  have hBridge11 : q11EdgeS003G033082E0LogValue.lo = N3.frac (937082005807) (549755813888) := rfl
  have hBridge12 : q11EdgeS003G033082E0LogValue.hi = N3.frac (937082006499) (549755813888) := rfl
  have hInt13 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (937082005807 : Int) * 549755813888 = (937082005807 : Int) * 549755813888 := rfl
  have hBridge16 : q11EdgeS003G033082E0LogPositive.lo = q11EdgeS003G033082E0LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (937082006499 : Int) * 549755813888 = (937082006499 : Int) * 549755813888 := rfl
  have hBridge20 : q11EdgeS003G033082E0LogPositive.hi = q11EdgeS003G033082E0LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS003G033082E0AtanMagnitude : Rat := ((2999838223325144953561 : Rat) / 596826194825000000000)
def q11EdgeS003G033082E0AtanReduced : Rat := ((596826194825000000000 : Rat) / 2999838223325144953561)
def q11EdgeS003G033082E0AtanRatio : Rat := ((-612533444025144953561 : Rat) / 12596179088125579814244)
def q11EdgeS003G033082E0AtanDown : Rat := ((-53467614219 : Rat) / 1099511627776)
def q11EdgeS003G033082E0AtanUp : Rat := ((-26733807109 : Rat) / 549755813888)
def q11EdgeS003G033082E0AtanIndex : Nat := 1
theorem q11EdgeS003G033082E0AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS003G033082E0AtanArgument = q11EdgeS003G033082E0AtanMagnitude := by
  have hBridge1 : q11EdgeS003G033082E0AtanArgument = N3.frac (2999838223325144953561) (596826194825000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (596826194825000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 596826194824999999999 rfl
  have hInt5 : (0 : Int) * 596826194825000000000 ≤ (2999838223325144953561 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2999838223325144953561 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS003G033082E0AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS003G033082E0AtanMagnitude = N3.frac (2999838223325144953561) (596826194825000000000) := rfl
  have hInt8 : (596826194825000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (596826194825000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (2999838223325144953561 : Int) * 596826194825000000000 = (2999838223325144953561 : Int) * 596826194825000000000 := rfl
  have hBridge11 : q11EdgeS003G033082E0AtanArgument = q11EdgeS003G033082E0AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS003G033082E0AtanReduced_exact : q11AtanPArg082 q11EdgeS003G033082E0AtanMagnitude = q11EdgeS003G033082E0AtanReduced := by
  have hBridge1 : q11EdgeS003G033082E0AtanMagnitude = N3.frac (2999838223325144953561) (596826194825000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (596826194825000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 596826194824999999999 rfl
  have hInt5 : (1 : Int) * 596826194825000000000 < (2999838223325144953561 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2403012028500144953560 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS003G033082E0AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (596826194825000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (2999838223325144953561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (2999838223325144953561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 596826194825000000000 * (2999838223325144953561 : Int) = (596826194825000000000 : Int) * 1 * (2999838223325144953561 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS003G033082E0AtanMagnitude) = N3.frac (596826194825000000000) (2999838223325144953561) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS003G033082E0AtanReduced = N3.frac (596826194825000000000) (2999838223325144953561) := rfl
  have hInt14 : (2999838223325144953561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (2999838223325144953561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (596826194825000000000 : Int) * 2999838223325144953561 = (596826194825000000000 : Int) * 2999838223325144953561 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS003G033082E0AtanMagnitude) = q11EdgeS003G033082E0AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS003G033082E0AtanIndex_exact : atIdx q11EdgeS003G033082E0AtanReduced = q11EdgeS003G033082E0AtanIndex := by
  have hBridge1 : q11EdgeS003G033082E0AtanReduced = N3.frac (596826194825000000000) (2999838223325144953561) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt11 : 0 < (2999838223325144953561 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2999838223325144953560 rfl
  have hInt12 : (1 : Int) * 2999838223325144953561 ≤ (596826194825000000000 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1774771335274855046439 rfl
  have hBridge13 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS003G033082E0AtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt10 hInt11 hInt12
  have hBridge14 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge15 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3 : Int) * 1 * (8 : Int) = (3 : Int) * 1 * (8 : Int) := rfl
  have hBridge21 : ((3 : Rat) / (8 : Rat)) = N3.frac (3) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge14 hBridge15).trans (N3.div hInt16 hInt19 hInt17 hInt18 hInt20)
  have hInt22 : 0 < (2999838223325144953561 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2999838223325144953560 rfl
  have hInt23 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt24 : (596826194825000000000 : Int) * 8 < (3 : Int) * 2999838223325144953561 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4224905111375434860682 rfl
  have hBridge25 : q11EdgeS003G033082E0AtanReduced < ((3 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge21] using N3.lt hInt22 hInt23 hInt24
  simp only [atIdx, if_neg (not_lt_of_ge hBridge13), if_pos hBridge25, q11EdgeS003G033082E0AtanIndex]
theorem q11EdgeS003G033082E0AtanRatio_exact : (q11EdgeS003G033082E0AtanReduced - (q11EdgeS003G033082E0AtanIndex : Rat) / 4) / (1 + q11EdgeS003G033082E0AtanReduced * ((q11EdgeS003G033082E0AtanIndex : Rat) / 4)) = q11EdgeS003G033082E0AtanRatio := by
  have hBridge1 : q11EdgeS003G033082E0AtanReduced = N3.frac (596826194825000000000) (2999838223325144953561) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (q11EdgeS003G033082E0AtanIndex : Rat) = (1 : Rat) := by simp only [q11EdgeS003G033082E0AtanIndex, Nat.cast_one]
  have hBridge4 : (q11EdgeS003G033082E0AtanIndex : Rat) = N3.frac (1) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) * 1 * (4 : Int) = (1 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS003G033082E0AtanIndex : Rat) / (4 : Rat)) = N3.frac (1) (4) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (2999838223325144953561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11999352893300579814244 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((596826194825000000000 : Int) * 4 - (1 : Int) * 2999838223325144953561) * (11999352893300579814244 : Int) = (-612533444025144953561 : Int) * 2999838223325144953561 * 4 := rfl
  have hBridge16 : (q11EdgeS003G033082E0AtanReduced - ((q11EdgeS003G033082E0AtanIndex : Rat) / (4 : Rat))) = N3.frac (-612533444025144953561) (11999352893300579814244) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (2999838223325144953561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (2999838223325144953561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (596826194825000000000 : Int) * (1 : Int) * (2999838223325144953561 : Int) = (149206548706250000000 : Int) * 2999838223325144953561 * 4 := rfl
  have hBridge22 : (q11EdgeS003G033082E0AtanReduced * ((q11EdgeS003G033082E0AtanIndex : Rat) / (4 : Rat))) = N3.frac (149206548706250000000) (2999838223325144953561) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (2999838223325144953561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2999838223325144953561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 2999838223325144953561 + (149206548706250000000 : Int) * 1) * (2999838223325144953561 : Int) = (3149044772031394953561 : Int) * 1 * 2999838223325144953561 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS003G033082E0AtanReduced * ((q11EdgeS003G033082E0AtanIndex : Rat) / (4 : Rat)))) = N3.frac (3149044772031394953561) (2999838223325144953561) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (11999352893300579814244 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (2999838223325144953561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (12596179088125579814244 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (3149044772031394953561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (-612533444025144953561 : Int) * 2999838223325144953561 * (12596179088125579814244 : Int) = (-612533444025144953561 : Int) * 11999352893300579814244 * (3149044772031394953561 : Int) := rfl
  have hBridge33 : ((q11EdgeS003G033082E0AtanReduced - ((q11EdgeS003G033082E0AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS003G033082E0AtanReduced * ((q11EdgeS003G033082E0AtanIndex : Rat) / (4 : Rat))))) = N3.frac (-612533444025144953561) (12596179088125579814244) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS003G033082E0AtanRatio = N3.frac (-612533444025144953561) (12596179088125579814244) := rfl
  have hInt35 : (12596179088125579814244 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (12596179088125579814244 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (-612533444025144953561 : Int) * 12596179088125579814244 = (-612533444025144953561 : Int) * 12596179088125579814244 := rfl
  have hBridge38 : ((q11EdgeS003G033082E0AtanReduced - ((q11EdgeS003G033082E0AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS003G033082E0AtanReduced * ((q11EdgeS003G033082E0AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS003G033082E0AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS003G033082E0AtanDown_exact : rdn q11EdgeS003G033082E0AtanRatio = q11EdgeS003G033082E0AtanDown := by
  have hBridge1 : q11EdgeS003G033082E0AtanRatio = N3.frac (-612533444025144953561) (12596179088125579814244) := rfl
  have hInt2 : 0 < (12596179088125579814244 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (-53467614219 : Int) * 12596179088125579814244 ≤ (-612533444025144953561 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 10007195969484835425100 rfl
  have hInt4 : (-612533444025144953561 : Int) * 1099511627776 < ((-53467614219 : Int)+1) * 12596179088125579814244 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2588983118640744389143 rfl
  have hBridge5 : (rdn q11EdgeS003G033082E0AtanRatio) = N3.frac (-53467614219) 1099511627776 := root129_rdn_cert (-53467614219 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS003G033082E0AtanDown = N3.frac (-53467614219) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (-53467614219 : Int) * 1099511627776 = (-53467614219 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS003G033082E0AtanRatio) = q11EdgeS003G033082E0AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS003G033082E0AtanUp_exact : rup q11EdgeS003G033082E0AtanRatio = q11EdgeS003G033082E0AtanUp := by
  have hBridge1 : q11EdgeS003G033082E0AtanRatio = N3.frac (-612533444025144953561) (12596179088125579814244) := rfl
  have hInt2 : 0 < (12596179088125579814244 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((-53467614218 : Int)-1) * 12596179088125579814244 < (-612533444025144953561 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 10007195969484835425099 rfl
  have hInt4 : (-612533444025144953561 : Int) * 1099511627776 ≤ (-53467614218 : Int) * 12596179088125579814244 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2588983118640744389144 rfl
  have hBridge5 : (rup q11EdgeS003G033082E0AtanRatio) = N3.frac (-53467614218) 1099511627776 := root129_rup_cert (-53467614218 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS003G033082E0AtanUp = N3.frac (-26733807109) (549755813888) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (-53467614218 : Int) * 549755813888 = (-26733807109 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS003G033082E0AtanRatio) = q11EdgeS003G033082E0AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS003G033082E0AtanH0 : Rat := ((993383667456913125556387310464105728248467524254907491065087024825835748514736228024481231791297849177823890481864254249557 : Rat) / (385 * 2 ^ 400))
def q11EdgeS003G033082E0AtanH1 : Rat := ((821190186425489264317292216869598437347158848501893381251876858971053802060682216046471614532295369 : Rat) / (1155 * 2 ^ 320))
def q11EdgeS003G033082E0AtanH2 : Rat := ((135817849215795681058969047010490917407163060967843755008662301177686923877 : Rat) / (385 * 2 ^ 240))
def q11EdgeS003G033082E0AtanH3 : Rat := ((16047006706494383862362352448043019028761983090775 : Rat) / (77 * 2 ^ 160))
def q11EdgeS003G033082E0AtanH4 : Rat := ((13272454943828474622948287 : Rat) / (99 * 2 ^ 80))
def q11EdgeS003G033082E0AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS003G033082E0AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS003G033082E0AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS003G033082E0AtanP1 : Rat := ((2858785770271810979961 : Rat) / (1 * 2 ^ 80))
def q11EdgeS003G033082E0AtanP2 : Rat := ((8172656080308591623358405118767359143561521 : Rat) / (1 * 2 ^ 160))
def q11EdgeS003G033082E0AtanP3 : Rat := ((23363872907711596599671111567860090173351257835547660706701680681 : Rat) / (1 * 2 ^ 240))
def q11EdgeS003G033082E0AtanP4 : Rat := ((66792307407004992813849508016001335384055623373625084344859097803736426995988311833441 : Rat) / (1 * 2 ^ 320))
def q11EdgeS003G033082E0AtanP5 : Rat := ((190944897978766354305339618410397747523542748828423567723850732473147381373275174024896059389719650820675801 : Rat) / (1 * 2 ^ 400))
def q11EdgeS003G033082E0AtanP6 : Rat := ((545870557247699935681044787062464793755404759163542682419105258192118358808695960645697403300225232569403755580778397350088623761 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS003G033082E0AtanH6_exact : hsum (-q11EdgeS003G033082E0AtanDown ^ 2) 6 0 = q11EdgeS003G033082E0AtanH6 := by
  have hBridge1 : q11EdgeS003G033082E0AtanDown = N3.frac (-53467614219) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-53467614219 : Int) * (-53467614219 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2858785770271810979961 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G033082E0AtanDown * q11EdgeS003G033082E0AtanDown) = N3.frac (2858785770271810979961) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G033082E0AtanDown ^ 2) = (q11EdgeS003G033082E0AtanDown * q11EdgeS003G033082E0AtanDown) := pow_two q11EdgeS003G033082E0AtanDown
  have hBridge8 : (q11EdgeS003G033082E0AtanDown ^ 2) = N3.frac (2858785770271810979961) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G033082E0AtanDown ^ 2)) = N3.frac (-2858785770271810979961) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2858785770271810979961) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G033082E0AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS003G033082E0AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS003G033082E0AtanH5_exact : hsum (-q11EdgeS003G033082E0AtanDown ^ 2) 5 1 = q11EdgeS003G033082E0AtanH5 := by
  have hBridge1 : q11EdgeS003G033082E0AtanDown = N3.frac (-53467614219) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-53467614219 : Int) * (-53467614219 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2858785770271810979961 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G033082E0AtanDown * q11EdgeS003G033082E0AtanDown) = N3.frac (2858785770271810979961) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G033082E0AtanDown ^ 2) = (q11EdgeS003G033082E0AtanDown * q11EdgeS003G033082E0AtanDown) := pow_two q11EdgeS003G033082E0AtanDown
  have hBridge8 : (q11EdgeS003G033082E0AtanDown ^ 2) = N3.frac (2858785770271810979961) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G033082E0AtanDown ^ 2)) = N3.frac (-2858785770271810979961) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2858785770271810979961) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G033082E0AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G033082E0AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-2858785770271810979961 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS003G033082E0AtanDown ^ 2)) * q11EdgeS003G033082E0AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS003G033082E0AtanDown ^ 2)) * q11EdgeS003G033082E0AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS003G033082E0AtanDown ^ 2)) * q11EdgeS003G033082E0AtanH6)) = q11EdgeS003G033082E0AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G033082E0AtanDown ^ 2) 5 0 q11EdgeS003G033082E0AtanH6 q11EdgeS003G033082E0AtanH5 q11EdgeS003G033082E0AtanH6_exact hBridge33
private theorem root158SharedFracBridge_b9a9a279582c6c60 : q11EdgeS003G033082E0AtanH4 = N3.frac (13272454943828474622948287) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS003G033082E0AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G033082E0AtanH4_exact : hsum (-q11EdgeS003G033082E0AtanDown ^ 2) 4 2 = q11EdgeS003G033082E0AtanH4 := by
  have hBridge1 : q11EdgeS003G033082E0AtanDown = N3.frac (-53467614219) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-53467614219 : Int) * (-53467614219 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2858785770271810979961 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G033082E0AtanDown * q11EdgeS003G033082E0AtanDown) = N3.frac (2858785770271810979961) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G033082E0AtanDown ^ 2) = (q11EdgeS003G033082E0AtanDown * q11EdgeS003G033082E0AtanDown) := pow_two q11EdgeS003G033082E0AtanDown
  have hBridge8 : (q11EdgeS003G033082E0AtanDown ^ 2) = N3.frac (2858785770271810979961) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G033082E0AtanDown ^ 2)) = N3.frac (-2858785770271810979961) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2858785770271810979961) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G033082E0AtanH4 = N3.frac (13272454943828474622948287) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_b9a9a279582c6c60
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G033082E0AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-2858785770271810979961 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-2858785770271810979961 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS003G033082E0AtanDown ^ 2)) * q11EdgeS003G033082E0AtanH5) = N3.frac (-2858785770271810979961) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-2858785770271810979961 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13272454943828474622948287 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS003G033082E0AtanDown ^ 2)) * q11EdgeS003G033082E0AtanH5)) = N3.frac (13272454943828474622948287) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (13272454943828474622948287 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13272454943828474622948287 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS003G033082E0AtanDown ^ 2)) * q11EdgeS003G033082E0AtanH5)) = q11EdgeS003G033082E0AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G033082E0AtanDown ^ 2) 4 1 q11EdgeS003G033082E0AtanH5 q11EdgeS003G033082E0AtanH4 q11EdgeS003G033082E0AtanH5_exact hBridge33
private theorem root158SharedFracBridge_b75fd81c3d8eee7a : q11EdgeS003G033082E0AtanH3 = N3.frac (16047006706494383862362352448043019028761983090775) (((77 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS003G033082E0AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G033082E0AtanH3_exact : hsum (-q11EdgeS003G033082E0AtanDown ^ 2) 3 3 = q11EdgeS003G033082E0AtanH3 := by
  have hBridge1 : q11EdgeS003G033082E0AtanDown = N3.frac (-53467614219) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-53467614219 : Int) * (-53467614219 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2858785770271810979961 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G033082E0AtanDown * q11EdgeS003G033082E0AtanDown) = N3.frac (2858785770271810979961) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G033082E0AtanDown ^ 2) = (q11EdgeS003G033082E0AtanDown * q11EdgeS003G033082E0AtanDown) := pow_two q11EdgeS003G033082E0AtanDown
  have hBridge8 : (q11EdgeS003G033082E0AtanDown ^ 2) = N3.frac (2858785770271810979961) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G033082E0AtanDown ^ 2)) = N3.frac (-2858785770271810979961) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2858785770271810979961) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G033082E0AtanH3 = N3.frac (16047006706494383862362352448043019028761983090775) (((77 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_b75fd81c3d8eee7a
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G033082E0AtanH4 = N3.frac (13272454943828474622948287) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_b9a9a279582c6c60
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((11 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-2858785770271810979961 : Int) * (13272454943828474622948287 : Int) * (((11 * 2 ^ 160 : Nat) : Int) : Int) = (-4215900592221176839740101690870598207610697423 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G033082E0AtanDown ^ 2)) * q11EdgeS003G033082E0AtanH4) = N3.frac (-4215900592221176839740101690870598207610697423) (((11 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 160 : Nat) : Int) + (-4215900592221176839740101690870598207610697423 : Int) * 7) * (((77 * 2 ^ 160 : Nat) : Int) : Int) = (16047006706494383862362352448043019028761983090775 : Int) * 7 * ((11 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS003G033082E0AtanDown ^ 2)) * q11EdgeS003G033082E0AtanH4)) = N3.frac (16047006706494383862362352448043019028761983090775) (((77 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt31 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt32 : (16047006706494383862362352448043019028761983090775 : Int) * ((77 * 2 ^ 160 : Nat) : Int) = (16047006706494383862362352448043019028761983090775 : Int) * ((77 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS003G033082E0AtanDown ^ 2)) * q11EdgeS003G033082E0AtanH4)) = q11EdgeS003G033082E0AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G033082E0AtanDown ^ 2) 3 2 q11EdgeS003G033082E0AtanH4 q11EdgeS003G033082E0AtanH3 q11EdgeS003G033082E0AtanH4_exact hBridge33
private theorem root158SharedFracBridge_310b00c48f9e1560 : q11EdgeS003G033082E0AtanH2 = N3.frac (135817849215795681058969047010490917407163060967843755008662301177686923877) (((385 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS003G033082E0AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G033082E0AtanH2_exact : hsum (-q11EdgeS003G033082E0AtanDown ^ 2) 2 4 = q11EdgeS003G033082E0AtanH2 := by
  have hBridge1 : q11EdgeS003G033082E0AtanDown = N3.frac (-53467614219) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-53467614219 : Int) * (-53467614219 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2858785770271810979961 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G033082E0AtanDown * q11EdgeS003G033082E0AtanDown) = N3.frac (2858785770271810979961) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G033082E0AtanDown ^ 2) = (q11EdgeS003G033082E0AtanDown * q11EdgeS003G033082E0AtanDown) := pow_two q11EdgeS003G033082E0AtanDown
  have hBridge8 : (q11EdgeS003G033082E0AtanDown ^ 2) = N3.frac (2858785770271810979961) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G033082E0AtanDown ^ 2)) = N3.frac (-2858785770271810979961) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2858785770271810979961) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G033082E0AtanH2 = N3.frac (135817849215795681058969047010490917407163060967843755008662301177686923877) (((385 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_310b00c48f9e1560
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G033082E0AtanH3 = N3.frac (16047006706494383862362352448043019028761983090775) (((77 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_b75fd81c3d8eee7a
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt22 : (((77 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt23 : (-2858785770271810979961 : Int) * (16047006706494383862362352448043019028761983090775 : Int) * (((77 * 2 ^ 240 : Nat) : Int) : Int) = (-45874954427982463788972109342761662310639818315780953340275264368959775 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((77 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G033082E0AtanDown ^ 2)) * q11EdgeS003G033082E0AtanH3) = N3.frac (-45874954427982463788972109342761662310639818315780953340275264368959775) (((77 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((77 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt27 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((77 * 2 ^ 240 : Nat) : Int) + (-45874954427982463788972109342761662310639818315780953340275264368959775 : Int) * 5) * (((385 * 2 ^ 240 : Nat) : Int) : Int) = (135817849215795681058969047010490917407163060967843755008662301177686923877 : Int) * 5 * ((77 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS003G033082E0AtanDown ^ 2)) * q11EdgeS003G033082E0AtanH3)) = N3.frac (135817849215795681058969047010490917407163060967843755008662301177686923877) (((385 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (135817849215795681058969047010490917407163060967843755008662301177686923877 : Int) * ((385 * 2 ^ 240 : Nat) : Int) = (135817849215795681058969047010490917407163060967843755008662301177686923877 : Int) * ((385 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS003G033082E0AtanDown ^ 2)) * q11EdgeS003G033082E0AtanH3)) = q11EdgeS003G033082E0AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G033082E0AtanDown ^ 2) 2 3 q11EdgeS003G033082E0AtanH3 q11EdgeS003G033082E0AtanH2 q11EdgeS003G033082E0AtanH3_exact hBridge33
private theorem root158SharedFracBridge_d62036e407f1e879 : q11EdgeS003G033082E0AtanH1 = N3.frac (821190186425489264317292216869598437347158848501893381251876858971053802060682216046471614532295369) (((1155 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS003G033082E0AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G033082E0AtanH1_exact : hsum (-q11EdgeS003G033082E0AtanDown ^ 2) 1 5 = q11EdgeS003G033082E0AtanH1 := by
  have hBridge1 : q11EdgeS003G033082E0AtanDown = N3.frac (-53467614219) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-53467614219 : Int) * (-53467614219 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2858785770271810979961 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G033082E0AtanDown * q11EdgeS003G033082E0AtanDown) = N3.frac (2858785770271810979961) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G033082E0AtanDown ^ 2) = (q11EdgeS003G033082E0AtanDown * q11EdgeS003G033082E0AtanDown) := pow_two q11EdgeS003G033082E0AtanDown
  have hBridge8 : (q11EdgeS003G033082E0AtanDown ^ 2) = N3.frac (2858785770271810979961) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G033082E0AtanDown ^ 2)) = N3.frac (-2858785770271810979961) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2858785770271810979961) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G033082E0AtanH1 = N3.frac (821190186425489264317292216869598437347158848501893381251876858971053802060682216046471614532295369) (((1155 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_d62036e407f1e879
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G033082E0AtanH2 = N3.frac (135817849215795681058969047010490917407163060967843755008662301177686923877) (((385 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_310b00c48f9e1560
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt22 : (((385 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt23 : (-2858785770271810979961 : Int) * (135817849215795681058969047010490917407163060967843755008662301177686923877 : Int) * (((385 * 2 ^ 320 : Nat) : Int) : Int) = (-388274134687039134930380001893042258294130868472645059244720013500264121621465237456262979428797 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((385 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G033082E0AtanDown ^ 2)) * q11EdgeS003G033082E0AtanH2) = N3.frac (-388274134687039134930380001893042258294130868472645059244720013500264121621465237456262979428797) (((385 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((385 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt27 : (((1155 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt28 : ((1 : Int) * ((385 * 2 ^ 320 : Nat) : Int) + (-388274134687039134930380001893042258294130868472645059244720013500264121621465237456262979428797 : Int) * 3) * (((1155 * 2 ^ 320 : Nat) : Int) : Int) = (821190186425489264317292216869598437347158848501893381251876858971053802060682216046471614532295369 : Int) * 3 * ((385 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS003G033082E0AtanDown ^ 2)) * q11EdgeS003G033082E0AtanH2)) = N3.frac (821190186425489264317292216869598437347158848501893381251876858971053802060682216046471614532295369) (((1155 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((1155 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt31 : (((1155 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt32 : (821190186425489264317292216869598437347158848501893381251876858971053802060682216046471614532295369 : Int) * ((1155 * 2 ^ 320 : Nat) : Int) = (821190186425489264317292216869598437347158848501893381251876858971053802060682216046471614532295369 : Int) * ((1155 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS003G033082E0AtanDown ^ 2)) * q11EdgeS003G033082E0AtanH2)) = q11EdgeS003G033082E0AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G033082E0AtanDown ^ 2) 1 4 q11EdgeS003G033082E0AtanH2 q11EdgeS003G033082E0AtanH1 q11EdgeS003G033082E0AtanH2_exact hBridge33
private theorem root158SharedFracBridge_89d5f03635d6f6d0 : q11EdgeS003G033082E0AtanH0 = N3.frac (993383667456913125556387310464105728248467524254907491065087024825835748514736228024481231791297849177823890481864254249557) (((385 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS003G033082E0AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G033082E0AtanH0_exact : hsum (-q11EdgeS003G033082E0AtanDown ^ 2) 0 6 = q11EdgeS003G033082E0AtanH0 := by
  have hBridge1 : q11EdgeS003G033082E0AtanDown = N3.frac (-53467614219) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-53467614219 : Int) * (-53467614219 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2858785770271810979961 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G033082E0AtanDown * q11EdgeS003G033082E0AtanDown) = N3.frac (2858785770271810979961) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G033082E0AtanDown ^ 2) = (q11EdgeS003G033082E0AtanDown * q11EdgeS003G033082E0AtanDown) := pow_two q11EdgeS003G033082E0AtanDown
  have hBridge8 : (q11EdgeS003G033082E0AtanDown ^ 2) = N3.frac (2858785770271810979961) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G033082E0AtanDown ^ 2)) = N3.frac (-2858785770271810979961) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2858785770271810979961) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G033082E0AtanH0 = N3.frac (993383667456913125556387310464105728248467524254907491065087024825835748514736228024481231791297849177823890481864254249557) (((385 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_89d5f03635d6f6d0
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G033082E0AtanH1 = N3.frac (821190186425489264317292216869598437347158848501893381251876858971053802060682216046471614532295369) (((1155 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_d62036e407f1e879
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((1155 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt22 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt23 : (-2858785770271810979961 : Int) * (821190186425489264317292216869598437347158848501893381251876858971053802060682216046471614532295369 : Int) * (((385 * 2 ^ 400 : Nat) : Int) : Int) = (-782535606546681461141570757053843368469205984343561374716827442313585961747631907932229221555215924998830727643530700203 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1155 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G033082E0AtanDown ^ 2)) * q11EdgeS003G033082E0AtanH1) = N3.frac (-782535606546681461141570757053843368469205984343561374716827442313585961747631907932229221555215924998830727643530700203) (((385 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt27 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((385 * 2 ^ 400 : Nat) : Int) + (-782535606546681461141570757053843368469205984343561374716827442313585961747631907932229221555215924998830727643530700203 : Int) * 1) * (((385 * 2 ^ 400 : Nat) : Int) : Int) = (993383667456913125556387310464105728248467524254907491065087024825835748514736228024481231791297849177823890481864254249557 : Int) * 1 * ((385 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS003G033082E0AtanDown ^ 2)) * q11EdgeS003G033082E0AtanH1)) = N3.frac (993383667456913125556387310464105728248467524254907491065087024825835748514736228024481231791297849177823890481864254249557) (((385 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (993383667456913125556387310464105728248467524254907491065087024825835748514736228024481231791297849177823890481864254249557 : Int) * ((385 * 2 ^ 400 : Nat) : Int) = (993383667456913125556387310464105728248467524254907491065087024825835748514736228024481231791297849177823890481864254249557 : Int) * ((385 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS003G033082E0AtanDown ^ 2)) * q11EdgeS003G033082E0AtanH1)) = q11EdgeS003G033082E0AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G033082E0AtanDown ^ 2) 0 5 q11EdgeS003G033082E0AtanH1 q11EdgeS003G033082E0AtanH0 q11EdgeS003G033082E0AtanH1_exact hBridge33
theorem q11EdgeS003G033082E0AtanP0_exact : (q11EdgeS003G033082E0AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS003G033082E0AtanP0 := by
  have hBridge1 : q11EdgeS003G033082E0AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS003G033082E0AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_cab6089aecd05d2a : q11EdgeS003G033082E0AtanP1 = N3.frac (2858785770271810979961) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS003G033082E0AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G033082E0AtanP1_exact : (q11EdgeS003G033082E0AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS003G033082E0AtanP1 := by
  have hBridge1 : q11EdgeS003G033082E0AtanP1 = N3.frac (2858785770271810979961) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_cab6089aecd05d2a
  have hBridge2 : q11EdgeS003G033082E0AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS003G033082E0AtanDown = N3.frac (-53467614219) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-53467614219 : Int) * (-53467614219 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2858785770271810979961 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G033082E0AtanDown * q11EdgeS003G033082E0AtanDown) = N3.frac (2858785770271810979961) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G033082E0AtanDown ^ 2) = (q11EdgeS003G033082E0AtanDown * q11EdgeS003G033082E0AtanDown) := pow_two q11EdgeS003G033082E0AtanDown
  have hBridge10 : (q11EdgeS003G033082E0AtanDown ^ 2) = N3.frac (2858785770271810979961) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (2858785770271810979961 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2858785770271810979961 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G033082E0AtanP0 * (q11EdgeS003G033082E0AtanDown ^ 2)) = N3.frac (2858785770271810979961) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (2858785770271810979961 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (2858785770271810979961 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G033082E0AtanP0 * (q11EdgeS003G033082E0AtanDown ^ 2)) = q11EdgeS003G033082E0AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G033082E0AtanDown ^ 2) 0 q11EdgeS003G033082E0AtanP0 q11EdgeS003G033082E0AtanP1 q11EdgeS003G033082E0AtanP0_exact hBridge19
private theorem root158SharedFracBridge_278e51c1a760716c : q11EdgeS003G033082E0AtanP2 = N3.frac (8172656080308591623358405118767359143561521) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS003G033082E0AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G033082E0AtanP2_exact : (q11EdgeS003G033082E0AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS003G033082E0AtanP2 := by
  have hBridge1 : q11EdgeS003G033082E0AtanP2 = N3.frac (8172656080308591623358405118767359143561521) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_278e51c1a760716c
  have hBridge2 : q11EdgeS003G033082E0AtanP1 = N3.frac (2858785770271810979961) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_cab6089aecd05d2a
  have hBridge3 : q11EdgeS003G033082E0AtanDown = N3.frac (-53467614219) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-53467614219 : Int) * (-53467614219 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2858785770271810979961 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G033082E0AtanDown * q11EdgeS003G033082E0AtanDown) = N3.frac (2858785770271810979961) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G033082E0AtanDown ^ 2) = (q11EdgeS003G033082E0AtanDown * q11EdgeS003G033082E0AtanDown) := pow_two q11EdgeS003G033082E0AtanDown
  have hBridge10 : (q11EdgeS003G033082E0AtanDown ^ 2) = N3.frac (2858785770271810979961) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (2858785770271810979961 : Int) * (2858785770271810979961 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (8172656080308591623358405118767359143561521 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G033082E0AtanP1 * (q11EdgeS003G033082E0AtanDown ^ 2)) = N3.frac (8172656080308591623358405118767359143561521) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (8172656080308591623358405118767359143561521 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (8172656080308591623358405118767359143561521 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G033082E0AtanP1 * (q11EdgeS003G033082E0AtanDown ^ 2)) = q11EdgeS003G033082E0AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G033082E0AtanDown ^ 2) 1 q11EdgeS003G033082E0AtanP1 q11EdgeS003G033082E0AtanP2 q11EdgeS003G033082E0AtanP1_exact hBridge19
private theorem root158SharedFracBridge_e0072a6ca1402b4b : q11EdgeS003G033082E0AtanP3 = N3.frac (23363872907711596599671111567860090173351257835547660706701680681) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS003G033082E0AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G033082E0AtanP3_exact : (q11EdgeS003G033082E0AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS003G033082E0AtanP3 := by
  have hBridge1 : q11EdgeS003G033082E0AtanP3 = N3.frac (23363872907711596599671111567860090173351257835547660706701680681) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_e0072a6ca1402b4b
  have hBridge2 : q11EdgeS003G033082E0AtanP2 = N3.frac (8172656080308591623358405118767359143561521) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_278e51c1a760716c
  have hBridge3 : q11EdgeS003G033082E0AtanDown = N3.frac (-53467614219) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-53467614219 : Int) * (-53467614219 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2858785770271810979961 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G033082E0AtanDown * q11EdgeS003G033082E0AtanDown) = N3.frac (2858785770271810979961) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G033082E0AtanDown ^ 2) = (q11EdgeS003G033082E0AtanDown * q11EdgeS003G033082E0AtanDown) := pow_two q11EdgeS003G033082E0AtanDown
  have hBridge10 : (q11EdgeS003G033082E0AtanDown ^ 2) = N3.frac (2858785770271810979961) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (8172656080308591623358405118767359143561521 : Int) * (2858785770271810979961 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (23363872907711596599671111567860090173351257835547660706701680681 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G033082E0AtanP2 * (q11EdgeS003G033082E0AtanDown ^ 2)) = N3.frac (23363872907711596599671111567860090173351257835547660706701680681) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (23363872907711596599671111567860090173351257835547660706701680681 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (23363872907711596599671111567860090173351257835547660706701680681 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G033082E0AtanP2 * (q11EdgeS003G033082E0AtanDown ^ 2)) = q11EdgeS003G033082E0AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G033082E0AtanDown ^ 2) 2 q11EdgeS003G033082E0AtanP2 q11EdgeS003G033082E0AtanP3 q11EdgeS003G033082E0AtanP2_exact hBridge19
private theorem root158SharedFracBridge_30866ff8a1d6f320 : q11EdgeS003G033082E0AtanP4 = N3.frac (66792307407004992813849508016001335384055623373625084344859097803736426995988311833441) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS003G033082E0AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G033082E0AtanP4_exact : (q11EdgeS003G033082E0AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS003G033082E0AtanP4 := by
  have hBridge1 : q11EdgeS003G033082E0AtanP4 = N3.frac (66792307407004992813849508016001335384055623373625084344859097803736426995988311833441) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_30866ff8a1d6f320
  have hBridge2 : q11EdgeS003G033082E0AtanP3 = N3.frac (23363872907711596599671111567860090173351257835547660706701680681) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_e0072a6ca1402b4b
  have hBridge3 : q11EdgeS003G033082E0AtanDown = N3.frac (-53467614219) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-53467614219 : Int) * (-53467614219 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2858785770271810979961 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G033082E0AtanDown * q11EdgeS003G033082E0AtanDown) = N3.frac (2858785770271810979961) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G033082E0AtanDown ^ 2) = (q11EdgeS003G033082E0AtanDown * q11EdgeS003G033082E0AtanDown) := pow_two q11EdgeS003G033082E0AtanDown
  have hBridge10 : (q11EdgeS003G033082E0AtanDown ^ 2) = N3.frac (2858785770271810979961) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (23363872907711596599671111567860090173351257835547660706701680681 : Int) * (2858785770271810979961 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (66792307407004992813849508016001335384055623373625084344859097803736426995988311833441 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G033082E0AtanP3 * (q11EdgeS003G033082E0AtanDown ^ 2)) = N3.frac (66792307407004992813849508016001335384055623373625084344859097803736426995988311833441) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (66792307407004992813849508016001335384055623373625084344859097803736426995988311833441 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (66792307407004992813849508016001335384055623373625084344859097803736426995988311833441 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G033082E0AtanP3 * (q11EdgeS003G033082E0AtanDown ^ 2)) = q11EdgeS003G033082E0AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G033082E0AtanDown ^ 2) 3 q11EdgeS003G033082E0AtanP3 q11EdgeS003G033082E0AtanP4 q11EdgeS003G033082E0AtanP3_exact hBridge19
private theorem root158SharedFracBridge_3d4fa18690470cca : q11EdgeS003G033082E0AtanP5 = N3.frac (190944897978766354305339618410397747523542748828423567723850732473147381373275174024896059389719650820675801) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS003G033082E0AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G033082E0AtanP5_exact : (q11EdgeS003G033082E0AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS003G033082E0AtanP5 := by
  have hBridge1 : q11EdgeS003G033082E0AtanP5 = N3.frac (190944897978766354305339618410397747523542748828423567723850732473147381373275174024896059389719650820675801) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_3d4fa18690470cca
  have hBridge2 : q11EdgeS003G033082E0AtanP4 = N3.frac (66792307407004992813849508016001335384055623373625084344859097803736426995988311833441) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_30866ff8a1d6f320
  have hBridge3 : q11EdgeS003G033082E0AtanDown = N3.frac (-53467614219) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-53467614219 : Int) * (-53467614219 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2858785770271810979961 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G033082E0AtanDown * q11EdgeS003G033082E0AtanDown) = N3.frac (2858785770271810979961) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G033082E0AtanDown ^ 2) = (q11EdgeS003G033082E0AtanDown * q11EdgeS003G033082E0AtanDown) := pow_two q11EdgeS003G033082E0AtanDown
  have hBridge10 : (q11EdgeS003G033082E0AtanDown ^ 2) = N3.frac (2858785770271810979961) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (66792307407004992813849508016001335384055623373625084344859097803736426995988311833441 : Int) * (2858785770271810979961 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (190944897978766354305339618410397747523542748828423567723850732473147381373275174024896059389719650820675801 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G033082E0AtanP4 * (q11EdgeS003G033082E0AtanDown ^ 2)) = N3.frac (190944897978766354305339618410397747523542748828423567723850732473147381373275174024896059389719650820675801) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (190944897978766354305339618410397747523542748828423567723850732473147381373275174024896059389719650820675801 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (190944897978766354305339618410397747523542748828423567723850732473147381373275174024896059389719650820675801 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G033082E0AtanP4 * (q11EdgeS003G033082E0AtanDown ^ 2)) = q11EdgeS003G033082E0AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G033082E0AtanDown ^ 2) 4 q11EdgeS003G033082E0AtanP4 q11EdgeS003G033082E0AtanP5 q11EdgeS003G033082E0AtanP4_exact hBridge19
private theorem root158SharedFracBridge_49a95c57f4296f39 : q11EdgeS003G033082E0AtanP6 = N3.frac (545870557247699935681044787062464793755404759163542682419105258192118358808695960645697403300225232569403755580778397350088623761) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS003G033082E0AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G033082E0AtanP6_exact : (q11EdgeS003G033082E0AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS003G033082E0AtanP6 := by
  have hBridge1 : q11EdgeS003G033082E0AtanP6 = N3.frac (545870557247699935681044787062464793755404759163542682419105258192118358808695960645697403300225232569403755580778397350088623761) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_49a95c57f4296f39
  have hBridge2 : q11EdgeS003G033082E0AtanP5 = N3.frac (190944897978766354305339618410397747523542748828423567723850732473147381373275174024896059389719650820675801) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_3d4fa18690470cca
  have hBridge3 : q11EdgeS003G033082E0AtanDown = N3.frac (-53467614219) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-53467614219 : Int) * (-53467614219 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2858785770271810979961 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G033082E0AtanDown * q11EdgeS003G033082E0AtanDown) = N3.frac (2858785770271810979961) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G033082E0AtanDown ^ 2) = (q11EdgeS003G033082E0AtanDown * q11EdgeS003G033082E0AtanDown) := pow_two q11EdgeS003G033082E0AtanDown
  have hBridge10 : (q11EdgeS003G033082E0AtanDown ^ 2) = N3.frac (2858785770271810979961) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (190944897978766354305339618410397747523542748828423567723850732473147381373275174024896059389719650820675801 : Int) * (2858785770271810979961 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (545870557247699935681044787062464793755404759163542682419105258192118358808695960645697403300225232569403755580778397350088623761 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G033082E0AtanP5 * (q11EdgeS003G033082E0AtanDown ^ 2)) = N3.frac (545870557247699935681044787062464793755404759163542682419105258192118358808695960645697403300225232569403755580778397350088623761) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (545870557247699935681044787062464793755404759163542682419105258192118358808695960645697403300225232569403755580778397350088623761 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (545870557247699935681044787062464793755404759163542682419105258192118358808695960645697403300225232569403755580778397350088623761 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G033082E0AtanP5 * (q11EdgeS003G033082E0AtanDown ^ 2)) = q11EdgeS003G033082E0AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G033082E0AtanDown ^ 2) 5 q11EdgeS003G033082E0AtanP5 q11EdgeS003G033082E0AtanP6 q11EdgeS003G033082E0AtanP5_exact hBridge19
def q11EdgeS003G033082E0AtanSeries : QI := ⟨((-834739234286969865363784298177148030727373079904761346153996673291573471863648906009479062595564322035190201374350020987739235399113925859398176005325703621819 : Rat) / (5005 * 2 ^ 520)), ((-834739234271345491395927553367540705322042189296499829656754422633786331128355632925344313385364634363186149621489955658042302644544924983527914187753380893509 : Rat) / (5005 * 2 ^ 520))⟩
def q11EdgeS003G033082E0AtanShifted : QI := ⟨((321749446071111964664941646547329994105569269742993640259184575642844574196063053919823222858850962314192627340943321949106961475907523045068822532733987753797199903108177461 : Rat) / (477313995361328125 * 2 ^ 520)), ((321749446072602021084525449447507094003794606209560097010977080366870718634741086098450083748581888466696352655500458997576342883939307347813311951480068584427686678658736587 : Rat) / (477313995361328125 * 2 ^ 520))⟩
def q11EdgeS003G033082E0AtanPositive : QI := ⟨((2251736440423008748912471064759759401210586817560653964976554289263420076274670208635839465995850039476267739122038773714671347722697592141864884935032702987070637736024153653 : Rat) / (477313995361328125 * 2 ^ 520)), ((2251736440424498805340246527656196596138520161243531488606768940707668990349030177463126901711083663702366847842641485916410823057758595522309940538284862013817079151867126219 : Rat) / (477313995361328125 * 2 ^ 520))⟩
def q11EdgeS003G033082E0AtanValue : QI := ⟨((1511177465899 : Rat) / 1099511627776), ((1511177465901 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_5903c1c2cd5f2803 : q11EdgeS003G033082E0AtanSeries.lo = N3.frac (-834739234286969865363784298177148030727373079904761346153996673291573471863648906009479062595564322035190201374350020987739235399113925859398176005325703621819) (((5005 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G033082E0AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_853b864e8e470973 : q11EdgeS003G033082E0AtanSeries.hi = N3.frac (-834739234271345491395927553367540705322042189296499829656754422633786331128355632925344313385364634363186149621489955658042302644544924983527914187753380893509) (((5005 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G033082E0AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G033082E0AtanSeries_exact : atser q11EdgeS003G033082E0AtanRatio = q11EdgeS003G033082E0AtanSeries := by
  refine q11Atser082_exact q11EdgeS003G033082E0AtanRatio q11EdgeS003G033082E0AtanDown q11EdgeS003G033082E0AtanUp q11EdgeS003G033082E0AtanH0 q11EdgeS003G033082E0AtanP6 q11EdgeS003G033082E0AtanSeries
    q11EdgeS003G033082E0AtanDown_exact q11EdgeS003G033082E0AtanUp_exact q11EdgeS003G033082E0AtanH0_exact q11EdgeS003G033082E0AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G033082E0AtanDown = N3.frac (-53467614219) (1099511627776) := rfl
  have hBridge5 : q11EdgeS003G033082E0AtanUp = N3.frac (-26733807109) (549755813888) := rfl
  have hBridge6 : q11EdgeS003G033082E0AtanH0 = N3.frac (993383667456913125556387310464105728248467524254907491065087024825835748514736228024481231791297849177823890481864254249557) (((385 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_89d5f03635d6f6d0
  have hBridge7 : q11EdgeS003G033082E0AtanP6 = N3.frac (545870557247699935681044787062464793755404759163542682419105258192118358808695960645697403300225232569403755580778397350088623761) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_49a95c57f4296f39
  have hInt8 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : (-53467614219 : Int) * 1 < (0 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 53467614218 rfl
  have hBridge11 : q11EdgeS003G033082E0AtanDown < (0 : Rat) := by simpa only [hBridge4, hBridge1] using N3.lt hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt14 : (((385 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt15 : (-53467614219 : Int) * (993383667456913125556387310464105728248467524254907491065087024825835748514736228024481231791297849177823890481864254249557 : Int) * (((385 * 2 ^ 440 : Nat) : Int) : Int) = (-53113854703041615801846426447241786924817112164811419149801262463050261465845018876556178989023031721164334106206023962141445027650983 : Int) * 1099511627776 * ((385 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS003G033082E0AtanDown * q11EdgeS003G033082E0AtanH0) = N3.frac (-53113854703041615801846426447241786924817112164811419149801262463050261465845018876556178989023031721164334106206023962141445027650983) (((385 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (-q11EdgeS003G033082E0AtanDown) = N3.frac (53467614219) (1099511627776) := (congrArg (fun a : Rat => -a) hBridge4).trans (N3.neg (-53467614219) (1099511627776))
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (53467614219 : Int) * (545870557247699935681044787062464793755404759163542682419105258192118358808695960645697403300225232569403755580778397350088623761 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (29186396368430574586065215705516869847783381909152905272925153620170573795170776046267754901866500170830434146242827641243630420713784857659 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge22 : ((-q11EdgeS003G033082E0AtanDown) * q11EdgeS003G033082E0AtanP6) = N3.frac (29186396368430574586065215705516869847783381909152905272925153620170573795170776046267754901866500170830434146242827641243630420713784857659) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hBridge23 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt24 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt27 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (29186396368430574586065215705516869847783381909152905272925153620170573795170776046267754901866500170830434146242827641243630420713784857659 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (29186396368430574586065215705516869847783381909152905272925153620170573795170776046267754901866500170830434146242827641243630420713784857659 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge29 : (((-q11EdgeS003G033082E0AtanDown) * q11EdgeS003G033082E0AtanP6) / (13 : Rat)) = N3.frac (29186396368430574586065215705516869847783381909152905272925153620170573795170776046267754901866500170830434146242827641243630420713784857659) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge22 hBridge23).trans (N3.div hInt24 hInt27 hInt25 hInt26 hInt28)
  have hInt30 : (((385 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt32 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt33 : ((-53113854703041615801846426447241786924817112164811419149801262463050261465845018876556178989023031721164334106206023962141445027650983 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (29186396368430574586065215705516869847783381909152905272925153620170573795170776046267754901866500170830434146242827641243630420713784857659 : Int) * ((385 * 2 ^ 440 : Nat) : Int)) * (((5005 * 2 ^ 520 : Nat) : Int) : Int) = (-834739234286969865363784298177148030727373079904761346153996673291573471863648906009479062595564322035190201374350020987739235399113925859398176005325703621819 : Int) * ((385 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((q11EdgeS003G033082E0AtanDown * q11EdgeS003G033082E0AtanH0) - (((-q11EdgeS003G033082E0AtanDown) * q11EdgeS003G033082E0AtanP6) / (13 : Rat))) = N3.frac (-834739234286969865363784298177148030727373079904761346153996673291573471863648906009479062595564322035190201374350020987739235399113925859398176005325703621819) (((5005 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge29).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (((385 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt36 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt37 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt38 : ((-53113854703041615801846426447241786924817112164811419149801262463050261465845018876556178989023031721164334106206023962141445027650983 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (29186396368430574586065215705516869847783381909152905272925153620170573795170776046267754901866500170830434146242827641243630420713784857659 : Int) * ((385 * 2 ^ 440 : Nat) : Int)) * (((5005 * 2 ^ 520 : Nat) : Int) : Int) = (-834739234286969842890259094485605599457156986656771563360792603243836411711280618478137240314066766409018926937144889448304942792136642101802752055711363224389 : Int) * ((385 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge39 : ((q11EdgeS003G033082E0AtanDown * q11EdgeS003G033082E0AtanH0) + (((-q11EdgeS003G033082E0AtanDown) * q11EdgeS003G033082E0AtanP6) / (13 : Rat))) = N3.frac (-834739234286969842890259094485605599457156986656771563360792603243836411711280618478137240314066766409018926937144889448304942792136642101802752055711363224389) (((5005 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge29).trans (N3.add hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((-26733807109 : Int) * 1099511627776 - (-53467614219 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := rfl
  have hBridge44 : (q11EdgeS003G033082E0AtanUp - q11EdgeS003G033082E0AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt46 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt48 : ((-834739234286969842890259094485605599457156986656771563360792603243836411711280618478137240314066766409018926937144889448304942792136642101802752055711363224389 : Int) * 1099511627776 + (1 : Int) * ((5005 * 2 ^ 520 : Nat) : Int)) * (((5005 * 2 ^ 520 : Nat) : Int) : Int) = (-834739234271345491395927553367540705322042189296499829656754422633786331128355632925344313385364634363186149621489955658042302644544924983527914187753380893509 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge49 : (((q11EdgeS003G033082E0AtanDown * q11EdgeS003G033082E0AtanH0) + (((-q11EdgeS003G033082E0AtanDown) * q11EdgeS003G033082E0AtanP6) / (13 : Rat))) + (q11EdgeS003G033082E0AtanUp - q11EdgeS003G033082E0AtanDown)) = N3.frac (-834739234271345491395927553367540705322042189296499829656754422633786331128355632925344313385364634363186149621489955658042302644544924983527914187753380893509) (((5005 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge39 hBridge44).trans (N3.add hInt45 hInt46 hInt47 hInt48)
  have hInt50 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge51 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt50
  have hBridge52 : q11EdgeS003G033082E0AtanSeries.lo = N3.frac (-834739234286969865363784298177148030727373079904761346153996673291573471863648906009479062595564322035190201374350020987739235399113925859398176005325703621819) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_5903c1c2cd5f2803
  have hBridge53 : q11EdgeS003G033082E0AtanSeries.hi = N3.frac (-834739234271345491395927553367540705322042189296499829656754422633786331128355632925344313385364634363186149621489955658042302644544924983527914187753380893509) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_853b864e8e470973
  have hInt54 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt55 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt56 : (-834739234286969865363784298177148030727373079904761346153996673291573471863648906009479062595564322035190201374350020987739235399113925859398176005325703621819 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) = (-834739234286969865363784298177148030727373079904761346153996673291573471863648906009479062595564322035190201374350020987739235399113925859398176005325703621819 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge57 : ((q11EdgeS003G033082E0AtanDown * q11EdgeS003G033082E0AtanH0) - (((-q11EdgeS003G033082E0AtanDown) * q11EdgeS003G033082E0AtanP6) / (13 : Rat))) = q11EdgeS003G033082E0AtanSeries.lo := by simpa only [hBridge34, hBridge52] using N3.eq hInt54 hInt55 hInt56
  have hInt58 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt59 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt60 : (-834739234271345491395927553367540705322042189296499829656754422633786331128355632925344313385364634363186149621489955658042302644544924983527914187753380893509 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) = (-834739234271345491395927553367540705322042189296499829656754422633786331128355632925344313385364634363186149621489955658042302644544924983527914187753380893509 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge61 : (((q11EdgeS003G033082E0AtanDown * q11EdgeS003G033082E0AtanH0) + (((-q11EdgeS003G033082E0AtanDown) * q11EdgeS003G033082E0AtanP6) / (13 : Rat))) + (q11EdgeS003G033082E0AtanUp - q11EdgeS003G033082E0AtanDown)) = q11EdgeS003G033082E0AtanSeries.hi := by simpa only [hBridge49, hBridge53] using N3.eq hInt58 hInt59 hInt60
  simp only [q11QIFields082, q11AtserFinish082, abs_of_neg hBridge11, nAtan, hBridge51]
  exact ⟨hBridge57, hBridge61⟩
private theorem root158SharedFracBridge_e023e41aeed2f995 : q11EdgeS003G033082E0AtanShifted.lo = N3.frac (321749446071111964664941646547329994105569269742993640259184575642844574196063053919823222858850962314192627340943321949106961475907523045068822532733987753797199903108177461) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G033082E0AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_fcb50ca11ef17f6a : q11EdgeS003G033082E0AtanShifted.hi = N3.frac (321749446072602021084525449447507094003794606209560097010977080366870718634741086098450083748581888466696352655500458997576342883939307347813311951480068584427686678658736587) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G033082E0AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G033082E0AtanShifted_exact : atanS q11EdgeS003G033082E0AtanReduced = q11EdgeS003G033082E0AtanShifted := by
  refine q11AtanS082_exact q11EdgeS003G033082E0AtanReduced q11EdgeS003G033082E0AtanRatio q11EdgeS003G033082E0AtanIndex q11EdgeS003G033082E0AtanSeries q11EdgeS003G033082E0AtanShifted
    q11EdgeS003G033082E0AtanIndex_exact q11EdgeS003G033082E0AtanRatio_exact q11EdgeS003G033082E0AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt4 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge5 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt4
  have hBridge6 : (atTab 1).lo = N3.frac (244978663126864154172) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : (atTab 1).hi = N3.frac (244978663126864154174) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS003G033082E0AtanSeries.lo = N3.frac (-834739234286969865363784298177148030727373079904761346153996673291573471863648906009479062595564322035190201374350020987739235399113925859398176005325703621819) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_5903c1c2cd5f2803
  have hBridge9 : q11EdgeS003G033082E0AtanSeries.hi = N3.frac (-834739234271345491395927553367540705322042189296499829656754422633786331128355632925344313385364634363186149621489955658042302644544924983527914187753380893509) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_853b864e8e470973
  have hInt10 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt12 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt13 : ((244978663126864154172 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) + (-834739234286969865363784298177148030727373079904761346153996673291573471863648906009479062595564322035190201374350020987739235399113925859398176005325703621819 : Int) * 1000000000000000000000) * (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) = (321749446071111964664941646547329994105569269742993640259184575642844574196063053919823222858850962314192627340943321949106961475907523045068822532733987753797199903108177461 : Int) * 1000000000000000000000 * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge14 : ((atTab 1).lo + q11EdgeS003G033082E0AtanSeries.lo) = N3.frac (321749446071111964664941646547329994105569269742993640259184575642844574196063053919823222858850962314192627340943321949106961475907523045068822532733987753797199903108177461) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge6 hBridge8).trans (N3.add hInt10 hInt11 hInt12 hInt13)
  have hInt15 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt17 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt18 : ((244978663126864154174 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) + (-834739234271345491395927553367540705322042189296499829656754422633786331128355632925344313385364634363186149621489955658042302644544924983527914187753380893509 : Int) * 1000000000000000000000) * (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) = (321749446072602021084525449447507094003794606209560097010977080366870718634741086098450083748581888466696352655500458997576342883939307347813311951480068584427686678658736587 : Int) * 1000000000000000000000 * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge19 : ((atTab 1).hi + q11EdgeS003G033082E0AtanSeries.hi) = N3.frac (321749446072602021084525449447507094003794606209560097010977080366870718634741086098450083748581888466696352655500458997576342883939307347813311951480068584427686678658736587) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge7 hBridge9).trans (N3.add hInt15 hInt16 hInt17 hInt18)
  have hBridge20 : q11EdgeS003G033082E0AtanShifted.lo = N3.frac (321749446071111964664941646547329994105569269742993640259184575642844574196063053919823222858850962314192627340943321949106961475907523045068822532733987753797199903108177461) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_e023e41aeed2f995
  have hBridge21 : q11EdgeS003G033082E0AtanShifted.hi = N3.frac (321749446072602021084525449447507094003794606209560097010977080366870718634741086098450083748581888466696352655500458997576342883939307347813311951480068584427686678658736587) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_fcb50ca11ef17f6a
  have hInt22 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt23 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt24 : (321749446071111964664941646547329994105569269742993640259184575642844574196063053919823222858850962314192627340943321949106961475907523045068822532733987753797199903108177461 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) = (321749446071111964664941646547329994105569269742993640259184575642844574196063053919823222858850962314192627340943321949106961475907523045068822532733987753797199903108177461 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((atTab 1).lo + q11EdgeS003G033082E0AtanSeries.lo) = q11EdgeS003G033082E0AtanShifted.lo := by simpa only [hBridge14, hBridge20] using N3.eq hInt22 hInt23 hInt24
  have hInt26 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt27 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt28 : (321749446072602021084525449447507094003794606209560097010977080366870718634741086098450083748581888466696352655500458997576342883939307347813311951480068584427686678658736587 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) = (321749446072602021084525449447507094003794606209560097010977080366870718634741086098450083748581888466696352655500458997576342883939307347813311951480068584427686678658736587 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge29 : ((atTab 1).hi + q11EdgeS003G033082E0AtanSeries.hi) = q11EdgeS003G033082E0AtanShifted.hi := by simpa only [hBridge19, hBridge21] using N3.eq hInt26 hInt27 hInt28
  simp only [q11QIFields082, q11EdgeS003G033082E0AtanIndex, add]
  exact ⟨hBridge25, hBridge29⟩
private theorem root158SharedFracBridge_2bb5cd3ce092a4be : q11EdgeS003G033082E0AtanPositive.lo = N3.frac (2251736440423008748912471064759759401210586817560653964976554289263420076274670208635839465995850039476267739122038773714671347722697592141864884935032702987070637736024153653) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G033082E0AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_069be6d9b75c62a1 : q11EdgeS003G033082E0AtanPositive.hi = N3.frac (2251736440424498805340246527656196596138520161243531488606768940707668990349030177463126901711083663702366847842641485916410823057758595522309940538284862013817079151867126219) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G033082E0AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G033082E0AtanPositive_exact : atanP q11EdgeS003G033082E0AtanMagnitude = q11EdgeS003G033082E0AtanPositive := by
  refine q11AtanP082_exact q11EdgeS003G033082E0AtanMagnitude q11EdgeS003G033082E0AtanReduced q11EdgeS003G033082E0AtanShifted q11EdgeS003G033082E0AtanPositive
    q11EdgeS003G033082E0AtanReduced_exact q11EdgeS003G033082E0AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G033082E0AtanMagnitude = N3.frac (2999838223325144953561) (596826194825000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (596826194825000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 596826194824999999999 rfl
  have hInt7 : (1 : Int) * 596826194825000000000 < (2999838223325144953561 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2403012028500144953560 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS003G033082E0AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS003G033082E0AtanShifted.lo = N3.frac (321749446071111964664941646547329994105569269742993640259184575642844574196063053919823222858850962314192627340943321949106961475907523045068822532733987753797199903108177461) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_e023e41aeed2f995
  have hBridge24 : q11EdgeS003G033082E0AtanShifted.hi = N3.frac (321749446072602021084525449447507094003794606209560097010977080366870718634741086098450083748581888466696352655500458997576342883939307347813311951480068584427686678658736587) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_fcb50ca11ef17f6a
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt32 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt33 : ((157079632679489661923 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) - (321749446072602021084525449447507094003794606209560097010977080366870718634741086098450083748581888466696352655500458997576342883939307347813311951480068584427686678658736587 : Int) * 100000000000000000000) * (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) = (2251736440423008748912471064759759401210586817560653964976554289263420076274670208635839465995850039476267739122038773714671347722697592141864884935032702987070637736024153653 : Int) * 100000000000000000000 * ((477313995361328125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS003G033082E0AtanShifted.hi) = N3.frac (2251736440423008748912471064759759401210586817560653964976554289263420076274670208635839465995850039476267739122038773714671347722697592141864884935032702987070637736024153653) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt42 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt43 : ((314159265358979323847 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) - (321749446071111964664941646547329994105569269742993640259184575642844574196063053919823222858850962314192627340943321949106961475907523045068822532733987753797199903108177461 : Int) * 200000000000000000000) * (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) = (2251736440424498805340246527656196596138520161243531488606768940707668990349030177463126901711083663702366847842641485916410823057758595522309940538284862013817079151867126219 : Int) * 200000000000000000000 * ((477313995361328125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS003G033082E0AtanShifted.lo) = N3.frac (2251736440424498805340246527656196596138520161243531488606768940707668990349030177463126901711083663702366847842641485916410823057758595522309940538284862013817079151867126219) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS003G033082E0AtanPositive.lo = N3.frac (2251736440423008748912471064759759401210586817560653964976554289263420076274670208635839465995850039476267739122038773714671347722697592141864884935032702987070637736024153653) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_2bb5cd3ce092a4be
  have hBridge46 : q11EdgeS003G033082E0AtanPositive.hi = N3.frac (2251736440424498805340246527656196596138520161243531488606768940707668990349030177463126901711083663702366847842641485916410823057758595522309940538284862013817079151867126219) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_069be6d9b75c62a1
  have hInt47 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt48 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt49 : (2251736440423008748912471064759759401210586817560653964976554289263420076274670208635839465995850039476267739122038773714671347722697592141864884935032702987070637736024153653 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) = (2251736440423008748912471064759759401210586817560653964976554289263420076274670208635839465995850039476267739122038773714671347722697592141864884935032702987070637736024153653 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS003G033082E0AtanShifted.hi) = q11EdgeS003G033082E0AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt52 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt53 : (2251736440424498805340246527656196596138520161243531488606768940707668990349030177463126901711083663702366847842641485916410823057758595522309940538284862013817079151867126219 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) = (2251736440424498805340246527656196596138520161243531488606768940707668990349030177463126901711083663702366847842641485916410823057758595522309940538284862013817079151867126219 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS003G033082E0AtanShifted.lo) = q11EdgeS003G033082E0AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS003G033082E0AtanValue_exact : atanI q11EdgeS003G033082E0AtanArgument = q11EdgeS003G033082E0AtanValue := by
  refine q11AtanI082_exact q11EdgeS003G033082E0AtanArgument q11EdgeS003G033082E0AtanMagnitude q11EdgeS003G033082E0AtanPositive q11EdgeS003G033082E0AtanValue
    q11EdgeS003G033082E0AtanMagnitude_exact q11EdgeS003G033082E0AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G033082E0AtanArgument = N3.frac (2999838223325144953561) (596826194825000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (596826194825000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 596826194824999999999 rfl
  have hInt7 : (0 : Int) * 596826194825000000000 ≤ (2999838223325144953561 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2999838223325144953561 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS003G033082E0AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS003G033082E0AtanPositive.lo = N3.frac (2251736440423008748912471064759759401210586817560653964976554289263420076274670208635839465995850039476267739122038773714671347722697592141864884935032702987070637736024153653) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_2bb5cd3ce092a4be
  have hBridge10 : q11EdgeS003G033082E0AtanPositive.hi = N3.frac (2251736440424498805340246527656196596138520161243531488606768940707668990349030177463126901711083663702366847842641485916410823057758595522309940538284862013817079151867126219) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_069be6d9b75c62a1
  have hInt11 : 0 < ((477313995361328125 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt12 : (1511177465899 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) ≤ (2251736440423008748912471064759759401210586817560653964976554289263420076274670208635839465995850039476267739122038773714671347722697592141864884935032702987070637736024153653 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 1129950662026036749670332758552975895118351680625205565348936639272440446129283786666154441213187613323227769115698383565635123848510415108862746305317867030328577462766665728 rfl
  have hInt13 : (2251736440423008748912471064759759401210586817560653964976554289263420076274670208635839465995850039476267739122038773714671347722697592141864884935032702987070637736024153653 : Int) * 1099511627776 < ((1511177465899 : Int)+1) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 508381337225982256271268684709237480566077663419348361787450690459674518971255828052922239995927417330791016290145431974478113052705224114328181753164820969671422537233334271 rfl
  have hBridge14 : (rdn q11EdgeS003G033082E0AtanPositive.lo) = N3.frac (1511177465899) 1099511627776 := root129_rdn_cert (1511177465899 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((477313995361328125 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt16 : ((1511177465901 : Int)-1) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) < (2251736440424498805340246527656196596138520161243531488606768940707668990349030177463126901711083663702366847842641485916410823057758595522309940538284862013817079151867126219 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 1129953031155508731622283221454164243821035082881867743963142137160211111692170421836558732970211874761893864444881992354648718040276469548282829131226901379257458715938258943 rfl
  have hInt17 : (2251736440424498805340246527656196596138520161243531488606768940707668990349030177463126901711083663702366847842641485916410823057758595522309940538284862013817079151867126219 : Int) * 1099511627776 ≤ (1511177465901 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 508378968096510274319318221808049131863394261162686183173245192571903853408369192882517948238903155892124920960961823185464518860939169674908098927255786620742541284061741056 rfl
  have hBridge18 : (rup q11EdgeS003G033082E0AtanPositive.hi) = N3.frac (1511177465901) 1099511627776 := root129_rup_cert (1511177465901 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS003G033082E0AtanValue.lo = N3.frac (1511177465899) (1099511627776) := rfl
  have hBridge20 : q11EdgeS003G033082E0AtanValue.hi = N3.frac (1511177465901) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1511177465899 : Int) * 1099511627776 = (1511177465899 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS003G033082E0AtanPositive.lo) = q11EdgeS003G033082E0AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1511177465901 : Int) * 1099511627776 = (1511177465901 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS003G033082E0AtanPositive.hi) = q11EdgeS003G033082E0AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS003G033082E0 : EV := ⟨⟨((158949315893 : Rat) / 549755813888), ((79474658345 : Rat) / 274877906944)⟩, ⟨((937082005807 : Rat) / 1099511627776), ((937082006499 : Rat) / 1099511627776)⟩, ⟨((1511177465899 : Rat) / 1099511627776), ((1511177465901 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS003G033082E0AtU_exact : edge q11EdgeS003G033082E0U q11EdgeS003G033082Y = q11EdgeS003G033082E0 := by
  refine q11Edge082_exact q11EdgeS003G033082E0U q11EdgeS003G033082Y q11EdgeS003G033082E0LogArgument q11EdgeS003G033082E0AtanArgument q11EdgeS003G033082E0LogValue q11EdgeS003G033082E0AtanValue q11EdgeS003G033082E0
    q11EdgeS003G033082E0LogArgument_exact q11EdgeS003G033082E0AtanArgument_exact q11EdgeS003G033082E0LogValue_exact q11EdgeS003G033082E0AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G033082E0U = N3.frac (2999838223325144953561) (1304339391976398445000) := rfl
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
  have hInt17 : 0 < (1304339391976398445000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1304339391976398444999 rfl
  have hInt18 : (0 : Int) * 1304339391976398445000 ≤ (2999838223325144953561 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2999838223325144953561 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS003G033082E0U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (260867878395279689 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 260867878395279688 rfl
  have hInt22 : (0 : Int) * 260867878395279689 ≤ (119365238965000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 119365238965000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS003G033082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS003G033082E0LogValue.lo = N3.frac (937082005807) (549755813888) := rfl
  have hBridge25 : q11EdgeS003G033082E0LogValue.hi = N3.frac (937082006499) (549755813888) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (937082005807 : Int) * (1099511627776 : Int) = (937082005807 : Int) * 2 * 549755813888 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G033082E0LogValue.lo) = N3.frac (937082005807) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (937082006499 : Int) * (1099511627776 : Int) = (937082006499 : Int) * 2 * 549755813888 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G033082E0LogValue.hi) = N3.frac (937082006499) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS003G033082E0AtanValue.lo = N3.frac (1511177465899) (1099511627776) := rfl
  have hBridge37 : q11EdgeS003G033082E0AtanValue.hi = N3.frac (1511177465901) (1099511627776) := rfl
  have hInt38 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((937082005807 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-162429621969 : Int) * 1099511627776 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G033082E0LogValue.lo) - (1 : Rat)) = N3.frac (-162429621969) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (1304339391976398445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (1434136328044327968035905208320000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (2999838223325144953561 : Int) * (-162429621969 : Int) * (1434136328044327968035905208320000 : Int) = (-487262588582859892979041290381609 : Int) * 1304339391976398445000 * 1099511627776 := rfl
  have hBridge47 : (q11EdgeS003G033082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G033082E0LogValue.lo) - (1 : Rat))) = N3.frac (-487262588582859892979041290381609) (1434136328044327968035905208320000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (260867878395279689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (4481676025138524900112203776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (119365238965000000 : Int) * (1511177465899 : Int) * (4481676025138524900112203776 : Int) = (2818469677118082399289609375 : Int) * 260867878395279689 * 1099511627776 := rfl
  have hBridge52 : (q11EdgeS003G033082Y * q11EdgeS003G033082E0AtanValue.lo) = N3.frac (2818469677118082399289609375) (4481676025138524900112203776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (1434136328044327968035905208320000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (4481676025138524900112203776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (1434136328044327968035905208320000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-487262588582859892979041290381609 : Int) * 4481676025138524900112203776 + (2818469677118082399289609375 : Int) * 1434136328044327968035905208320000) * (1434136328044327968035905208320000 : Int) = (414647708094926474793633709618391 : Int) * 1434136328044327968035905208320000 * 4481676025138524900112203776 := rfl
  have hBridge57 : ((q11EdgeS003G033082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G033082E0LogValue.lo) - (1 : Rat))) + (q11EdgeS003G033082Y * q11EdgeS003G033082E0AtanValue.lo)) = N3.frac (414647708094926474793633709618391) (1434136328044327968035905208320000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((937082006499 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-162429621277 : Int) * 1099511627776 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G033082E0LogValue.hi) - (1 : Rat)) = N3.frac (-162429621277) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (1304339391976398445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (1434136328044327968035905208320000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (2999838223325144953561 : Int) * (-162429621277 : Int) * (1434136328044327968035905208320000 : Int) = (-487262586506971842438040982517397 : Int) * 1304339391976398445000 * 1099511627776 := rfl
  have hBridge67 : (q11EdgeS003G033082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G033082E0LogValue.hi) - (1 : Rat))) = N3.frac (-487262586506971842438040982517397) (1434136328044327968035905208320000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (260867878395279689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (4481676025138524900112203776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (119365238965000000 : Int) * (1511177465901 : Int) * (4481676025138524900112203776 : Int) = (2818469677121812563007265625 : Int) * 260867878395279689 * 1099511627776 := rfl
  have hBridge72 : (q11EdgeS003G033082Y * q11EdgeS003G033082E0AtanValue.hi) = N3.frac (2818469677121812563007265625) (4481676025138524900112203776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (1434136328044327968035905208320000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (4481676025138524900112203776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (1434136328044327968035905208320000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-487262586506971842438040982517397 : Int) * 4481676025138524900112203776 + (2818469677121812563007265625 : Int) * 1434136328044327968035905208320000) * (1434136328044327968035905208320000 : Int) = (414647710172008177724284017482603 : Int) * 1434136328044327968035905208320000 * 4481676025138524900112203776 := rfl
  have hBridge77 : ((q11EdgeS003G033082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G033082E0LogValue.hi) - (1 : Rat))) + (q11EdgeS003G033082Y * q11EdgeS003G033082E0AtanValue.hi)) = N3.frac (414647710172008177724284017482603) (1434136328044327968035905208320000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (1434136328044327968035905208320000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (317898631786 : Int) * 1434136328044327968035905208320000 ≤ (414647708094926474793633709618391 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1150378030917826297503092536508416 rfl
  have hInt80 : (414647708094926474793633709618391 : Int) * 1099511627776 < ((317898631786 : Int)+1) * 1434136328044327968035905208320000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 283758297126501670532812671811583 rfl
  have hBridge81 : (rdn ((q11EdgeS003G033082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G033082E0LogValue.lo) - (1 : Rat))) + (q11EdgeS003G033082Y * q11EdgeS003G033082E0AtanValue.lo))) = N3.frac (317898631786) 1099511627776 := root129_rdn_cert (317898631786 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (1434136328044327968035905208320000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((317898633380 : Int)-1) * 1434136328044327968035905208320000 < (414647710172008177724284017482603 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 346691669328762858321365778300927 rfl
  have hInt84 : (414647710172008177724284017482603 : Int) * 1099511627776 ≤ (317898633380 : Int) * 1434136328044327968035905208320000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1087444658715565109714539430019072 rfl
  have hBridge85 : (rup ((q11EdgeS003G033082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G033082E0LogValue.hi) - (1 : Rat))) + (q11EdgeS003G033082Y * q11EdgeS003G033082E0AtanValue.hi))) = N3.frac (317898633380) 1099511627776 := root129_rup_cert (317898633380 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS003G033082E0.g.lo = N3.frac (158949315893) (549755813888) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (317898631786 : Int) * 549755813888 = (158949315893 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS003G033082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G033082E0LogValue.lo) - (1 : Rat))) + (q11EdgeS003G033082Y * q11EdgeS003G033082E0AtanValue.lo))) = q11EdgeS003G033082E0.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS003G033082E0.g.hi = N3.frac (79474658345) (274877906944) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (317898633380 : Int) * 274877906944 = (79474658345 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS003G033082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G033082E0LogValue.hi) - (1 : Rat))) + (q11EdgeS003G033082Y * q11EdgeS003G033082E0AtanValue.hi))) = q11EdgeS003G033082E0.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS003G033082E0.l.lo = N3.frac (937082005807) (1099511627776) := rfl
  have hInt97 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (937082005807 : Int) * 1099511627776 = (937082005807 : Int) * 1099511627776 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G033082E0LogValue.lo) = q11EdgeS003G033082E0.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS003G033082E0.l.hi = N3.frac (937082006499) (1099511627776) := rfl
  have hInt102 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (937082006499 : Int) * 1099511627776 = (937082006499 : Int) * 1099511627776 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G033082E0LogValue.hi) = q11EdgeS003G033082E0.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS003G033082E0.a.lo = N3.frac (1511177465899) (1099511627776) := rfl
  have hInt107 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (1511177465899 : Int) * 1099511627776 = (1511177465899 : Int) * 1099511627776 := rfl
  have hBridge110 : q11EdgeS003G033082E0AtanValue.lo = q11EdgeS003G033082E0.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS003G033082E0.a.hi = N3.frac (1511177465901) (1099511627776) := rfl
  have hInt112 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (1511177465901 : Int) * 1099511627776 = (1511177465901 : Int) * 1099511627776 := rfl
  have hBridge115 : q11EdgeS003G033082E0AtanValue.hi = q11EdgeS003G033082E0.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS003G033082E0_exact : edge (q11EdgeS003G033082X) q11EdgeS003G033082Y = q11EdgeS003G033082E0 := by
  rw [q11EdgeS003G033082E0U_exact]
  exact q11EdgeS003G033082E0AtU_exact

end Li2Lean.P0.Q11Data
end
