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
def q11EdgeS003G033082P06U : Rat := ((1695498831348746508561 : Rat) / 1304339391976398445000)
def q11EdgeS003G033082P06LogArgument : Rat := ((3230917793934254013063263111615487646290721 : Rat) / 1701301249461360788202647913398418025000000)
def q11EdgeS003G033082P06AtanArgument : Rat := ((1695498831348746508561 : Rat) / 596826194825000000000)
theorem q11EdgeS003G033082P06U_exact : q11EdgeS003G033082X - pinnedEdge 6 = q11EdgeS003G033082P06U := by
  have hBridge1 : q11EdgeS003G033082X = N3.frac (2999838223325144953561) (1304339391976398445000) := rfl
  have hBridge2 : pinnedEdge 6 = N3.frac (32) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (1304339391976398445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1304339391976398445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((2999838223325144953561 : Int) * 32 - (32 : Int) * 1304339391976398445000) * (1304339391976398445000 : Int) = (1695498831348746508561 : Int) * 1304339391976398445000 * 32 := rfl
  have hBridge7 : (q11EdgeS003G033082X - pinnedEdge 6) = N3.frac (1695498831348746508561) (1304339391976398445000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS003G033082P06U = N3.frac (1695498831348746508561) (1304339391976398445000) := rfl
  have hInt9 : (1304339391976398445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1304339391976398445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1695498831348746508561 : Int) * 1304339391976398445000 = (1695498831348746508561 : Int) * 1304339391976398445000 := rfl
  have hBridge12 : (q11EdgeS003G033082X - pinnedEdge 6) = q11EdgeS003G033082P06U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS003G033082P06LogArgument_exact : q11EdgeS003G033082P06U ^ 2 + q11EdgeS003G033082Y ^ 2 = q11EdgeS003G033082P06LogArgument := by
  have hBridge1 : q11EdgeS003G033082P06U = N3.frac (1695498831348746508561) (1304339391976398445000) := rfl
  have hInt2 : (1304339391976398445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1304339391976398445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1701301249461360788202647913398418025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1695498831348746508561 : Int) * (1695498831348746508561 : Int) * (1701301249461360788202647913398418025000000 : Int) = (2874716287104965156282638111615487646290721 : Int) * 1304339391976398445000 * 1304339391976398445000 := rfl
  have hBridge6 : (q11EdgeS003G033082P06U * q11EdgeS003G033082P06U) = N3.frac (2874716287104965156282638111615487646290721) (1701301249461360788202647913398418025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G033082P06U ^ 2) = (q11EdgeS003G033082P06U * q11EdgeS003G033082P06U) := pow_two q11EdgeS003G033082P06U
  have hBridge8 : (q11EdgeS003G033082P06U ^ 2) = N3.frac (2874716287104965156282638111615487646290721) (1701301249461360788202647913398418025000000) := hBridge7.trans hBridge6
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
  have hInt20 : ((2874716287104965156282638111615487646290721 : Int) * 68052049978454431528105916535936721 + (14248060273171554271225000000000000 : Int) * 1701301249461360788202647913398418025000000) * (1701301249461360788202647913398418025000000 : Int) = (3230917793934254013063263111615487646290721 : Int) * 1701301249461360788202647913398418025000000 * 68052049978454431528105916535936721 := rfl
  have hBridge21 : ((q11EdgeS003G033082P06U ^ 2) + (q11EdgeS003G033082Y ^ 2)) = N3.frac (3230917793934254013063263111615487646290721) (1701301249461360788202647913398418025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS003G033082P06LogArgument = N3.frac (3230917793934254013063263111615487646290721) (1701301249461360788202647913398418025000000) := rfl
  have hInt23 : (1701301249461360788202647913398418025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1701301249461360788202647913398418025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (3230917793934254013063263111615487646290721 : Int) * 1701301249461360788202647913398418025000000 = (3230917793934254013063263111615487646290721 : Int) * 1701301249461360788202647913398418025000000 := rfl
  have hBridge26 : ((q11EdgeS003G033082P06U ^ 2) + (q11EdgeS003G033082Y ^ 2)) = q11EdgeS003G033082P06LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS003G033082P06AtanArgument_exact : q11EdgeS003G033082P06U / q11EdgeS003G033082Y = q11EdgeS003G033082P06AtanArgument := by
  have hBridge1 : q11EdgeS003G033082P06U = N3.frac (1695498831348746508561) (1304339391976398445000) := rfl
  have hBridge2 : q11EdgeS003G033082Y = N3.frac (119365238965000000) (260867878395279689) := rfl
  have hInt3 : (1304339391976398445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (260867878395279689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (596826194825000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (119365238965000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1695498831348746508561 : Int) * 260867878395279689 * (596826194825000000000 : Int) = (1695498831348746508561 : Int) * 1304339391976398445000 * (119365238965000000 : Int) := rfl
  have hBridge8 : (q11EdgeS003G033082P06U / q11EdgeS003G033082Y) = N3.frac (1695498831348746508561) (596826194825000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS003G033082P06AtanArgument = N3.frac (1695498831348746508561) (596826194825000000000) := rfl
  have hInt10 : (596826194825000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (596826194825000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1695498831348746508561 : Int) * 596826194825000000000 = (1695498831348746508561 : Int) * 596826194825000000000 := rfl
  have hBridge13 : (q11EdgeS003G033082P06U / q11EdgeS003G033082Y) = q11EdgeS003G033082P06AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS003G033082P06LogK : Int := 1
def q11EdgeS003G033082P06LogDown : Rat := ((1044033701833 : Rat) / 1099511627776)
def q11EdgeS003G033082P06LogUp : Rat := ((522016850917 : Rat) / 549755813888)
def q11EdgeS003G033082P06LogY : Rat := ((-55477925943 : Rat) / 2143545329609)
theorem q11EdgeS003G033082P06LogK_exact : logRed q11EdgeS003G033082P06LogArgument = q11EdgeS003G033082P06LogK := by
  have hBridge1 : q11EdgeS003G033082P06LogArgument = N3.frac (3230917793934254013063263111615487646290721) (1701301249461360788202647913398418025000000) := rfl
  have hInt2 : (1701301249461360788202647913398418025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (-450393255313130252731067503463394915060319 : Int) * 3230917793934254013063263111615487646290721 + (855335634015365202392307862485670708458653 : Int) * 1701301249461360788202647913398418025000000 = 1 := rfl
  have hBridge4 : q11EdgeS003G033082P06LogArgument.num = (3230917793934254013063263111615487646290721 : Int) ∧ q11EdgeS003G033082P06LogArgument.den = (1701301249461360788202647913398418025000000 : Nat) := N3.canonical hInt2 (-450393255313130252731067503463394915060319) (855335634015365202392307862485670708458653) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 141 ≤ 3230917793934254013063263111615487646290721 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (3230917793934254013063263111615487646290721 : Nat) < 2 ^ (141 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 3230917793934254013063263111615487646290721 = 141 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 140 ≤ 1701301249461360788202647913398418025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (1701301249461360788202647913398418025000000 : Nat) < 2 ^ (140 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 1701301249461360788202647913398418025000000 = 140 := N3.log2 hInt8 hInt9
  have hBridge11 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt12 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt13 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge14 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (1 : Int) = (2 : Rat) := hBridge14
  have hBridge16 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge15.trans hBridge11
  have hInt17 : (1701301249461360788202647913398418025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (3402602498922721576405295826796836050000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (3230917793934254013063263111615487646290721 : Int) * 1 * (3402602498922721576405295826796836050000000 : Int) = (3230917793934254013063263111615487646290721 : Int) * 1701301249461360788202647913398418025000000 * (2 : Int) := rfl
  have hBridge22 : (q11EdgeS003G033082P06LogArgument / pow2z (1 : Int)) = N3.frac (3230917793934254013063263111615487646290721) (3402602498922721576405295826796836050000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (3402602498922721576405295826796836050000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3402602498922721576405295826796836049999999 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (3230917793934254013063263111615487646290721 : Int) * 3 ≤ (4 : Int) * 3402602498922721576405295826796836050000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3917656613888124266431393972340881261127837 rfl
  have hBridge42 : (q11EdgeS003G033082P06LogArgument / pow2z (1 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (3402602498922721576405295826796836050000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3402602498922721576405295826796836049999999 rfl
  have hInt45 : (2 : Int) * 3402602498922721576405295826796836050000000 ≤ (3230917793934254013063263111615487646290721 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2887548383957318886379197681252790838872163 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS003G033082P06LogArgument / pow2z (1 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (141 : Int) - 140 = 1 := rfl
  have he : (Nat.log2 q11EdgeS003G033082P06LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS003G033082P06LogArgument.den : Int) = 1 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 3230917793934254013063263111615487646290721 : Int) - (Nat.log2 1701301249461360788202647913398418025000000 : Int)) = 1
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS003G033082P06LogArgument (1) he hBridge42 hBridge46
theorem q11EdgeS003G033082P06LogDown_exact : rdn (q11EdgeS003G033082P06LogArgument / pow2z q11EdgeS003G033082P06LogK) = q11EdgeS003G033082P06LogDown := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt3 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS003G033082P06LogK = pow2z (1 : Int) := by simp only [q11EdgeS003G033082P06LogK]
  have hBridge8 : pow2z q11EdgeS003G033082P06LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G033082P06LogArgument = N3.frac (3230917793934254013063263111615487646290721) (1701301249461360788202647913398418025000000) := rfl
  have hInt10 : (1701301249461360788202647913398418025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3402602498922721576405295826796836050000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3230917793934254013063263111615487646290721 : Int) * 1 * (3402602498922721576405295826796836050000000 : Int) = (3230917793934254013063263111615487646290721 : Int) * 1701301249461360788202647913398418025000000 * (2 : Int) := rfl
  have hBridge15 : (q11EdgeS003G033082P06LogArgument / pow2z q11EdgeS003G033082P06LogK) = N3.frac (3230917793934254013063263111615487646290721) (3402602498922721576405295826796836050000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (3402602498922721576405295826796836050000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (1044033701833 : Int) * 3402602498922721576405295826796836050000000 ≤ (3230917793934254013063263111615487646290721 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2589167017846440722352454891644095584666496 rfl
  have hInt18 : (3230917793934254013063263111615487646290721 : Int) * 1099511627776 < ((1044033701833 : Int)+1) * 3402602498922721576405295826796836050000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 813435481076280854052840935152740465333503 rfl
  have hBridge19 : (rdn (q11EdgeS003G033082P06LogArgument / pow2z q11EdgeS003G033082P06LogK)) = N3.frac (1044033701833) 1099511627776 := root129_rdn_cert (1044033701833 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS003G033082P06LogDown = N3.frac (1044033701833) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1044033701833 : Int) * 1099511627776 = (1044033701833 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS003G033082P06LogArgument / pow2z q11EdgeS003G033082P06LogK)) = q11EdgeS003G033082P06LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS003G033082P06LogUp_exact : rup (q11EdgeS003G033082P06LogArgument / pow2z q11EdgeS003G033082P06LogK) = q11EdgeS003G033082P06LogUp := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt3 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS003G033082P06LogK = pow2z (1 : Int) := by simp only [q11EdgeS003G033082P06LogK]
  have hBridge8 : pow2z q11EdgeS003G033082P06LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G033082P06LogArgument = N3.frac (3230917793934254013063263111615487646290721) (1701301249461360788202647913398418025000000) := rfl
  have hInt10 : (1701301249461360788202647913398418025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3402602498922721576405295826796836050000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3230917793934254013063263111615487646290721 : Int) * 1 * (3402602498922721576405295826796836050000000 : Int) = (3230917793934254013063263111615487646290721 : Int) * 1701301249461360788202647913398418025000000 * (2 : Int) := rfl
  have hBridge15 : (q11EdgeS003G033082P06LogArgument / pow2z q11EdgeS003G033082P06LogK) = N3.frac (3230917793934254013063263111615487646290721) (3402602498922721576405295826796836050000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (3402602498922721576405295826796836050000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((1044033701834 : Int)-1) * 3402602498922721576405295826796836050000000 < (3230917793934254013063263111615487646290721 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2589167017846440722352454891644095584666495 rfl
  have hInt18 : (3230917793934254013063263111615487646290721 : Int) * 1099511627776 ≤ (1044033701834 : Int) * 3402602498922721576405295826796836050000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 813435481076280854052840935152740465333504 rfl
  have hBridge19 : (rup (q11EdgeS003G033082P06LogArgument / pow2z q11EdgeS003G033082P06LogK)) = N3.frac (1044033701834) 1099511627776 := root129_rup_cert (1044033701834 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS003G033082P06LogUp = N3.frac (522016850917) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1044033701834 : Int) * 549755813888 = (522016850917 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS003G033082P06LogArgument / pow2z q11EdgeS003G033082P06LogK)) = q11EdgeS003G033082P06LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS003G033082P06LogY_exact : logCoordinate q11EdgeS003G033082P06LogDown = q11EdgeS003G033082P06LogY := by
  have hBridge1 : q11EdgeS003G033082P06LogDown = N3.frac (1044033701833) (1099511627776) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((1044033701833 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-55477925943 : Int) * 1099511627776 * 1 := rfl
  have hBridge7 : (q11EdgeS003G033082P06LogDown - (1 : Rat)) = N3.frac (-55477925943) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((1044033701833 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (2143545329609 : Int) * 1099511627776 * 1 := rfl
  have hBridge13 : (q11EdgeS003G033082P06LogDown + (1 : Rat)) = N3.frac (2143545329609) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (2143545329609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2143545329609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-55477925943 : Int) * 1099511627776 * (2143545329609 : Int) = (-55477925943 : Int) * 1099511627776 * (2143545329609 : Int) := rfl
  have hBridge19 : ((q11EdgeS003G033082P06LogDown - (1 : Rat)) / (q11EdgeS003G033082P06LogDown + (1 : Rat))) = N3.frac (-55477925943) (2143545329609) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS003G033082P06LogDown = ((q11EdgeS003G033082P06LogDown - (1 : Rat)) / (q11EdgeS003G033082P06LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS003G033082P06LogDown = N3.frac (-55477925943) (2143545329609) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS003G033082P06LogY = N3.frac (-55477925943) (2143545329609) := rfl
  have hInt23 : (2143545329609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (2143545329609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-55477925943 : Int) * 2143545329609 = (-55477925943 : Int) * 2143545329609 := rfl
  have hBridge26 : logCoordinate q11EdgeS003G033082P06LogDown = q11EdgeS003G033082P06LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS003G033082P06LogH0 : Rat := ((71695477654910789468786562308837363159661377264988154999180485606448118978533970863909562224206035403155471180747651885825252 : Rat) / 71679466480320608904861859322614291595269457873933602377488872555145905117045092873586585177440952697704518137965388590494035)
def q11EdgeS003G033082P06LogH1 : Rat := ((15606446034376478228672249853831463335983689405507185404829183142378153465880853910539942585476492099 : Rat) / 46800519609077760199670110786874137418363033584353003937067409124120995181367474447949500482255521705)
def q11EdgeS003G033082P06LogH2 : Rat := ((679363052236096378451091792222516341317192763680723090993142001705952167712 : Rat) / 3395189946499159073175781672475388069421712217845534463823212736185028184435)
def q11EdgeS003G033082P06LogH3 : Rat := ((21123068950024129761766556057884018634390870530085 : Rat) / 147784446015933246767137851169168671093515356161127)
def q11EdgeS003G033082P06LogH4 : Rat := ((4597304780306959445906812 : Rat) / 41353079220797008068835929)
def q11EdgeS003G033082P06LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS003G033082P06LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS003G033082P06LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS003G033082P06LogP1 : Rat := ((3077800266936992439249 : Rat) / 4594786580088556452092881)
def q11EdgeS003G033082P06LogP2 : Rat := ((9472854483157421914399076911677790955684001 : Rat) / 21112063716561892395305407309881238727645050880161)
def q11EdgeS003G033082P06LogP3 : Rat := ((29155554056917198716836206095747401861203543570450528958233755249 : Rat) / 97005427042833116376450904927868230554906063367015270394948935319572233841)
def q11EdgeS003G033082P06LogP4 : Rat := ((89734972059075667064100257606830584510874402396958578596451446602008853407489767368001 : Rat) / 445719234372169144758762959874991784936790796041457180353022944039247573155880709028090480783385921)
def q11EdgeS003G033082P06LogP5 : Rat := ((276186320957006646159589381323624807239018172174690794662941559945652568919137960455289100180416819619071249 : Rat) / 2047984756580588825853195980646122617007698796398102925071110644432740146201288367816759576498312934220129089656153959728401)
def q11EdgeS003G033082P06LogP6 : Rat := ((850046332365820924674464941731206156343110868303472196395153900176760225201920303604612434647539771995982590641572642600435052001 : Rat) / 9410052875762418489511301412647110509302206168769704834459463181218077740546844618905655514382976741917973530684696851379156064274231312126785613281)
theorem q11EdgeS003G033082P06LogH6_exact : hsum (q11EdgeS003G033082P06LogY ^ 2) 6 0 = q11EdgeS003G033082P06LogH6 := by
  have hBridge1 : q11EdgeS003G033082P06LogY = N3.frac (-55477925943) (2143545329609) := rfl
  have hInt2 : (2143545329609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2143545329609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4594786580088556452092881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-55477925943 : Int) * (-55477925943 : Int) * (4594786580088556452092881 : Int) = (3077800266936992439249 : Int) * 2143545329609 * 2143545329609 := rfl
  have hBridge6 : (q11EdgeS003G033082P06LogY * q11EdgeS003G033082P06LogY) = N3.frac (3077800266936992439249) (4594786580088556452092881) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G033082P06LogY ^ 2) = (q11EdgeS003G033082P06LogY * q11EdgeS003G033082P06LogY) := pow_two q11EdgeS003G033082P06LogY
  have hBridge8 : (q11EdgeS003G033082P06LogY ^ 2) = N3.frac (3077800266936992439249) (4594786580088556452092881) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G033082P06LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS003G033082P06LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS003G033082P06LogH5_exact : hsum (q11EdgeS003G033082P06LogY ^ 2) 5 1 = q11EdgeS003G033082P06LogH5 := by
  have hBridge1 : q11EdgeS003G033082P06LogY = N3.frac (-55477925943) (2143545329609) := rfl
  have hInt2 : (2143545329609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2143545329609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4594786580088556452092881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-55477925943 : Int) * (-55477925943 : Int) * (4594786580088556452092881 : Int) = (3077800266936992439249 : Int) * 2143545329609 * 2143545329609 := rfl
  have hBridge6 : (q11EdgeS003G033082P06LogY * q11EdgeS003G033082P06LogY) = N3.frac (3077800266936992439249) (4594786580088556452092881) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G033082P06LogY ^ 2) = (q11EdgeS003G033082P06LogY * q11EdgeS003G033082P06LogY) := pow_two q11EdgeS003G033082P06LogY
  have hBridge8 : (q11EdgeS003G033082P06LogY ^ 2) = N3.frac (3077800266936992439249) (4594786580088556452092881) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G033082P06LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G033082P06LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (4594786580088556452092881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (3077800266936992439249 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 4594786580088556452092881 * 1 := rfl
  have hBridge23 : ((q11EdgeS003G033082P06LogY ^ 2) * q11EdgeS003G033082P06LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS003G033082P06LogY ^ 2) * q11EdgeS003G033082P06LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS003G033082P06LogY ^ 2) * q11EdgeS003G033082P06LogH6)) = q11EdgeS003G033082P06LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G033082P06LogY ^ 2) 5 0 q11EdgeS003G033082P06LogH6 q11EdgeS003G033082P06LogH5 q11EdgeS003G033082P06LogH6_exact hBridge32
theorem q11EdgeS003G033082P06LogH4_exact : hsum (q11EdgeS003G033082P06LogY ^ 2) 4 2 = q11EdgeS003G033082P06LogH4 := by
  have hBridge1 : q11EdgeS003G033082P06LogY = N3.frac (-55477925943) (2143545329609) := rfl
  have hInt2 : (2143545329609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2143545329609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4594786580088556452092881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-55477925943 : Int) * (-55477925943 : Int) * (4594786580088556452092881 : Int) = (3077800266936992439249 : Int) * 2143545329609 * 2143545329609 := rfl
  have hBridge6 : (q11EdgeS003G033082P06LogY * q11EdgeS003G033082P06LogY) = N3.frac (3077800266936992439249) (4594786580088556452092881) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G033082P06LogY ^ 2) = (q11EdgeS003G033082P06LogY * q11EdgeS003G033082P06LogY) := pow_two q11EdgeS003G033082P06LogY
  have hBridge8 : (q11EdgeS003G033082P06LogY ^ 2) = N3.frac (3077800266936992439249) (4594786580088556452092881) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G033082P06LogH4 = N3.frac (4597304780306959445906812) (41353079220797008068835929) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G033082P06LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (4594786580088556452092881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (4594786580088556452092881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (3077800266936992439249 : Int) * (1 : Int) * (4594786580088556452092881 : Int) = (279800024266999312659 : Int) * 4594786580088556452092881 * 11 := rfl
  have hBridge23 : ((q11EdgeS003G033082P06LogY ^ 2) * q11EdgeS003G033082P06LogH5) = N3.frac (279800024266999312659) (4594786580088556452092881) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (4594786580088556452092881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (41353079220797008068835929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 4594786580088556452092881 + (279800024266999312659 : Int) * 9) * (41353079220797008068835929 : Int) = (4597304780306959445906812 : Int) * 9 * 4594786580088556452092881 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS003G033082P06LogY ^ 2) * q11EdgeS003G033082P06LogH5)) = N3.frac (4597304780306959445906812) (41353079220797008068835929) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (41353079220797008068835929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (41353079220797008068835929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (4597304780306959445906812 : Int) * 41353079220797008068835929 = (4597304780306959445906812 : Int) * 41353079220797008068835929 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS003G033082P06LogY ^ 2) * q11EdgeS003G033082P06LogH5)) = q11EdgeS003G033082P06LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G033082P06LogY ^ 2) 4 1 q11EdgeS003G033082P06LogH5 q11EdgeS003G033082P06LogH4 q11EdgeS003G033082P06LogH5_exact hBridge32
theorem q11EdgeS003G033082P06LogH3_exact : hsum (q11EdgeS003G033082P06LogY ^ 2) 3 3 = q11EdgeS003G033082P06LogH3 := by
  have hBridge1 : q11EdgeS003G033082P06LogY = N3.frac (-55477925943) (2143545329609) := rfl
  have hInt2 : (2143545329609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2143545329609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4594786580088556452092881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-55477925943 : Int) * (-55477925943 : Int) * (4594786580088556452092881 : Int) = (3077800266936992439249 : Int) * 2143545329609 * 2143545329609 := rfl
  have hBridge6 : (q11EdgeS003G033082P06LogY * q11EdgeS003G033082P06LogY) = N3.frac (3077800266936992439249) (4594786580088556452092881) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G033082P06LogY ^ 2) = (q11EdgeS003G033082P06LogY * q11EdgeS003G033082P06LogY) := pow_two q11EdgeS003G033082P06LogY
  have hBridge8 : (q11EdgeS003G033082P06LogY ^ 2) = N3.frac (3077800266936992439249) (4594786580088556452092881) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G033082P06LogH3 = N3.frac (21123068950024129761766556057884018634390870530085) (147784446015933246767137851169168671093515356161127) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G033082P06LogH4 = N3.frac (4597304780306959445906812) (41353079220797008068835929) := rfl
  have hInt19 : (4594786580088556452092881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (41353079220797008068835929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (21112063716561892395305407309881238727645050880161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (3077800266936992439249 : Int) * (4597304780306959445906812 : Int) * (21112063716561892395305407309881238727645050880161 : Int) = (1572176208891052351592678286111415249402807132 : Int) * 4594786580088556452092881 * 41353079220797008068835929 := rfl
  have hBridge23 : ((q11EdgeS003G033082P06LogY ^ 2) * q11EdgeS003G033082P06LogH4) = N3.frac (1572176208891052351592678286111415249402807132) (21112063716561892395305407309881238727645050880161) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (21112063716561892395305407309881238727645050880161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (147784446015933246767137851169168671093515356161127 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 21112063716561892395305407309881238727645050880161 + (1572176208891052351592678286111415249402807132 : Int) * 7) * (147784446015933246767137851169168671093515356161127 : Int) = (21123068950024129761766556057884018634390870530085 : Int) * 7 * 21112063716561892395305407309881238727645050880161 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS003G033082P06LogY ^ 2) * q11EdgeS003G033082P06LogH4)) = N3.frac (21123068950024129761766556057884018634390870530085) (147784446015933246767137851169168671093515356161127) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (147784446015933246767137851169168671093515356161127 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (147784446015933246767137851169168671093515356161127 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (21123068950024129761766556057884018634390870530085 : Int) * 147784446015933246767137851169168671093515356161127 = (21123068950024129761766556057884018634390870530085 : Int) * 147784446015933246767137851169168671093515356161127 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS003G033082P06LogY ^ 2) * q11EdgeS003G033082P06LogH4)) = q11EdgeS003G033082P06LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G033082P06LogY ^ 2) 3 2 q11EdgeS003G033082P06LogH4 q11EdgeS003G033082P06LogH3 q11EdgeS003G033082P06LogH4_exact hBridge32
theorem q11EdgeS003G033082P06LogH2_exact : hsum (q11EdgeS003G033082P06LogY ^ 2) 2 4 = q11EdgeS003G033082P06LogH2 := by
  have hBridge1 : q11EdgeS003G033082P06LogY = N3.frac (-55477925943) (2143545329609) := rfl
  have hInt2 : (2143545329609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2143545329609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4594786580088556452092881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-55477925943 : Int) * (-55477925943 : Int) * (4594786580088556452092881 : Int) = (3077800266936992439249 : Int) * 2143545329609 * 2143545329609 := rfl
  have hBridge6 : (q11EdgeS003G033082P06LogY * q11EdgeS003G033082P06LogY) = N3.frac (3077800266936992439249) (4594786580088556452092881) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G033082P06LogY ^ 2) = (q11EdgeS003G033082P06LogY * q11EdgeS003G033082P06LogY) := pow_two q11EdgeS003G033082P06LogY
  have hBridge8 : (q11EdgeS003G033082P06LogY ^ 2) = N3.frac (3077800266936992439249) (4594786580088556452092881) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G033082P06LogH2 = N3.frac (679363052236096378451091792222516341317192763680723090993142001705952167712) (3395189946499159073175781672475388069421712217845534463823212736185028184435) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G033082P06LogH3 = N3.frac (21123068950024129761766556057884018634390870530085) (147784446015933246767137851169168671093515356161127) := rfl
  have hInt19 : (4594786580088556452092881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (147784446015933246767137851169168671093515356161127 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (679037989299831814635156334495077613884342443569106892764642547237005636887 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (3077800266936992439249 : Int) * (21123068950024129761766556057884018634390870530085 : Int) * (679037989299831814635156334495077613884342443569106892764642547237005636887 : Int) = (65012587252912763187091545487745486570064022323239645699890893789306165 : Int) * 4594786580088556452092881 * 147784446015933246767137851169168671093515356161127 := rfl
  have hBridge23 : ((q11EdgeS003G033082P06LogY ^ 2) * q11EdgeS003G033082P06LogH3) = N3.frac (65012587252912763187091545487745486570064022323239645699890893789306165) (679037989299831814635156334495077613884342443569106892764642547237005636887) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (679037989299831814635156334495077613884342443569106892764642547237005636887 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (3395189946499159073175781672475388069421712217845534463823212736185028184435 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 679037989299831814635156334495077613884342443569106892764642547237005636887 + (65012587252912763187091545487745486570064022323239645699890893789306165 : Int) * 5) * (3395189946499159073175781672475388069421712217845534463823212736185028184435 : Int) = (679363052236096378451091792222516341317192763680723090993142001705952167712 : Int) * 5 * 679037989299831814635156334495077613884342443569106892764642547237005636887 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS003G033082P06LogY ^ 2) * q11EdgeS003G033082P06LogH3)) = N3.frac (679363052236096378451091792222516341317192763680723090993142001705952167712) (3395189946499159073175781672475388069421712217845534463823212736185028184435) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (3395189946499159073175781672475388069421712217845534463823212736185028184435 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (3395189946499159073175781672475388069421712217845534463823212736185028184435 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (679363052236096378451091792222516341317192763680723090993142001705952167712 : Int) * 3395189946499159073175781672475388069421712217845534463823212736185028184435 = (679363052236096378451091792222516341317192763680723090993142001705952167712 : Int) * 3395189946499159073175781672475388069421712217845534463823212736185028184435 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS003G033082P06LogY ^ 2) * q11EdgeS003G033082P06LogH3)) = q11EdgeS003G033082P06LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G033082P06LogY ^ 2) 2 3 q11EdgeS003G033082P06LogH3 q11EdgeS003G033082P06LogH2 q11EdgeS003G033082P06LogH3_exact hBridge32
theorem q11EdgeS003G033082P06LogH1_exact : hsum (q11EdgeS003G033082P06LogY ^ 2) 1 5 = q11EdgeS003G033082P06LogH1 := by
  have hBridge1 : q11EdgeS003G033082P06LogY = N3.frac (-55477925943) (2143545329609) := rfl
  have hInt2 : (2143545329609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2143545329609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4594786580088556452092881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-55477925943 : Int) * (-55477925943 : Int) * (4594786580088556452092881 : Int) = (3077800266936992439249 : Int) * 2143545329609 * 2143545329609 := rfl
  have hBridge6 : (q11EdgeS003G033082P06LogY * q11EdgeS003G033082P06LogY) = N3.frac (3077800266936992439249) (4594786580088556452092881) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G033082P06LogY ^ 2) = (q11EdgeS003G033082P06LogY * q11EdgeS003G033082P06LogY) := pow_two q11EdgeS003G033082P06LogY
  have hBridge8 : (q11EdgeS003G033082P06LogY ^ 2) = N3.frac (3077800266936992439249) (4594786580088556452092881) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G033082P06LogH1 = N3.frac (15606446034376478228672249853831463335983689405507185404829183142378153465880853910539942585476492099) (46800519609077760199670110786874137418363033584353003937067409124120995181367474447949500482255521705) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G033082P06LogH2 = N3.frac (679363052236096378451091792222516341317192763680723090993142001705952167712) (3395189946499159073175781672475388069421712217845534463823212736185028184435) := rfl
  have hInt19 : (4594786580088556452092881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3395189946499159073175781672475388069421712217845534463823212736185028184435 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (15600173203025920066556703595624712472787677861451001312355803041373665060455824815983166827418507235 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (3077800266936992439249 : Int) * (679363052236096378451091792222516341317192763680723090993142001705952167712 : Int) * (15600173203025920066556703595624712472787677861451001312355803041373665060455824815983166827418507235 : Int) = (2090943783519387371848752735583621065337181352061364157793367001496135141676364852258586019328288 : Int) * 4594786580088556452092881 * 3395189946499159073175781672475388069421712217845534463823212736185028184435 := rfl
  have hBridge23 : ((q11EdgeS003G033082P06LogY ^ 2) * q11EdgeS003G033082P06LogH2) = N3.frac (2090943783519387371848752735583621065337181352061364157793367001496135141676364852258586019328288) (15600173203025920066556703595624712472787677861451001312355803041373665060455824815983166827418507235) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (15600173203025920066556703595624712472787677861451001312355803041373665060455824815983166827418507235 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (46800519609077760199670110786874137418363033584353003937067409124120995181367474447949500482255521705 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 15600173203025920066556703595624712472787677861451001312355803041373665060455824815983166827418507235 + (2090943783519387371848752735583621065337181352061364157793367001496135141676364852258586019328288 : Int) * 3) * (46800519609077760199670110786874137418363033584353003937067409124120995181367474447949500482255521705 : Int) = (15606446034376478228672249853831463335983689405507185404829183142378153465880853910539942585476492099 : Int) * 3 * 15600173203025920066556703595624712472787677861451001312355803041373665060455824815983166827418507235 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS003G033082P06LogY ^ 2) * q11EdgeS003G033082P06LogH2)) = N3.frac (15606446034376478228672249853831463335983689405507185404829183142378153465880853910539942585476492099) (46800519609077760199670110786874137418363033584353003937067409124120995181367474447949500482255521705) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (46800519609077760199670110786874137418363033584353003937067409124120995181367474447949500482255521705 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (46800519609077760199670110786874137418363033584353003937067409124120995181367474447949500482255521705 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (15606446034376478228672249853831463335983689405507185404829183142378153465880853910539942585476492099 : Int) * 46800519609077760199670110786874137418363033584353003937067409124120995181367474447949500482255521705 = (15606446034376478228672249853831463335983689405507185404829183142378153465880853910539942585476492099 : Int) * 46800519609077760199670110786874137418363033584353003937067409124120995181367474447949500482255521705 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS003G033082P06LogY ^ 2) * q11EdgeS003G033082P06LogH2)) = q11EdgeS003G033082P06LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G033082P06LogY ^ 2) 1 4 q11EdgeS003G033082P06LogH2 q11EdgeS003G033082P06LogH1 q11EdgeS003G033082P06LogH2_exact hBridge32
theorem q11EdgeS003G033082P06LogH0_exact : hsum (q11EdgeS003G033082P06LogY ^ 2) 0 6 = q11EdgeS003G033082P06LogH0 := by
  have hBridge1 : q11EdgeS003G033082P06LogY = N3.frac (-55477925943) (2143545329609) := rfl
  have hInt2 : (2143545329609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2143545329609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4594786580088556452092881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-55477925943 : Int) * (-55477925943 : Int) * (4594786580088556452092881 : Int) = (3077800266936992439249 : Int) * 2143545329609 * 2143545329609 := rfl
  have hBridge6 : (q11EdgeS003G033082P06LogY * q11EdgeS003G033082P06LogY) = N3.frac (3077800266936992439249) (4594786580088556452092881) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G033082P06LogY ^ 2) = (q11EdgeS003G033082P06LogY * q11EdgeS003G033082P06LogY) := pow_two q11EdgeS003G033082P06LogY
  have hBridge8 : (q11EdgeS003G033082P06LogY ^ 2) = N3.frac (3077800266936992439249) (4594786580088556452092881) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G033082P06LogH0 = N3.frac (71695477654910789468786562308837363159661377264988154999180485606448118978533970863909562224206035403155471180747651885825252) (71679466480320608904861859322614291595269457873933602377488872555145905117045092873586585177440952697704518137965388590494035) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G033082P06LogH1 = N3.frac (15606446034376478228672249853831463335983689405507185404829183142378153465880853910539942585476492099) (46800519609077760199670110786874137418363033584353003937067409124120995181367474447949500482255521705) := rfl
  have hInt19 : (4594786580088556452092881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (46800519609077760199670110786874137418363033584353003937067409124120995181367474447949500482255521705 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (71679466480320608904861859322614291595269457873933602377488872555145905117045092873586585177440952697704518137965388590494035 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (3077800266936992439249 : Int) * (15606446034376478228672249853831463335983689405507185404829183142378153465880853910539942585476492099 : Int) * (71679466480320608904861859322614291595269457873933602377488872555145905117045092873586585177440952697704518137965388590494035 : Int) = (16011174590180563924702986223071564391919391054552621691613051302213861488877990322977046765082705450953042782263295331217 : Int) * 4594786580088556452092881 * 46800519609077760199670110786874137418363033584353003937067409124120995181367474447949500482255521705 := rfl
  have hBridge23 : ((q11EdgeS003G033082P06LogY ^ 2) * q11EdgeS003G033082P06LogH1) = N3.frac (16011174590180563924702986223071564391919391054552621691613051302213861488877990322977046765082705450953042782263295331217) (71679466480320608904861859322614291595269457873933602377488872555145905117045092873586585177440952697704518137965388590494035) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (71679466480320608904861859322614291595269457873933602377488872555145905117045092873586585177440952697704518137965388590494035 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (71679466480320608904861859322614291595269457873933602377488872555145905117045092873586585177440952697704518137965388590494035 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 71679466480320608904861859322614291595269457873933602377488872555145905117045092873586585177440952697704518137965388590494035 + (16011174590180563924702986223071564391919391054552621691613051302213861488877990322977046765082705450953042782263295331217 : Int) * 1) * (71679466480320608904861859322614291595269457873933602377488872555145905117045092873586585177440952697704518137965388590494035 : Int) = (71695477654910789468786562308837363159661377264988154999180485606448118978533970863909562224206035403155471180747651885825252 : Int) * 1 * 71679466480320608904861859322614291595269457873933602377488872555145905117045092873586585177440952697704518137965388590494035 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS003G033082P06LogY ^ 2) * q11EdgeS003G033082P06LogH1)) = N3.frac (71695477654910789468786562308837363159661377264988154999180485606448118978533970863909562224206035403155471180747651885825252) (71679466480320608904861859322614291595269457873933602377488872555145905117045092873586585177440952697704518137965388590494035) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (71679466480320608904861859322614291595269457873933602377488872555145905117045092873586585177440952697704518137965388590494035 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (71679466480320608904861859322614291595269457873933602377488872555145905117045092873586585177440952697704518137965388590494035 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (71695477654910789468786562308837363159661377264988154999180485606448118978533970863909562224206035403155471180747651885825252 : Int) * 71679466480320608904861859322614291595269457873933602377488872555145905117045092873586585177440952697704518137965388590494035 = (71695477654910789468786562308837363159661377264988154999180485606448118978533970863909562224206035403155471180747651885825252 : Int) * 71679466480320608904861859322614291595269457873933602377488872555145905117045092873586585177440952697704518137965388590494035 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS003G033082P06LogY ^ 2) * q11EdgeS003G033082P06LogH1)) = q11EdgeS003G033082P06LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G033082P06LogY ^ 2) 0 5 q11EdgeS003G033082P06LogH1 q11EdgeS003G033082P06LogH0 q11EdgeS003G033082P06LogH1_exact hBridge32
theorem q11EdgeS003G033082P06LogP0_exact : (q11EdgeS003G033082P06LogY ^ 2) ^ (0 : Nat) = q11EdgeS003G033082P06LogP0 := by
  have hBridge1 : q11EdgeS003G033082P06LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS003G033082P06LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS003G033082P06LogP1_exact : (q11EdgeS003G033082P06LogY ^ 2) ^ (1 : Nat) = q11EdgeS003G033082P06LogP1 := by
  have hBridge1 : q11EdgeS003G033082P06LogP1 = N3.frac (3077800266936992439249) (4594786580088556452092881) := rfl
  have hBridge2 : q11EdgeS003G033082P06LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS003G033082P06LogY = N3.frac (-55477925943) (2143545329609) := rfl
  have hInt4 : (2143545329609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2143545329609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4594786580088556452092881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-55477925943 : Int) * (-55477925943 : Int) * (4594786580088556452092881 : Int) = (3077800266936992439249 : Int) * 2143545329609 * 2143545329609 := rfl
  have hBridge8 : (q11EdgeS003G033082P06LogY * q11EdgeS003G033082P06LogY) = N3.frac (3077800266936992439249) (4594786580088556452092881) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G033082P06LogY ^ 2) = (q11EdgeS003G033082P06LogY * q11EdgeS003G033082P06LogY) := pow_two q11EdgeS003G033082P06LogY
  have hBridge10 : (q11EdgeS003G033082P06LogY ^ 2) = N3.frac (3077800266936992439249) (4594786580088556452092881) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4594786580088556452092881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4594786580088556452092881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (3077800266936992439249 : Int) * (4594786580088556452092881 : Int) = (3077800266936992439249 : Int) * 1 * 4594786580088556452092881 := rfl
  have hBridge15 : (q11EdgeS003G033082P06LogP0 * (q11EdgeS003G033082P06LogY ^ 2)) = N3.frac (3077800266936992439249) (4594786580088556452092881) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (4594786580088556452092881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (4594786580088556452092881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (3077800266936992439249 : Int) * 4594786580088556452092881 = (3077800266936992439249 : Int) * 4594786580088556452092881 := rfl
  have hBridge19 : (q11EdgeS003G033082P06LogP0 * (q11EdgeS003G033082P06LogY ^ 2)) = q11EdgeS003G033082P06LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G033082P06LogY ^ 2) 0 q11EdgeS003G033082P06LogP0 q11EdgeS003G033082P06LogP1 q11EdgeS003G033082P06LogP0_exact hBridge19
theorem q11EdgeS003G033082P06LogP2_exact : (q11EdgeS003G033082P06LogY ^ 2) ^ (2 : Nat) = q11EdgeS003G033082P06LogP2 := by
  have hBridge1 : q11EdgeS003G033082P06LogP2 = N3.frac (9472854483157421914399076911677790955684001) (21112063716561892395305407309881238727645050880161) := rfl
  have hBridge2 : q11EdgeS003G033082P06LogP1 = N3.frac (3077800266936992439249) (4594786580088556452092881) := rfl
  have hBridge3 : q11EdgeS003G033082P06LogY = N3.frac (-55477925943) (2143545329609) := rfl
  have hInt4 : (2143545329609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2143545329609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4594786580088556452092881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-55477925943 : Int) * (-55477925943 : Int) * (4594786580088556452092881 : Int) = (3077800266936992439249 : Int) * 2143545329609 * 2143545329609 := rfl
  have hBridge8 : (q11EdgeS003G033082P06LogY * q11EdgeS003G033082P06LogY) = N3.frac (3077800266936992439249) (4594786580088556452092881) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G033082P06LogY ^ 2) = (q11EdgeS003G033082P06LogY * q11EdgeS003G033082P06LogY) := pow_two q11EdgeS003G033082P06LogY
  have hBridge10 : (q11EdgeS003G033082P06LogY ^ 2) = N3.frac (3077800266936992439249) (4594786580088556452092881) := hBridge9.trans hBridge8
  have hInt11 : (4594786580088556452092881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4594786580088556452092881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (21112063716561892395305407309881238727645050880161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3077800266936992439249 : Int) * (3077800266936992439249 : Int) * (21112063716561892395305407309881238727645050880161 : Int) = (9472854483157421914399076911677790955684001 : Int) * 4594786580088556452092881 * 4594786580088556452092881 := rfl
  have hBridge15 : (q11EdgeS003G033082P06LogP1 * (q11EdgeS003G033082P06LogY ^ 2)) = N3.frac (9472854483157421914399076911677790955684001) (21112063716561892395305407309881238727645050880161) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (21112063716561892395305407309881238727645050880161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (21112063716561892395305407309881238727645050880161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (9472854483157421914399076911677790955684001 : Int) * 21112063716561892395305407309881238727645050880161 = (9472854483157421914399076911677790955684001 : Int) * 21112063716561892395305407309881238727645050880161 := rfl
  have hBridge19 : (q11EdgeS003G033082P06LogP1 * (q11EdgeS003G033082P06LogY ^ 2)) = q11EdgeS003G033082P06LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G033082P06LogY ^ 2) 1 q11EdgeS003G033082P06LogP1 q11EdgeS003G033082P06LogP2 q11EdgeS003G033082P06LogP1_exact hBridge19
theorem q11EdgeS003G033082P06LogP3_exact : (q11EdgeS003G033082P06LogY ^ 2) ^ (3 : Nat) = q11EdgeS003G033082P06LogP3 := by
  have hBridge1 : q11EdgeS003G033082P06LogP3 = N3.frac (29155554056917198716836206095747401861203543570450528958233755249) (97005427042833116376450904927868230554906063367015270394948935319572233841) := rfl
  have hBridge2 : q11EdgeS003G033082P06LogP2 = N3.frac (9472854483157421914399076911677790955684001) (21112063716561892395305407309881238727645050880161) := rfl
  have hBridge3 : q11EdgeS003G033082P06LogY = N3.frac (-55477925943) (2143545329609) := rfl
  have hInt4 : (2143545329609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2143545329609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4594786580088556452092881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-55477925943 : Int) * (-55477925943 : Int) * (4594786580088556452092881 : Int) = (3077800266936992439249 : Int) * 2143545329609 * 2143545329609 := rfl
  have hBridge8 : (q11EdgeS003G033082P06LogY * q11EdgeS003G033082P06LogY) = N3.frac (3077800266936992439249) (4594786580088556452092881) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G033082P06LogY ^ 2) = (q11EdgeS003G033082P06LogY * q11EdgeS003G033082P06LogY) := pow_two q11EdgeS003G033082P06LogY
  have hBridge10 : (q11EdgeS003G033082P06LogY ^ 2) = N3.frac (3077800266936992439249) (4594786580088556452092881) := hBridge9.trans hBridge8
  have hInt11 : (21112063716561892395305407309881238727645050880161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4594786580088556452092881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (97005427042833116376450904927868230554906063367015270394948935319572233841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9472854483157421914399076911677790955684001 : Int) * (3077800266936992439249 : Int) * (97005427042833116376450904927868230554906063367015270394948935319572233841 : Int) = (29155554056917198716836206095747401861203543570450528958233755249 : Int) * 21112063716561892395305407309881238727645050880161 * 4594786580088556452092881 := rfl
  have hBridge15 : (q11EdgeS003G033082P06LogP2 * (q11EdgeS003G033082P06LogY ^ 2)) = N3.frac (29155554056917198716836206095747401861203543570450528958233755249) (97005427042833116376450904927868230554906063367015270394948935319572233841) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (97005427042833116376450904927868230554906063367015270394948935319572233841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (97005427042833116376450904927868230554906063367015270394948935319572233841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (29155554056917198716836206095747401861203543570450528958233755249 : Int) * 97005427042833116376450904927868230554906063367015270394948935319572233841 = (29155554056917198716836206095747401861203543570450528958233755249 : Int) * 97005427042833116376450904927868230554906063367015270394948935319572233841 := rfl
  have hBridge19 : (q11EdgeS003G033082P06LogP2 * (q11EdgeS003G033082P06LogY ^ 2)) = q11EdgeS003G033082P06LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G033082P06LogY ^ 2) 2 q11EdgeS003G033082P06LogP2 q11EdgeS003G033082P06LogP3 q11EdgeS003G033082P06LogP2_exact hBridge19
theorem q11EdgeS003G033082P06LogP4_exact : (q11EdgeS003G033082P06LogY ^ 2) ^ (4 : Nat) = q11EdgeS003G033082P06LogP4 := by
  have hBridge1 : q11EdgeS003G033082P06LogP4 = N3.frac (89734972059075667064100257606830584510874402396958578596451446602008853407489767368001) (445719234372169144758762959874991784936790796041457180353022944039247573155880709028090480783385921) := rfl
  have hBridge2 : q11EdgeS003G033082P06LogP3 = N3.frac (29155554056917198716836206095747401861203543570450528958233755249) (97005427042833116376450904927868230554906063367015270394948935319572233841) := rfl
  have hBridge3 : q11EdgeS003G033082P06LogY = N3.frac (-55477925943) (2143545329609) := rfl
  have hInt4 : (2143545329609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2143545329609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4594786580088556452092881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-55477925943 : Int) * (-55477925943 : Int) * (4594786580088556452092881 : Int) = (3077800266936992439249 : Int) * 2143545329609 * 2143545329609 := rfl
  have hBridge8 : (q11EdgeS003G033082P06LogY * q11EdgeS003G033082P06LogY) = N3.frac (3077800266936992439249) (4594786580088556452092881) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G033082P06LogY ^ 2) = (q11EdgeS003G033082P06LogY * q11EdgeS003G033082P06LogY) := pow_two q11EdgeS003G033082P06LogY
  have hBridge10 : (q11EdgeS003G033082P06LogY ^ 2) = N3.frac (3077800266936992439249) (4594786580088556452092881) := hBridge9.trans hBridge8
  have hInt11 : (97005427042833116376450904927868230554906063367015270394948935319572233841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4594786580088556452092881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (445719234372169144758762959874991784936790796041457180353022944039247573155880709028090480783385921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (29155554056917198716836206095747401861203543570450528958233755249 : Int) * (3077800266936992439249 : Int) * (445719234372169144758762959874991784936790796041457180353022944039247573155880709028090480783385921 : Int) = (89734972059075667064100257606830584510874402396958578596451446602008853407489767368001 : Int) * 97005427042833116376450904927868230554906063367015270394948935319572233841 * 4594786580088556452092881 := rfl
  have hBridge15 : (q11EdgeS003G033082P06LogP3 * (q11EdgeS003G033082P06LogY ^ 2)) = N3.frac (89734972059075667064100257606830584510874402396958578596451446602008853407489767368001) (445719234372169144758762959874991784936790796041457180353022944039247573155880709028090480783385921) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (445719234372169144758762959874991784936790796041457180353022944039247573155880709028090480783385921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (445719234372169144758762959874991784936790796041457180353022944039247573155880709028090480783385921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (89734972059075667064100257606830584510874402396958578596451446602008853407489767368001 : Int) * 445719234372169144758762959874991784936790796041457180353022944039247573155880709028090480783385921 = (89734972059075667064100257606830584510874402396958578596451446602008853407489767368001 : Int) * 445719234372169144758762959874991784936790796041457180353022944039247573155880709028090480783385921 := rfl
  have hBridge19 : (q11EdgeS003G033082P06LogP3 * (q11EdgeS003G033082P06LogY ^ 2)) = q11EdgeS003G033082P06LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G033082P06LogY ^ 2) 3 q11EdgeS003G033082P06LogP3 q11EdgeS003G033082P06LogP4 q11EdgeS003G033082P06LogP3_exact hBridge19
theorem q11EdgeS003G033082P06LogP5_exact : (q11EdgeS003G033082P06LogY ^ 2) ^ (5 : Nat) = q11EdgeS003G033082P06LogP5 := by
  have hBridge1 : q11EdgeS003G033082P06LogP5 = N3.frac (276186320957006646159589381323624807239018172174690794662941559945652568919137960455289100180416819619071249) (2047984756580588825853195980646122617007698796398102925071110644432740146201288367816759576498312934220129089656153959728401) := rfl
  have hBridge2 : q11EdgeS003G033082P06LogP4 = N3.frac (89734972059075667064100257606830584510874402396958578596451446602008853407489767368001) (445719234372169144758762959874991784936790796041457180353022944039247573155880709028090480783385921) := rfl
  have hBridge3 : q11EdgeS003G033082P06LogY = N3.frac (-55477925943) (2143545329609) := rfl
  have hInt4 : (2143545329609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2143545329609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4594786580088556452092881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-55477925943 : Int) * (-55477925943 : Int) * (4594786580088556452092881 : Int) = (3077800266936992439249 : Int) * 2143545329609 * 2143545329609 := rfl
  have hBridge8 : (q11EdgeS003G033082P06LogY * q11EdgeS003G033082P06LogY) = N3.frac (3077800266936992439249) (4594786580088556452092881) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G033082P06LogY ^ 2) = (q11EdgeS003G033082P06LogY * q11EdgeS003G033082P06LogY) := pow_two q11EdgeS003G033082P06LogY
  have hBridge10 : (q11EdgeS003G033082P06LogY ^ 2) = N3.frac (3077800266936992439249) (4594786580088556452092881) := hBridge9.trans hBridge8
  have hInt11 : (445719234372169144758762959874991784936790796041457180353022944039247573155880709028090480783385921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4594786580088556452092881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2047984756580588825853195980646122617007698796398102925071110644432740146201288367816759576498312934220129089656153959728401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (89734972059075667064100257606830584510874402396958578596451446602008853407489767368001 : Int) * (3077800266936992439249 : Int) * (2047984756580588825853195980646122617007698796398102925071110644432740146201288367816759576498312934220129089656153959728401 : Int) = (276186320957006646159589381323624807239018172174690794662941559945652568919137960455289100180416819619071249 : Int) * 445719234372169144758762959874991784936790796041457180353022944039247573155880709028090480783385921 * 4594786580088556452092881 := rfl
  have hBridge15 : (q11EdgeS003G033082P06LogP4 * (q11EdgeS003G033082P06LogY ^ 2)) = N3.frac (276186320957006646159589381323624807239018172174690794662941559945652568919137960455289100180416819619071249) (2047984756580588825853195980646122617007698796398102925071110644432740146201288367816759576498312934220129089656153959728401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (2047984756580588825853195980646122617007698796398102925071110644432740146201288367816759576498312934220129089656153959728401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2047984756580588825853195980646122617007698796398102925071110644432740146201288367816759576498312934220129089656153959728401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (276186320957006646159589381323624807239018172174690794662941559945652568919137960455289100180416819619071249 : Int) * 2047984756580588825853195980646122617007698796398102925071110644432740146201288367816759576498312934220129089656153959728401 = (276186320957006646159589381323624807239018172174690794662941559945652568919137960455289100180416819619071249 : Int) * 2047984756580588825853195980646122617007698796398102925071110644432740146201288367816759576498312934220129089656153959728401 := rfl
  have hBridge19 : (q11EdgeS003G033082P06LogP4 * (q11EdgeS003G033082P06LogY ^ 2)) = q11EdgeS003G033082P06LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G033082P06LogY ^ 2) 4 q11EdgeS003G033082P06LogP4 q11EdgeS003G033082P06LogP5 q11EdgeS003G033082P06LogP4_exact hBridge19
theorem q11EdgeS003G033082P06LogP6_exact : (q11EdgeS003G033082P06LogY ^ 2) ^ (6 : Nat) = q11EdgeS003G033082P06LogP6 := by
  have hBridge1 : q11EdgeS003G033082P06LogP6 = N3.frac (850046332365820924674464941731206156343110868303472196395153900176760225201920303604612434647539771995982590641572642600435052001) (9410052875762418489511301412647110509302206168769704834459463181218077740546844618905655514382976741917973530684696851379156064274231312126785613281) := rfl
  have hBridge2 : q11EdgeS003G033082P06LogP5 = N3.frac (276186320957006646159589381323624807239018172174690794662941559945652568919137960455289100180416819619071249) (2047984756580588825853195980646122617007698796398102925071110644432740146201288367816759576498312934220129089656153959728401) := rfl
  have hBridge3 : q11EdgeS003G033082P06LogY = N3.frac (-55477925943) (2143545329609) := rfl
  have hInt4 : (2143545329609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2143545329609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4594786580088556452092881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-55477925943 : Int) * (-55477925943 : Int) * (4594786580088556452092881 : Int) = (3077800266936992439249 : Int) * 2143545329609 * 2143545329609 := rfl
  have hBridge8 : (q11EdgeS003G033082P06LogY * q11EdgeS003G033082P06LogY) = N3.frac (3077800266936992439249) (4594786580088556452092881) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G033082P06LogY ^ 2) = (q11EdgeS003G033082P06LogY * q11EdgeS003G033082P06LogY) := pow_two q11EdgeS003G033082P06LogY
  have hBridge10 : (q11EdgeS003G033082P06LogY ^ 2) = N3.frac (3077800266936992439249) (4594786580088556452092881) := hBridge9.trans hBridge8
  have hInt11 : (2047984756580588825853195980646122617007698796398102925071110644432740146201288367816759576498312934220129089656153959728401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4594786580088556452092881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (9410052875762418489511301412647110509302206168769704834459463181218077740546844618905655514382976741917973530684696851379156064274231312126785613281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (276186320957006646159589381323624807239018172174690794662941559945652568919137960455289100180416819619071249 : Int) * (3077800266936992439249 : Int) * (9410052875762418489511301412647110509302206168769704834459463181218077740546844618905655514382976741917973530684696851379156064274231312126785613281 : Int) = (850046332365820924674464941731206156343110868303472196395153900176760225201920303604612434647539771995982590641572642600435052001 : Int) * 2047984756580588825853195980646122617007698796398102925071110644432740146201288367816759576498312934220129089656153959728401 * 4594786580088556452092881 := rfl
  have hBridge15 : (q11EdgeS003G033082P06LogP5 * (q11EdgeS003G033082P06LogY ^ 2)) = N3.frac (850046332365820924674464941731206156343110868303472196395153900176760225201920303604612434647539771995982590641572642600435052001) (9410052875762418489511301412647110509302206168769704834459463181218077740546844618905655514382976741917973530684696851379156064274231312126785613281) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (9410052875762418489511301412647110509302206168769704834459463181218077740546844618905655514382976741917973530684696851379156064274231312126785613281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (9410052875762418489511301412647110509302206168769704834459463181218077740546844618905655514382976741917973530684696851379156064274231312126785613281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (850046332365820924674464941731206156343110868303472196395153900176760225201920303604612434647539771995982590641572642600435052001 : Int) * 9410052875762418489511301412647110509302206168769704834459463181218077740546844618905655514382976741917973530684696851379156064274231312126785613281 = (850046332365820924674464941731206156343110868303472196395153900176760225201920303604612434647539771995982590641572642600435052001 : Int) * 9410052875762418489511301412647110509302206168769704834459463181218077740546844618905655514382976741917973530684696851379156064274231312126785613281 := rfl
  have hBridge19 : (q11EdgeS003G033082P06LogP5 * (q11EdgeS003G033082P06LogY ^ 2)) = q11EdgeS003G033082P06LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G033082P06LogY ^ 2) 5 q11EdgeS003G033082P06LogP5 q11EdgeS003G033082P06LogP6 q11EdgeS003G033082P06LogP5_exact hBridge19
def q11EdgeS003G033082P06LogPositive : QI := ⟨((176299225061 : Rat) / 274877906944), ((352598450123 : Rat) / 549755813888)⟩
theorem q11EdgeS003G033082P06LogPositive_exact : logPos q11EdgeS003G033082P06LogArgument q11EdgeS003G033082P06LogK = q11EdgeS003G033082P06LogPositive := by
  refine q11LogPos082_exact q11EdgeS003G033082P06LogArgument q11EdgeS003G033082P06LogK q11EdgeS003G033082P06LogDown q11EdgeS003G033082P06LogUp q11EdgeS003G033082P06LogY q11EdgeS003G033082P06LogH0 q11EdgeS003G033082P06LogP6 q11EdgeS003G033082P06LogPositive
    q11EdgeS003G033082P06LogDown_exact q11EdgeS003G033082P06LogUp_exact q11EdgeS003G033082P06LogY_exact q11EdgeS003G033082P06LogH0_exact q11EdgeS003G033082P06LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G033082P06LogDown = N3.frac (1044033701833) (1099511627776) := rfl
  have hBridge5 : q11EdgeS003G033082P06LogUp = N3.frac (522016850917) (549755813888) := rfl
  have hBridge6 : q11EdgeS003G033082P06LogY = N3.frac (-55477925943) (2143545329609) := rfl
  have hBridge7 : q11EdgeS003G033082P06LogH0 = N3.frac (71695477654910789468786562308837363159661377264988154999180485606448118978533970863909562224206035403155471180747651885825252) (71679466480320608904861859322614291595269457873933602377488872555145905117045092873586585177440952697704518137965388590494035) := rfl
  have hBridge8 : q11EdgeS003G033082P06LogP6 = N3.frac (850046332365820924674464941731206156343110868303472196395153900176760225201920303604612434647539771995982590641572642600435052001) (9410052875762418489511301412647110509302206168769704834459463181218077740546844618905655514382976741917973530684696851379156064274231312126785613281) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt11 : (0 : Int) * 1099511627776 < (1044033701833 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1044033701832 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS003G033082P06LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (2143545329609 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2143545329608 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-55477925943 : Int) * 1 < (0 : Int) * 2143545329609 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 55477925942 rfl
  have hBridge16 : q11EdgeS003G033082P06LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS003G033082P06LogY) = N3.frac (55477925943) (2143545329609) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-55477925943) (2143545329609))
  have hInt18 : (2143545329609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (71679466480320608904861859322614291595269457873933602377488872555145905117045092873586585177440952697704518137965388590494035 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (153648185602756106726967694764305841145155908503551744077635131362950023213203063327828173694178420701536009069733537822844304178223382315 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-55477925943 : Int) * (71695477654910789468786562308837363159661377264988154999180485606448118978533970863909562224206035403155471180747651885825252 : Int) * (153648185602756106726967694764305841145155908503551744077635131362950023213203063327828173694178420701536009069733537822844304178223382315 : Int) = (-3977516399787152088421005213843234327803090372864396749816740206165306187962760442297694424524052794069895378680788998692957621895312636 : Int) * 2143545329609 * 71679466480320608904861859322614291595269457873933602377488872555145905117045092873586585177440952697704518137965388590494035 := rfl
  have hBridge22 : (q11EdgeS003G033082P06LogY * q11EdgeS003G033082P06LogH0) = N3.frac (-3977516399787152088421005213843234327803090372864396749816740206165306187962760442297694424524052794069895378680788998692957621895312636) (153648185602756106726967694764305841145155908503551744077635131362950023213203063327828173694178420701536009069733537822844304178223382315) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (153648185602756106726967694764305841145155908503551744077635131362950023213203063327828173694178420701536009069733537822844304178223382315 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (153648185602756106726967694764305841145155908503551744077635131362950023213203063327828173694178420701536009069733537822844304178223382315 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-3977516399787152088421005213843234327803090372864396749816740206165306187962760442297694424524052794069895378680788998692957621895312636 : Int) * (153648185602756106726967694764305841145155908503551744077635131362950023213203063327828173694178420701536009069733537822844304178223382315 : Int) = (-7955032799574304176842010427686468655606180745728793499633480412330612375925520884595388849048105588139790757361577997385915243790625272 : Int) * 1 * 153648185602756106726967694764305841145155908503551744077635131362950023213203063327828173694178420701536009069733537822844304178223382315 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS003G033082P06LogY * q11EdgeS003G033082P06LogH0)) = N3.frac (-7955032799574304176842010427686468655606180745728793499633480412330612375925520884595388849048105588139790757361577997385915243790625272) (153648185602756106726967694764305841145155908503551744077635131362950023213203063327828173694178420701536009069733537822844304178223382315) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (2143545329609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (9410052875762418489511301412647110509302206168769704834459463181218077740546844618905655514382976741917973530684696851379156064274231312126785613281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (20170874893214271668274498495903197817863645382626330031395050786133304148469872032537031342452266320513143498672865987741777572026958347317919226218100352937129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (55477925943 : Int) * (850046332365820924674464941731206156343110868303472196395153900176760225201920303604612434647539771995982590641572642600435052001 : Int) * (20170874893214271668274498495903197817863645382626330031395050786133304148469872032537031342452266320513143498672865987741777572026958347317919226218100352937129 : Int) = (47158807475109777243489747420513665353668784449978456561369899638093918383420136824764764602593138777940227457130451923241742754492831961943 : Int) * 2143545329609 * 9410052875762418489511301412647110509302206168769704834459463181218077740546844618905655514382976741917973530684696851379156064274231312126785613281 := rfl
  have hBridge32 : ((-q11EdgeS003G033082P06LogY) * q11EdgeS003G033082P06LogP6) = N3.frac (47158807475109777243489747420513665353668784449978456561369899638093918383420136824764764602593138777940227457130451923241742754492831961943) (20170874893214271668274498495903197817863645382626330031395050786133304148469872032537031342452266320513143498672865987741777572026958347317919226218100352937129) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (2143545329609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (2143545329609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (4594786580088556452092881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-55477925943 : Int) * (-55477925943 : Int) * (4594786580088556452092881 : Int) = (3077800266936992439249 : Int) * 2143545329609 * 2143545329609 := rfl
  have hBridge37 : (q11EdgeS003G033082P06LogY * q11EdgeS003G033082P06LogY) = N3.frac (3077800266936992439249) (4594786580088556452092881) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS003G033082P06LogY ^ 2) = (q11EdgeS003G033082P06LogY * q11EdgeS003G033082P06LogY) := pow_two q11EdgeS003G033082P06LogY
  have hBridge39 : (q11EdgeS003G033082P06LogY ^ 2) = N3.frac (3077800266936992439249) (4594786580088556452092881) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (4594786580088556452092881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (4594786580088556452092881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 4594786580088556452092881 - (3077800266936992439249 : Int) * 1) * (4594786580088556452092881 : Int) = (4591708779821619459653632 : Int) * 1 * 4594786580088556452092881 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS003G033082P06LogY ^ 2)) = N3.frac (4591708779821619459653632) (4594786580088556452092881) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (20170874893214271668274498495903197817863645382626330031395050786133304148469872032537031342452266320513143498672865987741777572026958347317919226218100352937129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (4594786580088556452092881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (20157363509595341745307884350528960121773692696453856843907734873504069175459772328330819207901176683778917769270364415221791015592118058092101330640599240409088 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (4591708779821619459653632 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (47158807475109777243489747420513665353668784449978456561369899638093918383420136824764764602593138777940227457130451923241742754492831961943 : Int) * 4594786580088556452092881 * (20157363509595341745307884350528960121773692696453856843907734873504069175459772328330819207901176683778917769270364415221791015592118058092101330640599240409088 : Int) = (47158807475109777243489747420513665353668784449978456561369899638093918383420136824764764602593138777940227457130451923241742754492831961943 : Int) * 20170874893214271668274498495903197817863645382626330031395050786133304148469872032537031342452266320513143498672865987741777572026958347317919226218100352937129 * (4591708779821619459653632 : Int) := rfl
  have hBridge50 : (((-q11EdgeS003G033082P06LogY) * q11EdgeS003G033082P06LogP6) / ((1 : Rat) - (q11EdgeS003G033082P06LogY ^ 2))) = N3.frac (47158807475109777243489747420513665353668784449978456561369899638093918383420136824764764602593138777940227457130451923241742754492831961943) (20157363509595341745307884350528960121773692696453856843907734873504069175459772328330819207901176683778917769270364415221791015592118058092101330640599240409088) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (20157363509595341745307884350528960121773692696453856843907734873504069175459772328330819207901176683778917769270364415221791015592118058092101330640599240409088 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (10078681754797670872653942175264480060886846348226928421953867436752034587729886164165409603950588341889458884635182207610895507796059029046050665320299620204544 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (47158807475109777243489747420513665353668784449978456561369899638093918383420136824764764602593138777940227457130451923241742754492831961943 : Int) * (10078681754797670872653942175264480060886846348226928421953867436752034587729886164165409603950588341889458884635182207610895507796059029046050665320299620204544 : Int) = (47158807475109777243489747420513665353668784449978456561369899638093918383420136824764764602593138777940227457130451923241742754492831961943 : Int) * 1 * 20157363509595341745307884350528960121773692696453856843907734873504069175459772328330819207901176683778917769270364415221791015592118058092101330640599240409088 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS003G033082P06LogY) * q11EdgeS003G033082P06LogP6) / ((1 : Rat) - (q11EdgeS003G033082P06LogY ^ 2)))) = N3.frac (47158807475109777243489747420513665353668784449978456561369899638093918383420136824764764602593138777940227457130451923241742754492831961943) (10078681754797670872653942175264480060886846348226928421953867436752034587729886164165409603950588341889458884635182207610895507796059029046050665320299620204544) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge61 : (q11EdgeS003G033082P06LogK : Rat) = (1 : Rat) := by simp only [q11EdgeS003G033082P06LogK, Int.cast_ofNat, Int.cast_one]
  have hBridge62 : (q11EdgeS003G033082P06LogK : Rat) = N3.frac (1) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (1 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS003G033082P06LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((522016850917 : Int) * 1099511627776 - (1044033701833 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := rfl
  have hBridge71 : (q11EdgeS003G033082P06LogUp - q11EdgeS003G033082P06LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (1044033701833 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (1044033701833 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 1099511627776 * (1044033701833 : Int) = (1 : Int) * 1099511627776 * (1044033701833 : Int) := rfl
  have hBridge77 : ((q11EdgeS003G033082P06LogUp - q11EdgeS003G033082P06LogDown) / q11EdgeS003G033082P06LogDown) = N3.frac (1) (1044033701833) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (153648185602756106726967694764305841145155908503551744077635131362950023213203063327828173694178420701536009069733537822844304178223382315 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (10078681754797670872653942175264480060886846348226928421953867436752034587729886164165409603950588341889458884635182207610895507796059029046050665320299620204544 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (352753861417918480542887976134256802131039622187942494768385360286321210570546015745789336138270591966131060962231377266381342772862066016611773286210486707159040 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-7955032799574304176842010427686468655606180745728793499633480412330612375925520884595388849048105588139790757361577997385915243790625272 : Int) * 10078681754797670872653942175264480060886846348226928421953867436752034587729886164165409603950588341889458884635182207610895507796059029046050665320299620204544 - (47158807475109777243489747420513665353668784449978456561369899638093918383420136824764764602593138777940227457130451923241742754492831961943 : Int) * 153648185602756106726967694764305841145155908503551744077635131362950023213203063327828173694178420701536009069733537822844304178223382315) * (352753861417918480542887976134256802131039622187942494768385360286321210570546015745789336138270591966131060962231377266381342772862066016611773286210486707159040 : Int) = (-18263596974787144852618051763502455858142610987284396930882543606102642141848880604465090524963858343501679702232519666284784845888376490189521039348110031561957 : Int) * 153648185602756106726967694764305841145155908503551744077635131362950023213203063327828173694178420701536009069733537822844304178223382315 * 10078681754797670872653942175264480060886846348226928421953867436752034587729886164165409603950588341889458884635182207610895507796059029046050665320299620204544 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS003G033082P06LogY * q11EdgeS003G033082P06LogH0)) - ((2 : Rat) * (((-q11EdgeS003G033082P06LogY) * q11EdgeS003G033082P06LogP6) / ((1 : Rat) - (q11EdgeS003G033082P06LogY ^ 2))))) = N3.frac (-18263596974787144852618051763502455858142610987284396930882543606102642141848880604465090524963858343501679702232519666284784845888376490189521039348110031561957) (352753861417918480542887976134256802131039622187942494768385360286321210570546015745789336138270591966131060962231377266381342772862066016611773286210486707159040) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (1 : Int) * (693147180559945309417 : Int) * (1000000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS003G033082P06LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (1000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (352753861417918480542887976134256802131039622187942494768385360286321210570546015745789336138270591966131060962231377266381342772862066016611773286210486707159040 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (33641229764739845327652738202500992024520837992471932865942512539512749726347543310717519391848620602238756271575105406416067387853819467221429184552239104000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-18263596974787144852618051763502455858142610987284396930882543606102642141848880604465090524963858343501679702232519666284784845888376490189521039348110031561957 : Int) * 1000000000000000000000 + (693147180559945309417 : Int) * 352753861417918480542887976134256802131039622187942494768385360286321210570546015745789336138270591966131060962231377266381342772862066016611773286210486707159040) * (33641229764739845327652738202500992024520837992471932865942512539512749726347543310717519391848620602238756271575105406416067387853819467221429184552239104000000000000000000000 : Int) = (21576571225993797443892242420724377619750102062526254610624576643880018411095469974092367609669023169860426638402295809583157538977079935938353450309904267372608496297601139243 : Int) * 352753861417918480542887976134256802131039622187942494768385360286321210570546015745789336138270591966131060962231377266381342772862066016611773286210486707159040 * 1000000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS003G033082P06LogY * q11EdgeS003G033082P06LogH0)) - ((2 : Rat) * (((-q11EdgeS003G033082P06LogY) * q11EdgeS003G033082P06LogP6) / ((1 : Rat) - (q11EdgeS003G033082P06LogY ^ 2))))) + ((q11EdgeS003G033082P06LogK : Rat) * L2.lo)) = N3.frac (21576571225993797443892242420724377619750102062526254610624576643880018411095469974092367609669023169860426638402295809583157538977079935938353450309904267372608496297601139243) (33641229764739845327652738202500992024520837992471932865942512539512749726347543310717519391848620602238756271575105406416067387853819467221429184552239104000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (153648185602756106726967694764305841145155908503551744077635131362950023213203063327828173694178420701536009069733537822844304178223382315 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (10078681754797670872653942175264480060886846348226928421953867436752034587729886164165409603950588341889458884635182207610895507796059029046050665320299620204544 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (352753861417918480542887976134256802131039622187942494768385360286321210570546015745789336138270591966131060962231377266381342772862066016611773286210486707159040 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-7955032799574304176842010427686468655606180745728793499633480412330612375925520884595388849048105588139790757361577997385915243790625272 : Int) * 10078681754797670872653942175264480060886846348226928421953867436752034587729886164165409603950588341889458884635182207610895507796059029046050665320299620204544 + (47158807475109777243489747420513665353668784449978456561369899638093918383420136824764764602593138777940227457130451923241742754492831961943 : Int) * 153648185602756106726967694764305841145155908503551744077635131362950023213203063327828173694178420701536009069733537822844304178223382315) * (352753861417918480542887976134256802131039622187942494768385360286321210570546015745789336138270591966131060962231377266381342772862066016611773286210486707159040 : Int) = (-18263596974787144849316935240244771451098328667848440356125728694604150182552987629798516238124448765768146180050999951828968923889244855562599046533611794225947 : Int) * 153648185602756106726967694764305841145155908503551744077635131362950023213203063327828173694178420701536009069733537822844304178223382315 * 10078681754797670872653942175264480060886846348226928421953867436752034587729886164165409603950588341889458884635182207610895507796059029046050665320299620204544 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS003G033082P06LogY * q11EdgeS003G033082P06LogH0)) + ((2 : Rat) * (((-q11EdgeS003G033082P06LogY) * q11EdgeS003G033082P06LogP6) / ((1 : Rat) - (q11EdgeS003G033082P06LogY ^ 2))))) = N3.frac (-18263596974787144849316935240244771451098328667848440356125728694604150182552987629798516238124448765768146180050999951828968923889244855562599046533611794225947) (352753861417918480542887976134256802131039622187942494768385360286321210570546015745789336138270591966131060962231377266381342772862066016611773286210486707159040) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (352753861417918480542887976134256802131039622187942494768385360286321210570546015745789336138270591966131060962231377266381342772862066016611773286210486707159040 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (1044033701833 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (352753861417918480542887976134256802131039622187942494768385360286321210570546015745789336138270591966131060962231377266381342772862066016611773286210486707159040 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-18263596974787144849316935240244771451098328667848440356125728694604150182552987629798516238124448765768146180050999951828968923889244855562599046533611794225947 : Int) * 1044033701833 + (1 : Int) * 352753861417918480542887976134256802131039622187942494768385360286321210570546015745789336138270591966131060962231377266381342772862066016611773286210486707159040) * (352753861417918480542887976134256802131039622187942494768385360286321210570546015745789336138270591966131060962231377266381342772862066016611773286210486707159040 : Int) = (-18263596974449268916003104571006186183764592211728009858413640097787661440550026090837544466015628832213507422929962365437486080556895247552182108331791751863067 : Int) * 352753861417918480542887976134256802131039622187942494768385360286321210570546015745789336138270591966131060962231377266381342772862066016611773286210486707159040 * 1044033701833 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS003G033082P06LogY * q11EdgeS003G033082P06LogH0)) + ((2 : Rat) * (((-q11EdgeS003G033082P06LogY) * q11EdgeS003G033082P06LogP6) / ((1 : Rat) - (q11EdgeS003G033082P06LogY ^ 2))))) + ((q11EdgeS003G033082P06LogUp - q11EdgeS003G033082P06LogDown) / q11EdgeS003G033082P06LogDown)) = N3.frac (-18263596974449268916003104571006186183764592211728009858413640097787661440550026090837544466015628832213507422929962365437486080556895247552182108331791751863067) (352753861417918480542887976134256802131039622187942494768385360286321210570546015745789336138270591966131060962231377266381342772862066016611773286210486707159040) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (1 : Int) * (693147180559945309418 : Int) * (500000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS003G033082P06LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (352753861417918480542887976134256802131039622187942494768385360286321210570546015745789336138270591966131060962231377266381342772862066016611773286210486707159040 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (33641229764739845327652738202500992024520837992471932865942512539512749726347543310717519391848620602238756271575105406416067387853819467221429184552239104000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-18263596974449268916003104571006186183764592211728009858413640097787661440550026090837544466015628832213507422929962365437486080556895247552182108331791751863067 : Int) * 500000000000000000000 + (346573590279972654709 : Int) * 352753861417918480542887976134256802131039622187942494768385360286321210570546015745789336138270591966131060962231377266381342772862066016611773286210486707159040) * (33641229764739845327652738202500992024520837992471932865942512539512749726347543310717519391848620602238756271575105406416067387853819467221429184552239104000000000000000000000 : Int) = (21576571226026019804214021772332099726199315734371752111482878105147768502273147116608872590664084617674792179425629158125698072643091042420260367289615832935381416265844784597 : Int) * 352753861417918480542887976134256802131039622187942494768385360286321210570546015745789336138270591966131060962231377266381342772862066016611773286210486707159040 * 500000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS003G033082P06LogY * q11EdgeS003G033082P06LogH0)) + ((2 : Rat) * (((-q11EdgeS003G033082P06LogY) * q11EdgeS003G033082P06LogP6) / ((1 : Rat) - (q11EdgeS003G033082P06LogY ^ 2))))) + ((q11EdgeS003G033082P06LogUp - q11EdgeS003G033082P06LogDown) / q11EdgeS003G033082P06LogDown)) + ((q11EdgeS003G033082P06LogK : Rat) * L2.hi)) = N3.frac (21576571226026019804214021772332099726199315734371752111482878105147768502273147116608872590664084617674792179425629158125698072643091042420260367289615832935381416265844784597) (33641229764739845327652738202500992024520837992471932865942512539512749726347543310717519391848620602238756271575105406416067387853819467221429184552239104000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (33641229764739845327652738202500992024520837992471932865942512539512749726347543310717519391848620602238756271575105406416067387853819467221429184552239104000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (705196900244 : Int) * 33641229764739845327652738202500992024520837992471932865942512539512749726347543310717519391848620602238756271575105406416067387853819467221429184552239104000000000000000000000 ≤ (21576571225993797443892242420724377619750102062526254610624576643880018411095469974092367609669023169860426638402295809583157538977079935938353450309904267372608496297601139243 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 26515896676869976286919129708878093433862273430526289377898434487182531991499640048358612511129626398961037488064734443403742238313379621673147443261553103343097933062962413568 rfl
  have hInt115 : (21576571225993797443892242420724377619750102062526254610624576643880018411095469974092367609669023169860426638402295809583157538977079935938353450309904267372608496297601139243 : Int) * 1099511627776 < ((705196900244 : Int)+1) * 33641229764739845327652738202500992024520837992471932865942512539512749726347543310717519391848620602238756271575105406416067387853819467221429184552239104000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7125333087869869040733608493622898590658564561945643488044078052330217734847903262358906880718994203277718783510370963012325149540439845548281741290686000656902066937037586431 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS003G033082P06LogY * q11EdgeS003G033082P06LogH0)) - ((2 : Rat) * (((-q11EdgeS003G033082P06LogY) * q11EdgeS003G033082P06LogP6) / ((1 : Rat) - (q11EdgeS003G033082P06LogY ^ 2))))) + ((q11EdgeS003G033082P06LogK : Rat) * L2.lo))) = N3.frac (705196900244) 1099511627776 := root129_rdn_cert (705196900244 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (33641229764739845327652738202500992024520837992471932865942512539512749726347543310717519391848620602238756271575105406416067387853819467221429184552239104000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((705196900246 : Int)-1) * 33641229764739845327652738202500992024520837992471932865942512539512749726347543310717519391848620602238756271575105406416067387853819467221429184552239104000000000000000000000 < (21576571226026019804214021772332099726199315734371752111482878105147768502273147116608872590664084617674792179425629158125698072643091042420260367289615832935381416265844784597 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 28303526760314540990178767379811573215418294583305353312979241271609994068062825337933049822797339283970436069963128390563275263275899135328075277607112741879242664007562166271 rfl
  have hInt119 : (21576571226026019804214021772332099726199315734371752111482878105147768502273147116608872590664084617674792179425629158125698072643091042420260367289615832935381416265844784597 : Int) * 1099511627776 ≤ (705196900246 : Int) * 33641229764739845327652738202500992024520837992471932865942512539512749726347543310717519391848620602238756271575105406416067387853819467221429184552239104000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5337703004425304337473970822689418809102543409166579552963271267902755658284717972784469569051281318268320201611977015852792124577920331893353906945126362120757335992437833728 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS003G033082P06LogY * q11EdgeS003G033082P06LogH0)) + ((2 : Rat) * (((-q11EdgeS003G033082P06LogY) * q11EdgeS003G033082P06LogP6) / ((1 : Rat) - (q11EdgeS003G033082P06LogY ^ 2))))) + ((q11EdgeS003G033082P06LogUp - q11EdgeS003G033082P06LogDown) / q11EdgeS003G033082P06LogDown)) + ((q11EdgeS003G033082P06LogK : Rat) * L2.hi))) = N3.frac (705196900246) 1099511627776 := root129_rup_cert (705196900246 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS003G033082P06LogPositive.lo = N3.frac (176299225061) (274877906944) := rfl
  have hBridge122 : q11EdgeS003G033082P06LogPositive.hi = N3.frac (352598450123) (549755813888) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (705196900244 : Int) * 274877906944 = (176299225061 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS003G033082P06LogY * q11EdgeS003G033082P06LogH0)) - ((2 : Rat) * (((-q11EdgeS003G033082P06LogY) * q11EdgeS003G033082P06LogP6) / ((1 : Rat) - (q11EdgeS003G033082P06LogY ^ 2))))) + ((q11EdgeS003G033082P06LogK : Rat) * L2.lo))) = q11EdgeS003G033082P06LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (705196900246 : Int) * 549755813888 = (352598450123 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS003G033082P06LogY * q11EdgeS003G033082P06LogH0)) + ((2 : Rat) * (((-q11EdgeS003G033082P06LogY) * q11EdgeS003G033082P06LogP6) / ((1 : Rat) - (q11EdgeS003G033082P06LogY ^ 2))))) + ((q11EdgeS003G033082P06LogUp - q11EdgeS003G033082P06LogDown) / q11EdgeS003G033082P06LogDown)) + ((q11EdgeS003G033082P06LogK : Rat) * L2.hi))) = q11EdgeS003G033082P06LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS003G033082P06LogValue : QI := ⟨((176299225061 : Rat) / 274877906944), ((352598450123 : Rat) / 549755813888)⟩
theorem q11EdgeS003G033082P06LogValue_exact : logI q11EdgeS003G033082P06LogArgument = q11EdgeS003G033082P06LogValue := by
  refine q11LogI082_exact q11EdgeS003G033082P06LogArgument q11EdgeS003G033082P06LogK q11EdgeS003G033082P06LogPositive q11EdgeS003G033082P06LogValue q11EdgeS003G033082P06LogK_exact q11EdgeS003G033082P06LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G033082P06LogArgument = N3.frac (3230917793934254013063263111615487646290721) (1701301249461360788202647913398418025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (1701301249461360788202647913398418025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1701301249461360788202647913398418024999999 rfl
  have hInt7 : (0 : Int) * 1701301249461360788202647913398418025000000 < (3230917793934254013063263111615487646290721 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3230917793934254013063263111615487646290720 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS003G033082P06LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS003G033082P06LogPositive.lo = N3.frac (176299225061) (274877906944) := rfl
  have hBridge10 : q11EdgeS003G033082P06LogPositive.hi = N3.frac (352598450123) (549755813888) := rfl
  have hBridge11 : q11EdgeS003G033082P06LogValue.lo = N3.frac (176299225061) (274877906944) := rfl
  have hBridge12 : q11EdgeS003G033082P06LogValue.hi = N3.frac (352598450123) (549755813888) := rfl
  have hInt13 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (176299225061 : Int) * 274877906944 = (176299225061 : Int) * 274877906944 := rfl
  have hBridge16 : q11EdgeS003G033082P06LogPositive.lo = q11EdgeS003G033082P06LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (352598450123 : Int) * 549755813888 = (352598450123 : Int) * 549755813888 := rfl
  have hBridge20 : q11EdgeS003G033082P06LogPositive.hi = q11EdgeS003G033082P06LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS003G033082P06AtanMagnitude : Rat := ((1695498831348746508561 : Rat) / 596826194825000000000)
def q11EdgeS003G033082P06AtanReduced : Rat := ((596826194825000000000 : Rat) / 1695498831348746508561)
def q11EdgeS003G033082P06AtanRatio : Rat := ((691805947951253491439 : Rat) / 7378821520219986034244)
def q11EdgeS003G033082P06AtanDown : Rat := ((103085388615 : Rat) / 1099511627776)
def q11EdgeS003G033082P06AtanUp : Rat := ((12885673577 : Rat) / 137438953472)
def q11EdgeS003G033082P06AtanIndex : Nat := 1
theorem q11EdgeS003G033082P06AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS003G033082P06AtanArgument = q11EdgeS003G033082P06AtanMagnitude := by
  have hBridge1 : q11EdgeS003G033082P06AtanArgument = N3.frac (1695498831348746508561) (596826194825000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (596826194825000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 596826194824999999999 rfl
  have hInt5 : (0 : Int) * 596826194825000000000 ≤ (1695498831348746508561 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1695498831348746508561 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS003G033082P06AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS003G033082P06AtanMagnitude = N3.frac (1695498831348746508561) (596826194825000000000) := rfl
  have hInt8 : (596826194825000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (596826194825000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1695498831348746508561 : Int) * 596826194825000000000 = (1695498831348746508561 : Int) * 596826194825000000000 := rfl
  have hBridge11 : q11EdgeS003G033082P06AtanArgument = q11EdgeS003G033082P06AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS003G033082P06AtanReduced_exact : q11AtanPArg082 q11EdgeS003G033082P06AtanMagnitude = q11EdgeS003G033082P06AtanReduced := by
  have hBridge1 : q11EdgeS003G033082P06AtanMagnitude = N3.frac (1695498831348746508561) (596826194825000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (596826194825000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 596826194824999999999 rfl
  have hInt5 : (1 : Int) * 596826194825000000000 < (1695498831348746508561 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1098672636523746508560 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS003G033082P06AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (596826194825000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (1695498831348746508561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1695498831348746508561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 596826194825000000000 * (1695498831348746508561 : Int) = (596826194825000000000 : Int) * 1 * (1695498831348746508561 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS003G033082P06AtanMagnitude) = N3.frac (596826194825000000000) (1695498831348746508561) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS003G033082P06AtanReduced = N3.frac (596826194825000000000) (1695498831348746508561) := rfl
  have hInt14 : (1695498831348746508561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1695498831348746508561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (596826194825000000000 : Int) * 1695498831348746508561 = (596826194825000000000 : Int) * 1695498831348746508561 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS003G033082P06AtanMagnitude) = q11EdgeS003G033082P06AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS003G033082P06AtanIndex_exact : atIdx q11EdgeS003G033082P06AtanReduced = q11EdgeS003G033082P06AtanIndex := by
  have hBridge1 : q11EdgeS003G033082P06AtanReduced = N3.frac (596826194825000000000) (1695498831348746508561) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt11 : 0 < (1695498831348746508561 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1695498831348746508560 rfl
  have hInt12 : (1 : Int) * 1695498831348746508561 ≤ (596826194825000000000 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3079110727251253491439 rfl
  have hBridge13 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS003G033082P06AtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt10 hInt11 hInt12
  have hBridge14 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge15 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3 : Int) * 1 * (8 : Int) = (3 : Int) * 1 * (8 : Int) := rfl
  have hBridge21 : ((3 : Rat) / (8 : Rat)) = N3.frac (3) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge14 hBridge15).trans (N3.div hInt16 hInt19 hInt17 hInt18 hInt20)
  have hInt22 : 0 < (1695498831348746508561 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1695498831348746508560 rfl
  have hInt23 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt24 : (596826194825000000000 : Int) * 8 < (3 : Int) * 1695498831348746508561 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 311886935446239525682 rfl
  have hBridge25 : q11EdgeS003G033082P06AtanReduced < ((3 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge21] using N3.lt hInt22 hInt23 hInt24
  simp only [atIdx, if_neg (not_lt_of_ge hBridge13), if_pos hBridge25, q11EdgeS003G033082P06AtanIndex]
theorem q11EdgeS003G033082P06AtanRatio_exact : (q11EdgeS003G033082P06AtanReduced - (q11EdgeS003G033082P06AtanIndex : Rat) / 4) / (1 + q11EdgeS003G033082P06AtanReduced * ((q11EdgeS003G033082P06AtanIndex : Rat) / 4)) = q11EdgeS003G033082P06AtanRatio := by
  have hBridge1 : q11EdgeS003G033082P06AtanReduced = N3.frac (596826194825000000000) (1695498831348746508561) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (q11EdgeS003G033082P06AtanIndex : Rat) = (1 : Rat) := by simp only [q11EdgeS003G033082P06AtanIndex, Nat.cast_one]
  have hBridge4 : (q11EdgeS003G033082P06AtanIndex : Rat) = N3.frac (1) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) * 1 * (4 : Int) = (1 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS003G033082P06AtanIndex : Rat) / (4 : Rat)) = N3.frac (1) (4) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (1695498831348746508561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (6781995325394986034244 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((596826194825000000000 : Int) * 4 - (1 : Int) * 1695498831348746508561) * (6781995325394986034244 : Int) = (691805947951253491439 : Int) * 1695498831348746508561 * 4 := rfl
  have hBridge16 : (q11EdgeS003G033082P06AtanReduced - ((q11EdgeS003G033082P06AtanIndex : Rat) / (4 : Rat))) = N3.frac (691805947951253491439) (6781995325394986034244) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (1695498831348746508561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1695498831348746508561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (596826194825000000000 : Int) * (1 : Int) * (1695498831348746508561 : Int) = (149206548706250000000 : Int) * 1695498831348746508561 * 4 := rfl
  have hBridge22 : (q11EdgeS003G033082P06AtanReduced * ((q11EdgeS003G033082P06AtanIndex : Rat) / (4 : Rat))) = N3.frac (149206548706250000000) (1695498831348746508561) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1695498831348746508561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1695498831348746508561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1695498831348746508561 + (149206548706250000000 : Int) * 1) * (1695498831348746508561 : Int) = (1844705380054996508561 : Int) * 1 * 1695498831348746508561 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS003G033082P06AtanReduced * ((q11EdgeS003G033082P06AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1844705380054996508561) (1695498831348746508561) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (6781995325394986034244 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1695498831348746508561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (7378821520219986034244 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1844705380054996508561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (691805947951253491439 : Int) * 1695498831348746508561 * (7378821520219986034244 : Int) = (691805947951253491439 : Int) * 6781995325394986034244 * (1844705380054996508561 : Int) := rfl
  have hBridge33 : ((q11EdgeS003G033082P06AtanReduced - ((q11EdgeS003G033082P06AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS003G033082P06AtanReduced * ((q11EdgeS003G033082P06AtanIndex : Rat) / (4 : Rat))))) = N3.frac (691805947951253491439) (7378821520219986034244) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS003G033082P06AtanRatio = N3.frac (691805947951253491439) (7378821520219986034244) := rfl
  have hInt35 : (7378821520219986034244 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (7378821520219986034244 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (691805947951253491439 : Int) * 7378821520219986034244 = (691805947951253491439 : Int) * 7378821520219986034244 := rfl
  have hBridge38 : ((q11EdgeS003G033082P06AtanReduced - ((q11EdgeS003G033082P06AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS003G033082P06AtanReduced * ((q11EdgeS003G033082P06AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS003G033082P06AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS003G033082P06AtanDown_exact : rdn q11EdgeS003G033082P06AtanRatio = q11EdgeS003G033082P06AtanDown := by
  have hBridge1 : q11EdgeS003G033082P06AtanRatio = N3.frac (691805947951253491439) (7378821520219986034244) := rfl
  have hInt2 : 0 < (7378821520219986034244 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (103085388615 : Int) * 7378821520219986034244 ≤ (691805947951253491439 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4399118041782732877604 rfl
  have hInt4 : (691805947951253491439 : Int) * 1099511627776 < ((103085388615 : Int)+1) * 7378821520219986034244 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2979703478437253156639 rfl
  have hBridge5 : (rdn q11EdgeS003G033082P06AtanRatio) = N3.frac (103085388615) 1099511627776 := root129_rdn_cert (103085388615 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS003G033082P06AtanDown = N3.frac (103085388615) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (103085388615 : Int) * 1099511627776 = (103085388615 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS003G033082P06AtanRatio) = q11EdgeS003G033082P06AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS003G033082P06AtanUp_exact : rup q11EdgeS003G033082P06AtanRatio = q11EdgeS003G033082P06AtanUp := by
  have hBridge1 : q11EdgeS003G033082P06AtanRatio = N3.frac (691805947951253491439) (7378821520219986034244) := rfl
  have hInt2 : 0 < (7378821520219986034244 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((103085388616 : Int)-1) * 7378821520219986034244 < (691805947951253491439 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4399118041782732877603 rfl
  have hInt4 : (691805947951253491439 : Int) * 1099511627776 ≤ (103085388616 : Int) * 7378821520219986034244 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2979703478437253156640 rfl
  have hBridge5 : (rup q11EdgeS003G033082P06AtanRatio) = N3.frac (103085388616) 1099511627776 := root129_rup_cert (103085388616 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS003G033082P06AtanUp = N3.frac (12885673577) (137438953472) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (103085388616 : Int) * 137438953472 = (12885673577 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS003G033082P06AtanRatio) = q11EdgeS003G033082P06AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS003G033082P06AtanH0 : Rat := ((18023064093608114564124090163213294280232881394174103771899403395108729226436703133869444248576048663811682903237649270107 : Rat) / (7 * 2 ^ 400))
def q11EdgeS003G033082P06AtanH1 : Rat := ((14873543605341868860525888824386838970604756106092905842736652548042206376937446219748247707971487 : Rat) / (21 * 2 ^ 320))
def q11EdgeS003G033082P06AtanH2 : Rat := ((12290802589268458357625921082597493948769916515353017384329821539786784807 : Rat) / (35 * 2 ^ 240))
def q11EdgeS003G033082P06AtanH3 : Rat := ((1451581567827992152277103811614963838379412521301 : Rat) / (7 * 2 ^ 160))
def q11EdgeS003G033082P06AtanH4 : Rat := ((1200231330877070070654901 : Rat) / (9 * 2 ^ 80))
def q11EdgeS003G033082P06AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS003G033082P06AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS003G033082P06AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS003G033082P06AtanP1 : Rat := ((10626597345905571618225 : Rat) / (1 * 2 ^ 80))
def q11EdgeS003G033082P06AtanP2 : Rat := ((112924571152007338933694337180984645152150625 : Rat) / (1 * 2 ^ 160))
def q11EdgeS003G033082P06AtanP3 : Rat := ((1200003948091446065968798812904247841558114002474401067820195140625 : Rat) / (1 * 2 ^ 240))
def q11EdgeS003G033082P06AtanP4 : Rat := ((12751958769864768098984292032287107095684593651758038520363025647871128727456062687890625 : Rat) / (1 * 2 ^ 320))
def q11EdgeS003G033082P06AtanP5 : Rat := ((135509931218942222628472093318818388855266773377618804110321545844871271187737661431271750951250781393056640625 : Rat) / (1 * 2 ^ 400))
def q11EdgeS003G033082P06AtanP6 : Rat := ((1440009475435057984391616423586791416052531062481871903462462635606777995966211631388353700471156707109284451894150162454863525390625 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS003G033082P06AtanH6_exact : hsum (-q11EdgeS003G033082P06AtanDown ^ 2) 6 0 = q11EdgeS003G033082P06AtanH6 := by
  have hBridge1 : q11EdgeS003G033082P06AtanDown = N3.frac (103085388615) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (103085388615 : Int) * (103085388615 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (10626597345905571618225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G033082P06AtanDown * q11EdgeS003G033082P06AtanDown) = N3.frac (10626597345905571618225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G033082P06AtanDown ^ 2) = (q11EdgeS003G033082P06AtanDown * q11EdgeS003G033082P06AtanDown) := pow_two q11EdgeS003G033082P06AtanDown
  have hBridge8 : (q11EdgeS003G033082P06AtanDown ^ 2) = N3.frac (10626597345905571618225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G033082P06AtanDown ^ 2)) = N3.frac (-10626597345905571618225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (10626597345905571618225) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G033082P06AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS003G033082P06AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS003G033082P06AtanH5_exact : hsum (-q11EdgeS003G033082P06AtanDown ^ 2) 5 1 = q11EdgeS003G033082P06AtanH5 := by
  have hBridge1 : q11EdgeS003G033082P06AtanDown = N3.frac (103085388615) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (103085388615 : Int) * (103085388615 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (10626597345905571618225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G033082P06AtanDown * q11EdgeS003G033082P06AtanDown) = N3.frac (10626597345905571618225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G033082P06AtanDown ^ 2) = (q11EdgeS003G033082P06AtanDown * q11EdgeS003G033082P06AtanDown) := pow_two q11EdgeS003G033082P06AtanDown
  have hBridge8 : (q11EdgeS003G033082P06AtanDown ^ 2) = N3.frac (10626597345905571618225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G033082P06AtanDown ^ 2)) = N3.frac (-10626597345905571618225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (10626597345905571618225) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G033082P06AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G033082P06AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-10626597345905571618225 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS003G033082P06AtanDown ^ 2)) * q11EdgeS003G033082P06AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS003G033082P06AtanDown ^ 2)) * q11EdgeS003G033082P06AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS003G033082P06AtanDown ^ 2)) * q11EdgeS003G033082P06AtanH6)) = q11EdgeS003G033082P06AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G033082P06AtanDown ^ 2) 5 0 q11EdgeS003G033082P06AtanH6 q11EdgeS003G033082P06AtanH5 q11EdgeS003G033082P06AtanH6_exact hBridge33
private theorem root158SharedFracBridge_ea0d0e35df548414 : q11EdgeS003G033082P06AtanH4 = N3.frac (1200231330877070070654901) (((9 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS003G033082P06AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G033082P06AtanH4_exact : hsum (-q11EdgeS003G033082P06AtanDown ^ 2) 4 2 = q11EdgeS003G033082P06AtanH4 := by
  have hBridge1 : q11EdgeS003G033082P06AtanDown = N3.frac (103085388615) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (103085388615 : Int) * (103085388615 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (10626597345905571618225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G033082P06AtanDown * q11EdgeS003G033082P06AtanDown) = N3.frac (10626597345905571618225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G033082P06AtanDown ^ 2) = (q11EdgeS003G033082P06AtanDown * q11EdgeS003G033082P06AtanDown) := pow_two q11EdgeS003G033082P06AtanDown
  have hBridge8 : (q11EdgeS003G033082P06AtanDown ^ 2) = N3.frac (10626597345905571618225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G033082P06AtanDown ^ 2)) = N3.frac (-10626597345905571618225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (10626597345905571618225) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G033082P06AtanH4 = N3.frac (1200231330877070070654901) (((9 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_ea0d0e35df548414
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G033082P06AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt23 : (-10626597345905571618225 : Int) * (1 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (-966054304173233783475 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS003G033082P06AtanDown ^ 2)) * q11EdgeS003G033082P06AtanH5) = N3.frac (-966054304173233783475) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt27 : (((9 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt28 : ((1 : Int) * ((1 * 2 ^ 80 : Nat) : Int) + (-966054304173233783475 : Int) * 9) * (((9 * 2 ^ 80 : Nat) : Int) : Int) = (1200231330877070070654901 : Int) * 9 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS003G033082P06AtanDown ^ 2)) * q11EdgeS003G033082P06AtanH5)) = N3.frac (1200231330877070070654901) (((9 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((9 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt31 : (((9 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt32 : (1200231330877070070654901 : Int) * ((9 * 2 ^ 80 : Nat) : Int) = (1200231330877070070654901 : Int) * ((9 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS003G033082P06AtanDown ^ 2)) * q11EdgeS003G033082P06AtanH5)) = q11EdgeS003G033082P06AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G033082P06AtanDown ^ 2) 4 1 q11EdgeS003G033082P06AtanH5 q11EdgeS003G033082P06AtanH4 q11EdgeS003G033082P06AtanH5_exact hBridge33
private theorem root158SharedFracBridge_51f2cebfdb2fbe66 : q11EdgeS003G033082P06AtanH3 = N3.frac (1451581567827992152277103811614963838379412521301) (((7 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS003G033082P06AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G033082P06AtanH3_exact : hsum (-q11EdgeS003G033082P06AtanDown ^ 2) 3 3 = q11EdgeS003G033082P06AtanH3 := by
  have hBridge1 : q11EdgeS003G033082P06AtanDown = N3.frac (103085388615) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (103085388615 : Int) * (103085388615 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (10626597345905571618225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G033082P06AtanDown * q11EdgeS003G033082P06AtanDown) = N3.frac (10626597345905571618225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G033082P06AtanDown ^ 2) = (q11EdgeS003G033082P06AtanDown * q11EdgeS003G033082P06AtanDown) := pow_two q11EdgeS003G033082P06AtanDown
  have hBridge8 : (q11EdgeS003G033082P06AtanDown ^ 2) = N3.frac (10626597345905571618225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G033082P06AtanDown ^ 2)) = N3.frac (-10626597345905571618225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (10626597345905571618225) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G033082P06AtanH3 = N3.frac (1451581567827992152277103811614963838379412521301) (((7 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_51f2cebfdb2fbe66
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G033082P06AtanH4 = N3.frac (1200231330877070070654901) (((9 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_ea0d0e35df548414
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((9 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt22 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt23 : (-10626597345905571618225 : Int) * (1200231330877070070654901 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (-1417152786130109418083003014474168753788574525 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((9 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G033082P06AtanDown ^ 2)) * q11EdgeS003G033082P06AtanH4) = N3.frac (-1417152786130109418083003014474168753788574525) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt27 : (((7 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 7 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6)
  have hInt28 : ((1 : Int) * ((1 * 2 ^ 160 : Nat) : Int) + (-1417152786130109418083003014474168753788574525 : Int) * 7) * (((7 * 2 ^ 160 : Nat) : Int) : Int) = (1451581567827992152277103811614963838379412521301 : Int) * 7 * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS003G033082P06AtanDown ^ 2)) * q11EdgeS003G033082P06AtanH4)) = N3.frac (1451581567827992152277103811614963838379412521301) (((7 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((7 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 7 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6)
  have hInt31 : (((7 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 7 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6)
  have hInt32 : (1451581567827992152277103811614963838379412521301 : Int) * ((7 * 2 ^ 160 : Nat) : Int) = (1451581567827992152277103811614963838379412521301 : Int) * ((7 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS003G033082P06AtanDown ^ 2)) * q11EdgeS003G033082P06AtanH4)) = q11EdgeS003G033082P06AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G033082P06AtanDown ^ 2) 3 2 q11EdgeS003G033082P06AtanH4 q11EdgeS003G033082P06AtanH3 q11EdgeS003G033082P06AtanH4_exact hBridge33
private theorem root158SharedFracBridge_edfe95b92dc81602 : q11EdgeS003G033082P06AtanH2 = N3.frac (12290802589268458357625921082597493948769916515353017384329821539786784807) (((35 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS003G033082P06AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G033082P06AtanH2_exact : hsum (-q11EdgeS003G033082P06AtanDown ^ 2) 2 4 = q11EdgeS003G033082P06AtanH2 := by
  have hBridge1 : q11EdgeS003G033082P06AtanDown = N3.frac (103085388615) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (103085388615 : Int) * (103085388615 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (10626597345905571618225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G033082P06AtanDown * q11EdgeS003G033082P06AtanDown) = N3.frac (10626597345905571618225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G033082P06AtanDown ^ 2) = (q11EdgeS003G033082P06AtanDown * q11EdgeS003G033082P06AtanDown) := pow_two q11EdgeS003G033082P06AtanDown
  have hBridge8 : (q11EdgeS003G033082P06AtanDown ^ 2) = N3.frac (10626597345905571618225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G033082P06AtanDown ^ 2)) = N3.frac (-10626597345905571618225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (10626597345905571618225) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G033082P06AtanH2 = N3.frac (12290802589268458357625921082597493948769916515353017384329821539786784807) (((35 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_edfe95b92dc81602
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G033082P06AtanH3 = N3.frac (1451581567827992152277103811614963838379412521301) (((7 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_51f2cebfdb2fbe66
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((7 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 7 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6)
  have hInt22 : (((7 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 7 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6)
  have hInt23 : (-10626597345905571618225 : Int) * (1451581567827992152277103811614963838379412521301 : Int) * (((7 * 2 ^ 240 : Nat) : Int) : Int) = (-15425372836046389891432284520587132404494152555263064504284373852310725 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((7 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G033082P06AtanDown ^ 2)) * q11EdgeS003G033082P06AtanH3) = N3.frac (-15425372836046389891432284520587132404494152555263064504284373852310725) (((7 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((7 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 7 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6)
  have hInt27 : (((35 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 35 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 34)
  have hInt28 : ((1 : Int) * ((7 * 2 ^ 240 : Nat) : Int) + (-15425372836046389891432284520587132404494152555263064504284373852310725 : Int) * 5) * (((35 * 2 ^ 240 : Nat) : Int) : Int) = (12290802589268458357625921082597493948769916515353017384329821539786784807 : Int) * 5 * ((7 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS003G033082P06AtanDown ^ 2)) * q11EdgeS003G033082P06AtanH3)) = N3.frac (12290802589268458357625921082597493948769916515353017384329821539786784807) (((35 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((35 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 35 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 34)
  have hInt31 : (((35 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 35 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 34)
  have hInt32 : (12290802589268458357625921082597493948769916515353017384329821539786784807 : Int) * ((35 * 2 ^ 240 : Nat) : Int) = (12290802589268458357625921082597493948769916515353017384329821539786784807 : Int) * ((35 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS003G033082P06AtanDown ^ 2)) * q11EdgeS003G033082P06AtanH3)) = q11EdgeS003G033082P06AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G033082P06AtanDown ^ 2) 2 3 q11EdgeS003G033082P06AtanH3 q11EdgeS003G033082P06AtanH2 q11EdgeS003G033082P06AtanH3_exact hBridge33
private theorem root158SharedFracBridge_3ab13f66e5cda930 : q11EdgeS003G033082P06AtanH1 = N3.frac (14873543605341868860525888824386838970604756106092905842736652548042206376937446219748247707971487) (((21 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS003G033082P06AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G033082P06AtanH1_exact : hsum (-q11EdgeS003G033082P06AtanDown ^ 2) 1 5 = q11EdgeS003G033082P06AtanH1 := by
  have hBridge1 : q11EdgeS003G033082P06AtanDown = N3.frac (103085388615) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (103085388615 : Int) * (103085388615 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (10626597345905571618225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G033082P06AtanDown * q11EdgeS003G033082P06AtanDown) = N3.frac (10626597345905571618225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G033082P06AtanDown ^ 2) = (q11EdgeS003G033082P06AtanDown * q11EdgeS003G033082P06AtanDown) := pow_two q11EdgeS003G033082P06AtanDown
  have hBridge8 : (q11EdgeS003G033082P06AtanDown ^ 2) = N3.frac (10626597345905571618225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G033082P06AtanDown ^ 2)) = N3.frac (-10626597345905571618225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (10626597345905571618225) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G033082P06AtanH1 = N3.frac (14873543605341868860525888824386838970604756106092905842736652548042206376937446219748247707971487) (((21 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_3ab13f66e5cda930
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G033082P06AtanH2 = N3.frac (12290802589268458357625921082597493948769916515353017384329821539786784807) (((35 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_edfe95b92dc81602
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((35 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 35 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 34)
  have hInt22 : (((7 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 7 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6)
  have hInt23 : (-10626597345905571618225 : Int) * (12290802589268458357625921082597493948769916515353017384329821539786784807 : Int) * (((7 * 2 ^ 320 : Nat) : Int) : Int) = (-26121882034833905413087706266675277204725183467887848964212902237777234509012543470828966861515 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((35 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G033082P06AtanDown ^ 2)) * q11EdgeS003G033082P06AtanH2) = N3.frac (-26121882034833905413087706266675277204725183467887848964212902237777234509012543470828966861515) (((7 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((7 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 7 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6)
  have hInt27 : (((21 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 21 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 20)
  have hInt28 : ((1 : Int) * ((7 * 2 ^ 320 : Nat) : Int) + (-26121882034833905413087706266675277204725183467887848964212902237777234509012543470828966861515 : Int) * 3) * (((21 * 2 ^ 320 : Nat) : Int) : Int) = (14873543605341868860525888824386838970604756106092905842736652548042206376937446219748247707971487 : Int) * 3 * ((7 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS003G033082P06AtanDown ^ 2)) * q11EdgeS003G033082P06AtanH2)) = N3.frac (14873543605341868860525888824386838970604756106092905842736652548042206376937446219748247707971487) (((21 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((21 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 21 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 20)
  have hInt31 : (((21 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 21 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 20)
  have hInt32 : (14873543605341868860525888824386838970604756106092905842736652548042206376937446219748247707971487 : Int) * ((21 * 2 ^ 320 : Nat) : Int) = (14873543605341868860525888824386838970604756106092905842736652548042206376937446219748247707971487 : Int) * ((21 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS003G033082P06AtanDown ^ 2)) * q11EdgeS003G033082P06AtanH2)) = q11EdgeS003G033082P06AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G033082P06AtanDown ^ 2) 1 4 q11EdgeS003G033082P06AtanH2 q11EdgeS003G033082P06AtanH1 q11EdgeS003G033082P06AtanH2_exact hBridge33
private theorem root158SharedFracBridge_28027f6465909cf2 : q11EdgeS003G033082P06AtanH0 = N3.frac (18023064093608114564124090163213294280232881394174103771899403395108729226436703133869444248576048663811682903237649270107) (((7 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS003G033082P06AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G033082P06AtanH0_exact : hsum (-q11EdgeS003G033082P06AtanDown ^ 2) 0 6 = q11EdgeS003G033082P06AtanH0 := by
  have hBridge1 : q11EdgeS003G033082P06AtanDown = N3.frac (103085388615) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (103085388615 : Int) * (103085388615 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (10626597345905571618225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G033082P06AtanDown * q11EdgeS003G033082P06AtanDown) = N3.frac (10626597345905571618225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G033082P06AtanDown ^ 2) = (q11EdgeS003G033082P06AtanDown * q11EdgeS003G033082P06AtanDown) := pow_two q11EdgeS003G033082P06AtanDown
  have hBridge8 : (q11EdgeS003G033082P06AtanDown ^ 2) = N3.frac (10626597345905571618225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G033082P06AtanDown ^ 2)) = N3.frac (-10626597345905571618225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (10626597345905571618225) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G033082P06AtanH0 = N3.frac (18023064093608114564124090163213294280232881394174103771899403395108729226436703133869444248576048663811682903237649270107) (((7 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_28027f6465909cf2
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G033082P06AtanH1 = N3.frac (14873543605341868860525888824386838970604756106092905842736652548042206376937446219748247707971487) (((21 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_3ab13f66e5cda930
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((21 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 21 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 20)
  have hInt22 : (((7 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 7 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6)
  have hInt23 : (-10626597345905571618225 : Int) * (14873543605341868860525888824386838970604756106092905842736652548042206376937446219748247707971487 : Int) * (((7 * 2 ^ 400 : Nat) : Int) : Int) = (-52685053000245563467344040807788840075059155630460817915212100675804127681185228538073224384916156239639300571583183525 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((21 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G033082P06AtanDown ^ 2)) * q11EdgeS003G033082P06AtanH1) = N3.frac (-52685053000245563467344040807788840075059155630460817915212100675804127681185228538073224384916156239639300571583183525) (((7 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((7 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 7 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6)
  have hInt27 : (((7 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 7 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6)
  have hInt28 : ((1 : Int) * ((7 * 2 ^ 400 : Nat) : Int) + (-52685053000245563467344040807788840075059155630460817915212100675804127681185228538073224384916156239639300571583183525 : Int) * 1) * (((7 * 2 ^ 400 : Nat) : Int) : Int) = (18023064093608114564124090163213294280232881394174103771899403395108729226436703133869444248576048663811682903237649270107 : Int) * 1 * ((7 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS003G033082P06AtanDown ^ 2)) * q11EdgeS003G033082P06AtanH1)) = N3.frac (18023064093608114564124090163213294280232881394174103771899403395108729226436703133869444248576048663811682903237649270107) (((7 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((7 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 7 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6)
  have hInt31 : (((7 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 7 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6)
  have hInt32 : (18023064093608114564124090163213294280232881394174103771899403395108729226436703133869444248576048663811682903237649270107 : Int) * ((7 * 2 ^ 400 : Nat) : Int) = (18023064093608114564124090163213294280232881394174103771899403395108729226436703133869444248576048663811682903237649270107 : Int) * ((7 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS003G033082P06AtanDown ^ 2)) * q11EdgeS003G033082P06AtanH1)) = q11EdgeS003G033082P06AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G033082P06AtanDown ^ 2) 0 5 q11EdgeS003G033082P06AtanH1 q11EdgeS003G033082P06AtanH0 q11EdgeS003G033082P06AtanH1_exact hBridge33
theorem q11EdgeS003G033082P06AtanP0_exact : (q11EdgeS003G033082P06AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS003G033082P06AtanP0 := by
  have hBridge1 : q11EdgeS003G033082P06AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS003G033082P06AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_a7d2c6f783d30acf : q11EdgeS003G033082P06AtanP1 = N3.frac (10626597345905571618225) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS003G033082P06AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G033082P06AtanP1_exact : (q11EdgeS003G033082P06AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS003G033082P06AtanP1 := by
  have hBridge1 : q11EdgeS003G033082P06AtanP1 = N3.frac (10626597345905571618225) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_a7d2c6f783d30acf
  have hBridge2 : q11EdgeS003G033082P06AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS003G033082P06AtanDown = N3.frac (103085388615) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (103085388615 : Int) * (103085388615 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (10626597345905571618225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G033082P06AtanDown * q11EdgeS003G033082P06AtanDown) = N3.frac (10626597345905571618225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G033082P06AtanDown ^ 2) = (q11EdgeS003G033082P06AtanDown * q11EdgeS003G033082P06AtanDown) := pow_two q11EdgeS003G033082P06AtanDown
  have hBridge10 : (q11EdgeS003G033082P06AtanDown ^ 2) = N3.frac (10626597345905571618225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (10626597345905571618225 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (10626597345905571618225 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G033082P06AtanP0 * (q11EdgeS003G033082P06AtanDown ^ 2)) = N3.frac (10626597345905571618225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (10626597345905571618225 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (10626597345905571618225 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G033082P06AtanP0 * (q11EdgeS003G033082P06AtanDown ^ 2)) = q11EdgeS003G033082P06AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G033082P06AtanDown ^ 2) 0 q11EdgeS003G033082P06AtanP0 q11EdgeS003G033082P06AtanP1 q11EdgeS003G033082P06AtanP0_exact hBridge19
private theorem root158SharedFracBridge_dfb283cceed825f9 : q11EdgeS003G033082P06AtanP2 = N3.frac (112924571152007338933694337180984645152150625) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS003G033082P06AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G033082P06AtanP2_exact : (q11EdgeS003G033082P06AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS003G033082P06AtanP2 := by
  have hBridge1 : q11EdgeS003G033082P06AtanP2 = N3.frac (112924571152007338933694337180984645152150625) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_dfb283cceed825f9
  have hBridge2 : q11EdgeS003G033082P06AtanP1 = N3.frac (10626597345905571618225) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_a7d2c6f783d30acf
  have hBridge3 : q11EdgeS003G033082P06AtanDown = N3.frac (103085388615) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (103085388615 : Int) * (103085388615 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (10626597345905571618225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G033082P06AtanDown * q11EdgeS003G033082P06AtanDown) = N3.frac (10626597345905571618225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G033082P06AtanDown ^ 2) = (q11EdgeS003G033082P06AtanDown * q11EdgeS003G033082P06AtanDown) := pow_two q11EdgeS003G033082P06AtanDown
  have hBridge10 : (q11EdgeS003G033082P06AtanDown ^ 2) = N3.frac (10626597345905571618225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (10626597345905571618225 : Int) * (10626597345905571618225 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (112924571152007338933694337180984645152150625 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G033082P06AtanP1 * (q11EdgeS003G033082P06AtanDown ^ 2)) = N3.frac (112924571152007338933694337180984645152150625) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (112924571152007338933694337180984645152150625 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (112924571152007338933694337180984645152150625 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G033082P06AtanP1 * (q11EdgeS003G033082P06AtanDown ^ 2)) = q11EdgeS003G033082P06AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G033082P06AtanDown ^ 2) 1 q11EdgeS003G033082P06AtanP1 q11EdgeS003G033082P06AtanP2 q11EdgeS003G033082P06AtanP1_exact hBridge19
private theorem root158SharedFracBridge_da212484e913ec88 : q11EdgeS003G033082P06AtanP3 = N3.frac (1200003948091446065968798812904247841558114002474401067820195140625) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS003G033082P06AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G033082P06AtanP3_exact : (q11EdgeS003G033082P06AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS003G033082P06AtanP3 := by
  have hBridge1 : q11EdgeS003G033082P06AtanP3 = N3.frac (1200003948091446065968798812904247841558114002474401067820195140625) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_da212484e913ec88
  have hBridge2 : q11EdgeS003G033082P06AtanP2 = N3.frac (112924571152007338933694337180984645152150625) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_dfb283cceed825f9
  have hBridge3 : q11EdgeS003G033082P06AtanDown = N3.frac (103085388615) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (103085388615 : Int) * (103085388615 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (10626597345905571618225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G033082P06AtanDown * q11EdgeS003G033082P06AtanDown) = N3.frac (10626597345905571618225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G033082P06AtanDown ^ 2) = (q11EdgeS003G033082P06AtanDown * q11EdgeS003G033082P06AtanDown) := pow_two q11EdgeS003G033082P06AtanDown
  have hBridge10 : (q11EdgeS003G033082P06AtanDown ^ 2) = N3.frac (10626597345905571618225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (112924571152007338933694337180984645152150625 : Int) * (10626597345905571618225 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (1200003948091446065968798812904247841558114002474401067820195140625 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G033082P06AtanP2 * (q11EdgeS003G033082P06AtanDown ^ 2)) = N3.frac (1200003948091446065968798812904247841558114002474401067820195140625) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1200003948091446065968798812904247841558114002474401067820195140625 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (1200003948091446065968798812904247841558114002474401067820195140625 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G033082P06AtanP2 * (q11EdgeS003G033082P06AtanDown ^ 2)) = q11EdgeS003G033082P06AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G033082P06AtanDown ^ 2) 2 q11EdgeS003G033082P06AtanP2 q11EdgeS003G033082P06AtanP3 q11EdgeS003G033082P06AtanP2_exact hBridge19
private theorem root158SharedFracBridge_b065151e9f43d058 : q11EdgeS003G033082P06AtanP4 = N3.frac (12751958769864768098984292032287107095684593651758038520363025647871128727456062687890625) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS003G033082P06AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G033082P06AtanP4_exact : (q11EdgeS003G033082P06AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS003G033082P06AtanP4 := by
  have hBridge1 : q11EdgeS003G033082P06AtanP4 = N3.frac (12751958769864768098984292032287107095684593651758038520363025647871128727456062687890625) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_b065151e9f43d058
  have hBridge2 : q11EdgeS003G033082P06AtanP3 = N3.frac (1200003948091446065968798812904247841558114002474401067820195140625) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_da212484e913ec88
  have hBridge3 : q11EdgeS003G033082P06AtanDown = N3.frac (103085388615) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (103085388615 : Int) * (103085388615 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (10626597345905571618225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G033082P06AtanDown * q11EdgeS003G033082P06AtanDown) = N3.frac (10626597345905571618225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G033082P06AtanDown ^ 2) = (q11EdgeS003G033082P06AtanDown * q11EdgeS003G033082P06AtanDown) := pow_two q11EdgeS003G033082P06AtanDown
  have hBridge10 : (q11EdgeS003G033082P06AtanDown ^ 2) = N3.frac (10626597345905571618225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1200003948091446065968798812904247841558114002474401067820195140625 : Int) * (10626597345905571618225 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (12751958769864768098984292032287107095684593651758038520363025647871128727456062687890625 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G033082P06AtanP3 * (q11EdgeS003G033082P06AtanDown ^ 2)) = N3.frac (12751958769864768098984292032287107095684593651758038520363025647871128727456062687890625) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (12751958769864768098984292032287107095684593651758038520363025647871128727456062687890625 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (12751958769864768098984292032287107095684593651758038520363025647871128727456062687890625 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G033082P06AtanP3 * (q11EdgeS003G033082P06AtanDown ^ 2)) = q11EdgeS003G033082P06AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G033082P06AtanDown ^ 2) 3 q11EdgeS003G033082P06AtanP3 q11EdgeS003G033082P06AtanP4 q11EdgeS003G033082P06AtanP3_exact hBridge19
private theorem root158SharedFracBridge_9125f133299441ae : q11EdgeS003G033082P06AtanP5 = N3.frac (135509931218942222628472093318818388855266773377618804110321545844871271187737661431271750951250781393056640625) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS003G033082P06AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G033082P06AtanP5_exact : (q11EdgeS003G033082P06AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS003G033082P06AtanP5 := by
  have hBridge1 : q11EdgeS003G033082P06AtanP5 = N3.frac (135509931218942222628472093318818388855266773377618804110321545844871271187737661431271750951250781393056640625) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_9125f133299441ae
  have hBridge2 : q11EdgeS003G033082P06AtanP4 = N3.frac (12751958769864768098984292032287107095684593651758038520363025647871128727456062687890625) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_b065151e9f43d058
  have hBridge3 : q11EdgeS003G033082P06AtanDown = N3.frac (103085388615) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (103085388615 : Int) * (103085388615 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (10626597345905571618225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G033082P06AtanDown * q11EdgeS003G033082P06AtanDown) = N3.frac (10626597345905571618225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G033082P06AtanDown ^ 2) = (q11EdgeS003G033082P06AtanDown * q11EdgeS003G033082P06AtanDown) := pow_two q11EdgeS003G033082P06AtanDown
  have hBridge10 : (q11EdgeS003G033082P06AtanDown ^ 2) = N3.frac (10626597345905571618225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (12751958769864768098984292032287107095684593651758038520363025647871128727456062687890625 : Int) * (10626597345905571618225 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (135509931218942222628472093318818388855266773377618804110321545844871271187737661431271750951250781393056640625 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G033082P06AtanP4 * (q11EdgeS003G033082P06AtanDown ^ 2)) = N3.frac (135509931218942222628472093318818388855266773377618804110321545844871271187737661431271750951250781393056640625) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (135509931218942222628472093318818388855266773377618804110321545844871271187737661431271750951250781393056640625 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (135509931218942222628472093318818388855266773377618804110321545844871271187737661431271750951250781393056640625 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G033082P06AtanP4 * (q11EdgeS003G033082P06AtanDown ^ 2)) = q11EdgeS003G033082P06AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G033082P06AtanDown ^ 2) 4 q11EdgeS003G033082P06AtanP4 q11EdgeS003G033082P06AtanP5 q11EdgeS003G033082P06AtanP4_exact hBridge19
private theorem root158SharedFracBridge_107810ce816bfd26 : q11EdgeS003G033082P06AtanP6 = N3.frac (1440009475435057984391616423586791416052531062481871903462462635606777995966211631388353700471156707109284451894150162454863525390625) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS003G033082P06AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G033082P06AtanP6_exact : (q11EdgeS003G033082P06AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS003G033082P06AtanP6 := by
  have hBridge1 : q11EdgeS003G033082P06AtanP6 = N3.frac (1440009475435057984391616423586791416052531062481871903462462635606777995966211631388353700471156707109284451894150162454863525390625) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_107810ce816bfd26
  have hBridge2 : q11EdgeS003G033082P06AtanP5 = N3.frac (135509931218942222628472093318818388855266773377618804110321545844871271187737661431271750951250781393056640625) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_9125f133299441ae
  have hBridge3 : q11EdgeS003G033082P06AtanDown = N3.frac (103085388615) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (103085388615 : Int) * (103085388615 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (10626597345905571618225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G033082P06AtanDown * q11EdgeS003G033082P06AtanDown) = N3.frac (10626597345905571618225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G033082P06AtanDown ^ 2) = (q11EdgeS003G033082P06AtanDown * q11EdgeS003G033082P06AtanDown) := pow_two q11EdgeS003G033082P06AtanDown
  have hBridge10 : (q11EdgeS003G033082P06AtanDown ^ 2) = N3.frac (10626597345905571618225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (135509931218942222628472093318818388855266773377618804110321545844871271187737661431271750951250781393056640625 : Int) * (10626597345905571618225 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (1440009475435057984391616423586791416052531062481871903462462635606777995966211631388353700471156707109284451894150162454863525390625 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G033082P06AtanP5 * (q11EdgeS003G033082P06AtanDown ^ 2)) = N3.frac (1440009475435057984391616423586791416052531062481871903462462635606777995966211631388353700471156707109284451894150162454863525390625) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1440009475435057984391616423586791416052531062481871903462462635606777995966211631388353700471156707109284451894150162454863525390625 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (1440009475435057984391616423586791416052531062481871903462462635606777995966211631388353700471156707109284451894150162454863525390625 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G033082P06AtanP5 * (q11EdgeS003G033082P06AtanDown ^ 2)) = q11EdgeS003G033082P06AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G033082P06AtanDown ^ 2) 5 q11EdgeS003G033082P06AtanP5 q11EdgeS003G033082P06AtanP6 q11EdgeS003G033082P06AtanP5_exact hBridge19
def q11EdgeS003G033082P06AtanSeries : QI := ⟨((29199051565108062313429288176198638625760040170680932027800266420750776242516269288609054961311284257061864876177285741916978855314819369663086965148178719215 : Rat) / (91 * 2 ^ 520)), ((29199051565394219646617426542733588931038446756338320557176403032040814613990168302686244542340266134465416640521342933143000058391090685294665740080289406481 : Rat) / (91 * 2 ^ 520))⟩
def q11EdgeS003G033082P06AtanShifted : QI := ⟨((50410136673689203151420711756343877221338006064610096332958902725961685939478040566473030114538973225413766805741315185843735476468182130604907084805889759132216426294635451 : Rat) / (43392181396484375 * 2 ^ 520)), ((50410136673825653601275006987975554748451805902854436901571790691928425195253871402226983099691298177609270370406274881530531267814205725324296464230979071615500535684174917 : Rat) / (43392181396484375 * 2 ^ 520))⟩
def q11EdgeS003G033082P06AtanPositive : QI := ⟨((183543125734866234580270130667230490271037414439892296006385606547188919796510791755435703240711604362660192518460928092310167878243694228282812343633818343975256229286996923 : Rat) / (43392181396484375 * 2 ^ 520)), ((183543125735002685030869122262158540073579214934164915382127780578630456291894071377431526664545992776091640029130030983748790390228737739156798648923096583378172578703119429 : Rat) / (43392181396484375 * 2 ^ 520))⟩
def q11EdgeS003G033082P06AtanValue : QI := ⟨((338741752495 : Rat) / 274877906944), ((677483504991 : Rat) / 549755813888)⟩
private theorem root158SharedFracBridge_d9d6b0bd19c6220d : q11EdgeS003G033082P06AtanSeries.lo = N3.frac (29199051565108062313429288176198638625760040170680932027800266420750776242516269288609054961311284257061864876177285741916978855314819369663086965148178719215) (((91 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G033082P06AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_9d7e37fc6c73ebf2 : q11EdgeS003G033082P06AtanSeries.hi = N3.frac (29199051565394219646617426542733588931038446756338320557176403032040814613990168302686244542340266134465416640521342933143000058391090685294665740080289406481) (((91 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G033082P06AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G033082P06AtanSeries_exact : atser q11EdgeS003G033082P06AtanRatio = q11EdgeS003G033082P06AtanSeries := by
  refine q11Atser082_exact q11EdgeS003G033082P06AtanRatio q11EdgeS003G033082P06AtanDown q11EdgeS003G033082P06AtanUp q11EdgeS003G033082P06AtanH0 q11EdgeS003G033082P06AtanP6 q11EdgeS003G033082P06AtanSeries
    q11EdgeS003G033082P06AtanDown_exact q11EdgeS003G033082P06AtanUp_exact q11EdgeS003G033082P06AtanH0_exact q11EdgeS003G033082P06AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G033082P06AtanDown = N3.frac (103085388615) (1099511627776) := rfl
  have hBridge5 : q11EdgeS003G033082P06AtanUp = N3.frac (12885673577) (137438953472) := rfl
  have hBridge6 : q11EdgeS003G033082P06AtanH0 = N3.frac (18023064093608114564124090163213294280232881394174103771899403395108729226436703133869444248576048663811682903237649270107) (((7 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_28027f6465909cf2
  have hBridge7 : q11EdgeS003G033082P06AtanP6 = N3.frac (1440009475435057984391616423586791416052531062481871903462462635606777995966211631388353700471156707109284451894150162454863525390625) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_107810ce816bfd26
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt10 : (0 : Int) * 1099511627776 ≤ (103085388615 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 103085388615 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS003G033082P06AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((7 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 7 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6)
  have hInt14 : (((7 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 7 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6)
  have hInt15 : (103085388615 : Int) * (18023064093608114564124090163213294280232881394174103771899403395108729226436703133869444248576048663811682903237649270107 : Int) * (((7 * 2 ^ 440 : Nat) : Int) : Int) = (1857914566122645227360173171558141218012163291219640484295587315671433742486035874254320029038538636890178819257404516708051197631805 : Int) * 1099511627776 * ((7 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS003G033082P06AtanDown * q11EdgeS003G033082P06AtanH0) = N3.frac (1857914566122645227360173171558141218012163291219640484295587315671433742486035874254320029038538636890178819257404516708051197631805) (((7 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (103085388615 : Int) * (1440009475435057984391616423586791416052531062481871903462462635606777995966211631388353700471156707109284451894150162454863525390625 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (148443936384505248516068383373460845304721313830302611561077724856441846042207828431001573198142497750924320998085742341824988911681497802734375 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS003G033082P06AtanDown * q11EdgeS003G033082P06AtanP6) = N3.frac (148443936384505248516068383373460845304721313830302611561077724856441846042207828431001573198142497750924320998085742341824988911681497802734375) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (148443936384505248516068383373460845304721313830302611561077724856441846042207828431001573198142497750924320998085742341824988911681497802734375 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (148443936384505248516068383373460845304721313830302611561077724856441846042207828431001573198142497750924320998085742341824988911681497802734375 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS003G033082P06AtanDown * q11EdgeS003G033082P06AtanP6) / (13 : Rat)) = N3.frac (148443936384505248516068383373460845304721313830302611561077724856441846042207828431001573198142497750924320998085742341824988911681497802734375) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((7 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 7 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6)
  have hInt30 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((91 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 91 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 90)
  have hInt32 : ((1857914566122645227360173171558141218012163291219640484295587315671433742486035874254320029038538636890178819257404516708051197631805 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (148443936384505248516068383373460845304721313830302611561077724856441846042207828431001573198142497750924320998085742341824988911681497802734375 : Int) * ((7 * 2 ^ 440 : Nat) : Int)) * (((91 * 2 ^ 520 : Nat) : Int) : Int) = (29199051565108062313429288176198638625760040170680932027800266420750776242516269288609054961311284257061864876177285741916978855314819369663086965148178719215 : Int) * ((7 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS003G033082P06AtanDown * q11EdgeS003G033082P06AtanH0) - ((q11EdgeS003G033082P06AtanDown * q11EdgeS003G033082P06AtanP6) / (13 : Rat))) = N3.frac (29199051565108062313429288176198638625760040170680932027800266420750776242516269288609054961311284257061864876177285741916978855314819369663086965148178719215) (((91 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((7 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 7 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6)
  have hInt35 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((91 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 91 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 90)
  have hInt37 : ((1857914566122645227360173171558141218012163291219640484295587315671433742486035874254320029038538636890178819257404516708051197631805 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (148443936384505248516068383373460845304721313830302611561077724856441846042207828431001573198142497750924320998085742341824988911681497802734375 : Int) * ((7 * 2 ^ 440 : Nat) : Int)) * (((91 * 2 ^ 520 : Nat) : Int) : Int) = (29199051565110140528538671249677863583127268622515198126193890657312631330664259474453645870909318279086638871145798682410952055707604919507850506117417000465 : Int) * ((7 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS003G033082P06AtanDown * q11EdgeS003G033082P06AtanH0) + ((q11EdgeS003G033082P06AtanDown * q11EdgeS003G033082P06AtanP6) / (13 : Rat))) = N3.frac (29199051565110140528538671249677863583127268622515198126193890657312631330664259474453645870909318279086638871145798682410952055707604919507850506117417000465) (((91 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((12885673577 : Int) * 1099511627776 - (103085388615 : Int) * 137438953472) * (1099511627776 : Int) = (1 : Int) * 137438953472 * 1099511627776 := rfl
  have hBridge43 : (q11EdgeS003G033082P06AtanUp - q11EdgeS003G033082P06AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((91 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 91 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 90)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((91 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 91 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 90)
  have hInt47 : ((29199051565110140528538671249677863583127268622515198126193890657312631330664259474453645870909318279086638871145798682410952055707604919507850506117417000465 : Int) * 1099511627776 + (1 : Int) * ((91 * 2 ^ 520 : Nat) : Int)) * (((91 * 2 ^ 520 : Nat) : Int) : Int) = (29199051565394219646617426542733588931038446756338320557176403032040814613990168302686244542340266134465416640521342933143000058391090685294665740080289406481 : Int) * ((91 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS003G033082P06AtanDown * q11EdgeS003G033082P06AtanH0) + ((q11EdgeS003G033082P06AtanDown * q11EdgeS003G033082P06AtanP6) / (13 : Rat))) + (q11EdgeS003G033082P06AtanUp - q11EdgeS003G033082P06AtanDown)) = N3.frac (29199051565394219646617426542733588931038446756338320557176403032040814613990168302686244542340266134465416640521342933143000058391090685294665740080289406481) (((91 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS003G033082P06AtanSeries.lo = N3.frac (29199051565108062313429288176198638625760040170680932027800266420750776242516269288609054961311284257061864876177285741916978855314819369663086965148178719215) (((91 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_d9d6b0bd19c6220d
  have hBridge52 : q11EdgeS003G033082P06AtanSeries.hi = N3.frac (29199051565394219646617426542733588931038446756338320557176403032040814613990168302686244542340266134465416640521342933143000058391090685294665740080289406481) (((91 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_9d7e37fc6c73ebf2
  have hInt53 : (((91 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 91 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 90)
  have hInt54 : (((91 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 91 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 90)
  have hInt55 : (29199051565108062313429288176198638625760040170680932027800266420750776242516269288609054961311284257061864876177285741916978855314819369663086965148178719215 : Int) * ((91 * 2 ^ 520 : Nat) : Int) = (29199051565108062313429288176198638625760040170680932027800266420750776242516269288609054961311284257061864876177285741916978855314819369663086965148178719215 : Int) * ((91 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS003G033082P06AtanDown * q11EdgeS003G033082P06AtanH0) - ((q11EdgeS003G033082P06AtanDown * q11EdgeS003G033082P06AtanP6) / (13 : Rat))) = q11EdgeS003G033082P06AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((91 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 91 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 90)
  have hInt58 : (((91 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 91 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 90)
  have hInt59 : (29199051565394219646617426542733588931038446756338320557176403032040814613990168302686244542340266134465416640521342933143000058391090685294665740080289406481 : Int) * ((91 * 2 ^ 520 : Nat) : Int) = (29199051565394219646617426542733588931038446756338320557176403032040814613990168302686244542340266134465416640521342933143000058391090685294665740080289406481 : Int) * ((91 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS003G033082P06AtanDown * q11EdgeS003G033082P06AtanH0) + ((q11EdgeS003G033082P06AtanDown * q11EdgeS003G033082P06AtanP6) / (13 : Rat))) + (q11EdgeS003G033082P06AtanUp - q11EdgeS003G033082P06AtanDown)) = q11EdgeS003G033082P06AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_044d75ffa050ff8d : q11EdgeS003G033082P06AtanShifted.lo = N3.frac (50410136673689203151420711756343877221338006064610096332958902725961685939478040566473030114538973225413766805741315185843735476468182130604907084805889759132216426294635451) (((43392181396484375 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G033082P06AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_4ee06c64158cede8 : q11EdgeS003G033082P06AtanShifted.hi = N3.frac (50410136673825653601275006987975554748451805902854436901571790691928425195253871402226983099691298177609270370406274881530531267814205725324296464230979071615500535684174917) (((43392181396484375 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G033082P06AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G033082P06AtanShifted_exact : atanS q11EdgeS003G033082P06AtanReduced = q11EdgeS003G033082P06AtanShifted := by
  refine q11AtanS082_exact q11EdgeS003G033082P06AtanReduced q11EdgeS003G033082P06AtanRatio q11EdgeS003G033082P06AtanIndex q11EdgeS003G033082P06AtanSeries q11EdgeS003G033082P06AtanShifted
    q11EdgeS003G033082P06AtanIndex_exact q11EdgeS003G033082P06AtanRatio_exact q11EdgeS003G033082P06AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt4 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge5 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt4
  have hBridge6 : (atTab 1).lo = N3.frac (244978663126864154172) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : (atTab 1).hi = N3.frac (244978663126864154174) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS003G033082P06AtanSeries.lo = N3.frac (29199051565108062313429288176198638625760040170680932027800266420750776242516269288609054961311284257061864876177285741916978855314819369663086965148178719215) (((91 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_d9d6b0bd19c6220d
  have hBridge9 : q11EdgeS003G033082P06AtanSeries.hi = N3.frac (29199051565394219646617426542733588931038446756338320557176403032040814613990168302686244542340266134465416640521342933143000058391090685294665740080289406481) (((91 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_9d7e37fc6c73ebf2
  have hInt10 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (((91 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 91 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 90)
  have hInt12 : (((43392181396484375 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 43392181396484375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 43392181396484374)
  have hInt13 : ((244978663126864154172 : Int) * ((91 * 2 ^ 520 : Nat) : Int) + (29199051565108062313429288176198638625760040170680932027800266420750776242516269288609054961311284257061864876177285741916978855314819369663086965148178719215 : Int) * 1000000000000000000000) * (((43392181396484375 * 2 ^ 520 : Nat) : Int) : Int) = (50410136673689203151420711756343877221338006064610096332958902725961685939478040566473030114538973225413766805741315185843735476468182130604907084805889759132216426294635451 : Int) * 1000000000000000000000 * ((91 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge14 : ((atTab 1).lo + q11EdgeS003G033082P06AtanSeries.lo) = N3.frac (50410136673689203151420711756343877221338006064610096332958902725961685939478040566473030114538973225413766805741315185843735476468182130604907084805889759132216426294635451) (((43392181396484375 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge6 hBridge8).trans (N3.add hInt10 hInt11 hInt12 hInt13)
  have hInt15 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (((91 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 91 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 90)
  have hInt17 : (((43392181396484375 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 43392181396484375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 43392181396484374)
  have hInt18 : ((244978663126864154174 : Int) * ((91 * 2 ^ 520 : Nat) : Int) + (29199051565394219646617426542733588931038446756338320557176403032040814613990168302686244542340266134465416640521342933143000058391090685294665740080289406481 : Int) * 1000000000000000000000) * (((43392181396484375 * 2 ^ 520 : Nat) : Int) : Int) = (50410136673825653601275006987975554748451805902854436901571790691928425195253871402226983099691298177609270370406274881530531267814205725324296464230979071615500535684174917 : Int) * 1000000000000000000000 * ((91 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge19 : ((atTab 1).hi + q11EdgeS003G033082P06AtanSeries.hi) = N3.frac (50410136673825653601275006987975554748451805902854436901571790691928425195253871402226983099691298177609270370406274881530531267814205725324296464230979071615500535684174917) (((43392181396484375 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge7 hBridge9).trans (N3.add hInt15 hInt16 hInt17 hInt18)
  have hBridge20 : q11EdgeS003G033082P06AtanShifted.lo = N3.frac (50410136673689203151420711756343877221338006064610096332958902725961685939478040566473030114538973225413766805741315185843735476468182130604907084805889759132216426294635451) (((43392181396484375 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_044d75ffa050ff8d
  have hBridge21 : q11EdgeS003G033082P06AtanShifted.hi = N3.frac (50410136673825653601275006987975554748451805902854436901571790691928425195253871402226983099691298177609270370406274881530531267814205725324296464230979071615500535684174917) (((43392181396484375 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_4ee06c64158cede8
  have hInt22 : (((43392181396484375 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 43392181396484375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 43392181396484374)
  have hInt23 : (((43392181396484375 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 43392181396484375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 43392181396484374)
  have hInt24 : (50410136673689203151420711756343877221338006064610096332958902725961685939478040566473030114538973225413766805741315185843735476468182130604907084805889759132216426294635451 : Int) * ((43392181396484375 * 2 ^ 520 : Nat) : Int) = (50410136673689203151420711756343877221338006064610096332958902725961685939478040566473030114538973225413766805741315185843735476468182130604907084805889759132216426294635451 : Int) * ((43392181396484375 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((atTab 1).lo + q11EdgeS003G033082P06AtanSeries.lo) = q11EdgeS003G033082P06AtanShifted.lo := by simpa only [hBridge14, hBridge20] using N3.eq hInt22 hInt23 hInt24
  have hInt26 : (((43392181396484375 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 43392181396484375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 43392181396484374)
  have hInt27 : (((43392181396484375 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 43392181396484375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 43392181396484374)
  have hInt28 : (50410136673825653601275006987975554748451805902854436901571790691928425195253871402226983099691298177609270370406274881530531267814205725324296464230979071615500535684174917 : Int) * ((43392181396484375 * 2 ^ 520 : Nat) : Int) = (50410136673825653601275006987975554748451805902854436901571790691928425195253871402226983099691298177609270370406274881530531267814205725324296464230979071615500535684174917 : Int) * ((43392181396484375 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge29 : ((atTab 1).hi + q11EdgeS003G033082P06AtanSeries.hi) = q11EdgeS003G033082P06AtanShifted.hi := by simpa only [hBridge19, hBridge21] using N3.eq hInt26 hInt27 hInt28
  simp only [q11QIFields082, q11EdgeS003G033082P06AtanIndex, add]
  exact ⟨hBridge25, hBridge29⟩
private theorem root158SharedFracBridge_1e62fedd8aaefc70 : q11EdgeS003G033082P06AtanPositive.lo = N3.frac (183543125734866234580270130667230490271037414439892296006385606547188919796510791755435703240711604362660192518460928092310167878243694228282812343633818343975256229286996923) (((43392181396484375 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G033082P06AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_8182cb78c2f48cff : q11EdgeS003G033082P06AtanPositive.hi = N3.frac (183543125735002685030869122262158540073579214934164915382127780578630456291894071377431526664545992776091640029130030983748790390228737739156798648923096583378172578703119429) (((43392181396484375 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G033082P06AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G033082P06AtanPositive_exact : atanP q11EdgeS003G033082P06AtanMagnitude = q11EdgeS003G033082P06AtanPositive := by
  refine q11AtanP082_exact q11EdgeS003G033082P06AtanMagnitude q11EdgeS003G033082P06AtanReduced q11EdgeS003G033082P06AtanShifted q11EdgeS003G033082P06AtanPositive
    q11EdgeS003G033082P06AtanReduced_exact q11EdgeS003G033082P06AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G033082P06AtanMagnitude = N3.frac (1695498831348746508561) (596826194825000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (596826194825000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 596826194824999999999 rfl
  have hInt7 : (1 : Int) * 596826194825000000000 < (1695498831348746508561 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1098672636523746508560 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS003G033082P06AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS003G033082P06AtanShifted.lo = N3.frac (50410136673689203151420711756343877221338006064610096332958902725961685939478040566473030114538973225413766805741315185843735476468182130604907084805889759132216426294635451) (((43392181396484375 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_044d75ffa050ff8d
  have hBridge24 : q11EdgeS003G033082P06AtanShifted.hi = N3.frac (50410136673825653601275006987975554748451805902854436901571790691928425195253871402226983099691298177609270370406274881530531267814205725324296464230979071615500535684174917) (((43392181396484375 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_4ee06c64158cede8
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((43392181396484375 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 43392181396484375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 43392181396484374)
  have hInt32 : (((43392181396484375 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 43392181396484375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 43392181396484374)
  have hInt33 : ((157079632679489661923 : Int) * ((43392181396484375 * 2 ^ 520 : Nat) : Int) - (50410136673825653601275006987975554748451805902854436901571790691928425195253871402226983099691298177609270370406274881530531267814205725324296464230979071615500535684174917 : Int) * 100000000000000000000) * (((43392181396484375 * 2 ^ 520 : Nat) : Int) : Int) = (183543125734866234580270130667230490271037414439892296006385606547188919796510791755435703240711604362660192518460928092310167878243694228282812343633818343975256229286996923 : Int) * 100000000000000000000 * ((43392181396484375 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS003G033082P06AtanShifted.hi) = N3.frac (183543125734866234580270130667230490271037414439892296006385606547188919796510791755435703240711604362660192518460928092310167878243694228282812343633818343975256229286996923) (((43392181396484375 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((43392181396484375 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 43392181396484375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 43392181396484374)
  have hInt42 : (((43392181396484375 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 43392181396484375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 43392181396484374)
  have hInt43 : ((314159265358979323847 : Int) * ((43392181396484375 * 2 ^ 520 : Nat) : Int) - (50410136673689203151420711756343877221338006064610096332958902725961685939478040566473030114538973225413766805741315185843735476468182130604907084805889759132216426294635451 : Int) * 200000000000000000000) * (((43392181396484375 * 2 ^ 520 : Nat) : Int) : Int) = (183543125735002685030869122262158540073579214934164915382127780578630456291894071377431526664545992776091640029130030983748790390228737739156798648923096583378172578703119429 : Int) * 200000000000000000000 * ((43392181396484375 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS003G033082P06AtanShifted.lo) = N3.frac (183543125735002685030869122262158540073579214934164915382127780578630456291894071377431526664545992776091640029130030983748790390228737739156798648923096583378172578703119429) (((43392181396484375 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS003G033082P06AtanPositive.lo = N3.frac (183543125734866234580270130667230490271037414439892296006385606547188919796510791755435703240711604362660192518460928092310167878243694228282812343633818343975256229286996923) (((43392181396484375 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_1e62fedd8aaefc70
  have hBridge46 : q11EdgeS003G033082P06AtanPositive.hi = N3.frac (183543125735002685030869122262158540073579214934164915382127780578630456291894071377431526664545992776091640029130030983748790390228737739156798648923096583378172578703119429) (((43392181396484375 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_8182cb78c2f48cff
  have hInt47 : (((43392181396484375 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 43392181396484375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 43392181396484374)
  have hInt48 : (((43392181396484375 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 43392181396484375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 43392181396484374)
  have hInt49 : (183543125734866234580270130667230490271037414439892296006385606547188919796510791755435703240711604362660192518460928092310167878243694228282812343633818343975256229286996923 : Int) * ((43392181396484375 * 2 ^ 520 : Nat) : Int) = (183543125734866234580270130667230490271037414439892296006385606547188919796510791755435703240711604362660192518460928092310167878243694228282812343633818343975256229286996923 : Int) * ((43392181396484375 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS003G033082P06AtanShifted.hi) = q11EdgeS003G033082P06AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((43392181396484375 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 43392181396484375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 43392181396484374)
  have hInt52 : (((43392181396484375 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 43392181396484375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 43392181396484374)
  have hInt53 : (183543125735002685030869122262158540073579214934164915382127780578630456291894071377431526664545992776091640029130030983748790390228737739156798648923096583378172578703119429 : Int) * ((43392181396484375 * 2 ^ 520 : Nat) : Int) = (183543125735002685030869122262158540073579214934164915382127780578630456291894071377431526664545992776091640029130030983748790390228737739156798648923096583378172578703119429 : Int) * ((43392181396484375 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS003G033082P06AtanShifted.lo) = q11EdgeS003G033082P06AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS003G033082P06AtanValue_exact : atanI q11EdgeS003G033082P06AtanArgument = q11EdgeS003G033082P06AtanValue := by
  refine q11AtanI082_exact q11EdgeS003G033082P06AtanArgument q11EdgeS003G033082P06AtanMagnitude q11EdgeS003G033082P06AtanPositive q11EdgeS003G033082P06AtanValue
    q11EdgeS003G033082P06AtanMagnitude_exact q11EdgeS003G033082P06AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G033082P06AtanArgument = N3.frac (1695498831348746508561) (596826194825000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (596826194825000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 596826194824999999999 rfl
  have hInt7 : (0 : Int) * 596826194825000000000 ≤ (1695498831348746508561 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1695498831348746508561 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS003G033082P06AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS003G033082P06AtanPositive.lo = N3.frac (183543125734866234580270130667230490271037414439892296006385606547188919796510791755435703240711604362660192518460928092310167878243694228282812343633818343975256229286996923) (((43392181396484375 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_1e62fedd8aaefc70
  have hBridge10 : q11EdgeS003G033082P06AtanPositive.hi = N3.frac (183543125735002685030869122262158540073579214934164915382127780578630456291894071377431526664545992776091640029130030983748790390228737739156798648923096583378172578703119429) (((43392181396484375 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_8182cb78c2f48cff
  have hInt11 : 0 < ((43392181396484375 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 43392181396484375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 43392181396484374)
  have hInt12 : (1354967009980 : Int) * ((43392181396484375 * 2 ^ 520 : Nat) : Int) ≤ (183543125734866234580270130667230490271037414439892296006385606547188919796510791755435703240711604362660192518460928092310167878243694228282812343633818343975256229286996923 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 104738057443256770095733815332909493311400732570560179011302285735399342674349802278799537438113352066197835098739858023592843723085531226185593270774819330029870678433333248 rfl
  have hInt13 : (183543125734866234580270130667230490271037414439892296006385606547188919796510791755435703240711604362660192518460928092310167878243694228282812343633818343975256229286996923 : Int) * 1099511627776 < ((1354967009980 : Int)+1) * ((43392181396484375 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 44201215216017684989866315872746268114456480524399268910187471512974745062062889968389251762715287084167509029064125207326541449752254157740854734541788669970129321566666751 rfl
  have hBridge14 : (rdn q11EdgeS003G033082P06AtanPositive.lo) = N3.frac (1354967009980) 1099511627776 := root129_rdn_cert (1354967009980 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((43392181396484375 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 43392181396484375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 43392181396484374)
  have hInt16 : ((1354967009982 : Int)-1) * ((43392181396484375 * 2 ^ 520 : Nat) : Int) < (183543125735002685030869122262158540073579214934164915382127780578630456291894071377431526664545992776091640029130030983748790390228737739156798648923096583378172578703119429 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 105827641832848237773616148121184175625072614405155468493172524304405341131934896645228708134729627159520938046243927340546718157490384784805540831534188998114314428721659903 rfl
  have hInt17 : (183543125735002685030869122262158540073579214934164915382127780578630456291894071377431526664545992776091640029130030983748790390228737739156798648923096583378172578703119429 : Int) * 1099511627776 ≤ (1354967009982 : Int) * ((43392181396484375 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 43111630826426217311983983084471585800784598689803979428317232943968746604477795601960081066099011990844406081560055890372667015347400599120907173782419001885685571278340096 rfl
  have hBridge18 : (rup q11EdgeS003G033082P06AtanPositive.hi) = N3.frac (1354967009982) 1099511627776 := root129_rup_cert (1354967009982 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS003G033082P06AtanValue.lo = N3.frac (338741752495) (274877906944) := rfl
  have hBridge20 : q11EdgeS003G033082P06AtanValue.hi = N3.frac (677483504991) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1354967009980 : Int) * 274877906944 = (338741752495 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS003G033082P06AtanPositive.lo) = q11EdgeS003G033082P06AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1354967009982 : Int) * 549755813888 = (677483504991 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS003G033082P06AtanPositive.hi) = q11EdgeS003G033082P06AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS003G033082P06 : EV := ⟨⟨((-175456870339 : Rat) / 549755813888), ((-350913740675 : Rat) / 1099511627776)⟩, ⟨((176299225061 : Rat) / 549755813888), ((352598450123 : Rat) / 1099511627776)⟩, ⟨((338741752495 : Rat) / 274877906944), ((677483504991 : Rat) / 549755813888)⟩⟩
theorem q11EdgeS003G033082P06AtU_exact : edge q11EdgeS003G033082P06U q11EdgeS003G033082Y = q11EdgeS003G033082P06 := by
  refine q11Edge082_exact q11EdgeS003G033082P06U q11EdgeS003G033082Y q11EdgeS003G033082P06LogArgument q11EdgeS003G033082P06AtanArgument q11EdgeS003G033082P06LogValue q11EdgeS003G033082P06AtanValue q11EdgeS003G033082P06
    q11EdgeS003G033082P06LogArgument_exact q11EdgeS003G033082P06AtanArgument_exact q11EdgeS003G033082P06LogValue_exact q11EdgeS003G033082P06AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G033082P06U = N3.frac (1695498831348746508561) (1304339391976398445000) := rfl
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
  have hInt18 : (0 : Int) * 1304339391976398445000 ≤ (1695498831348746508561 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1695498831348746508561 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS003G033082P06U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (260867878395279689 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 260867878395279688 rfl
  have hInt22 : (0 : Int) * 260867878395279689 ≤ (119365238965000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 119365238965000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS003G033082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS003G033082P06LogValue.lo = N3.frac (176299225061) (274877906944) := rfl
  have hBridge25 : q11EdgeS003G033082P06LogValue.hi = N3.frac (352598450123) (549755813888) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (176299225061 : Int) * (549755813888 : Int) = (176299225061 : Int) * 2 * 274877906944 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G033082P06LogValue.lo) = N3.frac (176299225061) (549755813888) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (352598450123 : Int) * (1099511627776 : Int) = (352598450123 : Int) * 2 * 549755813888 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G033082P06LogValue.hi) = N3.frac (352598450123) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS003G033082P06AtanValue.lo = N3.frac (338741752495) (274877906944) := rfl
  have hBridge37 : q11EdgeS003G033082P06AtanValue.hi = N3.frac (677483504991) (549755813888) := rfl
  have hInt38 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((176299225061 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (-373456588827 : Int) * 549755813888 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G033082P06LogValue.lo) - (1 : Rat)) = N3.frac (-373456588827) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (1304339391976398445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (717068164022163984017952604160000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (1695498831348746508561 : Int) * (-373456588827 : Int) * (717068164022163984017952604160000 : Int) = (-633195209915667842689517212447947 : Int) * 1304339391976398445000 * 549755813888 := rfl
  have hBridge47 : (q11EdgeS003G033082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G033082P06LogValue.lo) - (1 : Rat))) = N3.frac (-633195209915667842689517212447947) (717068164022163984017952604160000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (260867878395279689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (1120419006284631225028050944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (119365238965000000 : Int) * (338741752495 : Int) * (1120419006284631225028050944 : Int) = (631781097406071249494921875 : Int) * 260867878395279689 * 274877906944 := rfl
  have hBridge52 : (q11EdgeS003G033082Y * q11EdgeS003G033082P06AtanValue.lo) = N3.frac (631781097406071249494921875) (1120419006284631225028050944) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (717068164022163984017952604160000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (1120419006284631225028050944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (717068164022163984017952604160000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-633195209915667842689517212447947 : Int) * 1120419006284631225028050944 + (631781097406071249494921875 : Int) * 717068164022163984017952604160000) * (717068164022163984017952604160000 : Int) = (-228855307575782243012767212447947 : Int) * 717068164022163984017952604160000 * 1120419006284631225028050944 := rfl
  have hBridge57 : ((q11EdgeS003G033082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G033082P06LogValue.lo) - (1 : Rat))) + (q11EdgeS003G033082Y * q11EdgeS003G033082P06AtanValue.lo)) = N3.frac (-228855307575782243012767212447947) (717068164022163984017952604160000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((352598450123 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-746913177653 : Int) * 1099511627776 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G033082P06LogValue.hi) - (1 : Rat)) = N3.frac (-746913177653) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (1304339391976398445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (1434136328044327968035905208320000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (1695498831348746508561 : Int) * (-746913177653 : Int) * (1434136328044327968035905208320000 : Int) = (-1266390419829640186547685678387333 : Int) * 1304339391976398445000 * 1099511627776 := rfl
  have hBridge67 : (q11EdgeS003G033082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G033082P06LogValue.hi) - (1 : Rat))) = N3.frac (-1266390419829640186547685678387333) (1434136328044327968035905208320000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (260867878395279689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (2240838012569262450056101888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (119365238965000000 : Int) * (677483504991 : Int) * (2240838012569262450056101888 : Int) = (1263562194814007580848671875 : Int) * 260867878395279689 * 549755813888 := rfl
  have hBridge72 : (q11EdgeS003G033082Y * q11EdgeS003G033082P06AtanValue.hi) = N3.frac (1263562194814007580848671875) (2240838012569262450056101888) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (1434136328044327968035905208320000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (2240838012569262450056101888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (1434136328044327968035905208320000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-1266390419829640186547685678387333 : Int) * 2240838012569262450056101888 + (1263562194814007580848671875 : Int) * 1434136328044327968035905208320000) * (1434136328044327968035905208320000 : Int) = (-457710615148675334804535678387333 : Int) * 1434136328044327968035905208320000 * 2240838012569262450056101888 := rfl
  have hBridge77 : ((q11EdgeS003G033082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G033082P06LogValue.hi) - (1 : Rat))) + (q11EdgeS003G033082Y * q11EdgeS003G033082P06AtanValue.hi)) = N3.frac (-457710615148675334804535678387333) (1434136328044327968035905208320000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (717068164022163984017952604160000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-350913740678 : Int) * 717068164022163984017952604160000 ≤ (-228855307575782243012767212447947 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 297743240583076523892808381104128 rfl
  have hInt80 : (-228855307575782243012767212447947 : Int) * 1099511627776 < ((-350913740678 : Int)+1) * 717068164022163984017952604160000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 419324923439087460125144223055871 rfl
  have hBridge81 : (rdn ((q11EdgeS003G033082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G033082P06LogValue.lo) - (1 : Rat))) + (q11EdgeS003G033082Y * q11EdgeS003G033082P06AtanValue.lo))) = N3.frac (-350913740678) 1099511627776 := root129_rdn_cert (-350913740678 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (1434136328044327968035905208320000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-350913740675 : Int)-1) * 1434136328044327968035905208320000 < (-457710615148675334804535678387333 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 903869186968846797797308174958591 rfl
  have hInt84 : (-457710615148675334804535678387333 : Int) * 1099511627776 ≤ (-350913740675 : Int) * 1434136328044327968035905208320000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 530267141075481170238597033361408 rfl
  have hBridge85 : (rup ((q11EdgeS003G033082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G033082P06LogValue.hi) - (1 : Rat))) + (q11EdgeS003G033082Y * q11EdgeS003G033082P06AtanValue.hi))) = N3.frac (-350913740675) 1099511627776 := root129_rup_cert (-350913740675 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS003G033082P06.g.lo = N3.frac (-175456870339) (549755813888) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-350913740678 : Int) * 549755813888 = (-175456870339 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS003G033082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G033082P06LogValue.lo) - (1 : Rat))) + (q11EdgeS003G033082Y * q11EdgeS003G033082P06AtanValue.lo))) = q11EdgeS003G033082P06.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS003G033082P06.g.hi = N3.frac (-350913740675) (1099511627776) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-350913740675 : Int) * 1099511627776 = (-350913740675 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS003G033082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G033082P06LogValue.hi) - (1 : Rat))) + (q11EdgeS003G033082Y * q11EdgeS003G033082P06AtanValue.hi))) = q11EdgeS003G033082P06.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS003G033082P06.l.lo = N3.frac (176299225061) (549755813888) := rfl
  have hInt97 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (176299225061 : Int) * 549755813888 = (176299225061 : Int) * 549755813888 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G033082P06LogValue.lo) = q11EdgeS003G033082P06.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS003G033082P06.l.hi = N3.frac (352598450123) (1099511627776) := rfl
  have hInt102 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (352598450123 : Int) * 1099511627776 = (352598450123 : Int) * 1099511627776 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G033082P06LogValue.hi) = q11EdgeS003G033082P06.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS003G033082P06.a.lo = N3.frac (338741752495) (274877906944) := rfl
  have hInt107 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (338741752495 : Int) * 274877906944 = (338741752495 : Int) * 274877906944 := rfl
  have hBridge110 : q11EdgeS003G033082P06AtanValue.lo = q11EdgeS003G033082P06.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS003G033082P06.a.hi = N3.frac (677483504991) (549755813888) := rfl
  have hInt112 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (677483504991 : Int) * 549755813888 = (677483504991 : Int) * 549755813888 := rfl
  have hBridge115 : q11EdgeS003G033082P06AtanValue.hi = q11EdgeS003G033082P06.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS003G033082P06_exact : edge (q11EdgeS003G033082X - pinnedEdge 6) q11EdgeS003G033082Y = q11EdgeS003G033082P06 := by
  rw [q11EdgeS003G033082P06U_exact]
  exact q11EdgeS003G033082P06AtU_exact

end Li2Lean.P0.Q11Data
end
