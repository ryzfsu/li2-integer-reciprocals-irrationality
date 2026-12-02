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
def q11EdgeS003G033082F04U : Rat := ((8869365487218937956061 : Rat) / 1304339391976398445000)
def q11EdgeS003G033082F04LogArgument : Rat := ((79021845652699717528392070562018168366635721 : Rat) / 1701301249461360788202647913398418025000000)
def q11EdgeS003G033082F04AtanArgument : Rat := ((8869365487218937956061 : Rat) / 596826194825000000000)
theorem q11EdgeS003G033082F04U_exact : q11EdgeS003G033082X + frequencyEdge 4 = q11EdgeS003G033082F04U := by
  have hBridge1 : q11EdgeS003G033082X = N3.frac (2999838223325144953561) (1304339391976398445000) := rfl
  have hBridge2 : frequencyEdge 4 = N3.frac (9) (2) := by simp only [frequencyEdge, frequencyEdge2Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (1304339391976398445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1304339391976398445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((2999838223325144953561 : Int) * 2 + (9 : Int) * 1304339391976398445000) * (1304339391976398445000 : Int) = (8869365487218937956061 : Int) * 1304339391976398445000 * 2 := rfl
  have hBridge7 : (q11EdgeS003G033082X + frequencyEdge 4) = N3.frac (8869365487218937956061) (1304339391976398445000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge2).trans (N3.add hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS003G033082F04U = N3.frac (8869365487218937956061) (1304339391976398445000) := rfl
  have hInt9 : (1304339391976398445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1304339391976398445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (8869365487218937956061 : Int) * 1304339391976398445000 = (8869365487218937956061 : Int) * 1304339391976398445000 := rfl
  have hBridge12 : (q11EdgeS003G033082X + frequencyEdge 4) = q11EdgeS003G033082F04U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS003G033082F04LogArgument_exact : q11EdgeS003G033082F04U ^ 2 + q11EdgeS003G033082Y ^ 2 = q11EdgeS003G033082F04LogArgument := by
  have hBridge1 : q11EdgeS003G033082F04U = N3.frac (8869365487218937956061) (1304339391976398445000) := rfl
  have hInt2 : (1304339391976398445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1304339391976398445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1701301249461360788202647913398418025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (8869365487218937956061 : Int) * (8869365487218937956061 : Int) * (1701301249461360788202647913398418025000000 : Int) = (78665644145870428671611445562018168366635721 : Int) * 1304339391976398445000 * 1304339391976398445000 := rfl
  have hBridge6 : (q11EdgeS003G033082F04U * q11EdgeS003G033082F04U) = N3.frac (78665644145870428671611445562018168366635721) (1701301249461360788202647913398418025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G033082F04U ^ 2) = (q11EdgeS003G033082F04U * q11EdgeS003G033082F04U) := pow_two q11EdgeS003G033082F04U
  have hBridge8 : (q11EdgeS003G033082F04U ^ 2) = N3.frac (78665644145870428671611445562018168366635721) (1701301249461360788202647913398418025000000) := hBridge7.trans hBridge6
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
  have hInt20 : ((78665644145870428671611445562018168366635721 : Int) * 68052049978454431528105916535936721 + (14248060273171554271225000000000000 : Int) * 1701301249461360788202647913398418025000000) * (1701301249461360788202647913398418025000000 : Int) = (79021845652699717528392070562018168366635721 : Int) * 1701301249461360788202647913398418025000000 * 68052049978454431528105916535936721 := rfl
  have hBridge21 : ((q11EdgeS003G033082F04U ^ 2) + (q11EdgeS003G033082Y ^ 2)) = N3.frac (79021845652699717528392070562018168366635721) (1701301249461360788202647913398418025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS003G033082F04LogArgument = N3.frac (79021845652699717528392070562018168366635721) (1701301249461360788202647913398418025000000) := rfl
  have hInt23 : (1701301249461360788202647913398418025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1701301249461360788202647913398418025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (79021845652699717528392070562018168366635721 : Int) * 1701301249461360788202647913398418025000000 = (79021845652699717528392070562018168366635721 : Int) * 1701301249461360788202647913398418025000000 := rfl
  have hBridge26 : ((q11EdgeS003G033082F04U ^ 2) + (q11EdgeS003G033082Y ^ 2)) = q11EdgeS003G033082F04LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS003G033082F04AtanArgument_exact : q11EdgeS003G033082F04U / q11EdgeS003G033082Y = q11EdgeS003G033082F04AtanArgument := by
  have hBridge1 : q11EdgeS003G033082F04U = N3.frac (8869365487218937956061) (1304339391976398445000) := rfl
  have hBridge2 : q11EdgeS003G033082Y = N3.frac (119365238965000000) (260867878395279689) := rfl
  have hInt3 : (1304339391976398445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (260867878395279689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (596826194825000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (119365238965000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8869365487218937956061 : Int) * 260867878395279689 * (596826194825000000000 : Int) = (8869365487218937956061 : Int) * 1304339391976398445000 * (119365238965000000 : Int) := rfl
  have hBridge8 : (q11EdgeS003G033082F04U / q11EdgeS003G033082Y) = N3.frac (8869365487218937956061) (596826194825000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS003G033082F04AtanArgument = N3.frac (8869365487218937956061) (596826194825000000000) := rfl
  have hInt10 : (596826194825000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (596826194825000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (8869365487218937956061 : Int) * 596826194825000000000 = (8869365487218937956061 : Int) * 596826194825000000000 := rfl
  have hBridge13 : (q11EdgeS003G033082F04U / q11EdgeS003G033082Y) = q11EdgeS003G033082F04AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS003G033082F04LogK : Int := 6
def q11EdgeS003G033082F04LogDown : Rat := ((199492149233 : Rat) / 274877906944)
def q11EdgeS003G033082F04LogUp : Rat := ((797968596933 : Rat) / 1099511627776)
def q11EdgeS003G033082F04LogY : Rat := ((-75385757711 : Rat) / 474370056177)
theorem q11EdgeS003G033082F04LogK_exact : logRed q11EdgeS003G033082F04LogArgument = q11EdgeS003G033082F04LogK := by
  have hBridge1 : q11EdgeS003G033082F04LogArgument = N3.frac (79021845652699717528392070562018168366635721) (1701301249461360788202647913398418025000000) := rfl
  have hInt2 : (1701301249461360788202647913398418025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (439514302847139889593923574383305207394681 : Int) * 79021845652699717528392070562018168366635721 + (-20414510018573526559425090770294571178102536 : Int) * 1701301249461360788202647913398418025000000 = 1 := rfl
  have hBridge4 : q11EdgeS003G033082F04LogArgument.num = (79021845652699717528392070562018168366635721 : Int) ∧ q11EdgeS003G033082F04LogArgument.den = (1701301249461360788202647913398418025000000 : Nat) := N3.canonical hInt2 (439514302847139889593923574383305207394681) (-20414510018573526559425090770294571178102536) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 145 ≤ 79021845652699717528392070562018168366635721 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (79021845652699717528392070562018168366635721 : Nat) < 2 ^ (145 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 79021845652699717528392070562018168366635721 = 145 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 140 ≤ 1701301249461360788202647913398418025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (1701301249461360788202647913398418025000000 : Nat) < 2 ^ (140 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 1701301249461360788202647913398418025000000 = 140 := N3.log2 hInt8 hInt9
  have hBridge11 : (32 : Rat) = N3.frac (32) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (32 : Int)
  have hInt12 : 0 ≤ (5 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5 rfl
  have hInt13 : ((2 : Int) ^ 5) = 32 := rfl
  have hBridge14 : pow2z (5 : Int) = (32 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (5 : Int) = (32 : Rat) := hBridge14
  have hBridge16 : pow2z (5 : Int) = N3.frac (32) (1) := hBridge15.trans hBridge11
  have hInt17 : (1701301249461360788202647913398418025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (54441639982763545222484733228749376800000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (79021845652699717528392070562018168366635721 : Int) * 1 * (54441639982763545222484733228749376800000000 : Int) = (79021845652699717528392070562018168366635721 : Int) * 1701301249461360788202647913398418025000000 * (32 : Int) := rfl
  have hBridge22 : (q11EdgeS003G033082F04LogArgument / pow2z (5 : Int)) = N3.frac (79021845652699717528392070562018168366635721) (54441639982763545222484733228749376800000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt40 : 0 < (54441639982763545222484733228749376800000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 54441639982763545222484733228749376799999999 rfl
  have hInt41 : (4 : Int) * 54441639982763545222484733228749376800000000 < (79021845652699717528392070562018168366635721 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 19298977027044971695237278771056997899907162 rfl
  have hBridge42 : ((4 : Rat) / (3 : Rat)) < (q11EdgeS003G033082F04LogArgument / pow2z (5 : Int)) := by simpa only [hBridge30, hBridge22] using N3.lt hInt39 hInt40 hInt41
  have hInt43 : (145 : Int) - 140 = 5 := rfl
  have he : (Nat.log2 q11EdgeS003G033082F04LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS003G033082F04LogArgument.den : Int) = 5 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 79021845652699717528392070562018168366635721 : Int) - (Nat.log2 1701301249461360788202647913398418025000000 : Int)) = 5
    rw [hBridge7, hBridge10]
    exact hInt43
  exact root129_logRed_upper q11EdgeS003G033082F04LogArgument (5) he hBridge42
theorem q11EdgeS003G033082F04LogDown_exact : rdn (q11EdgeS003G033082F04LogArgument / pow2z q11EdgeS003G033082F04LogK) = q11EdgeS003G033082F04LogDown := by
  have hBridge1 : (64 : Rat) = N3.frac (64) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (64 : Int)
  have hInt2 : 0 ≤ (6 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6 rfl
  have hInt3 : ((2 : Int) ^ 6) = 64 := rfl
  have hBridge4 : pow2z (6 : Int) = (64 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (6 : Int) = (64 : Rat) := hBridge4
  have hBridge6 : pow2z (6 : Int) = N3.frac (64) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS003G033082F04LogK = pow2z (6 : Int) := by simp only [q11EdgeS003G033082F04LogK]
  have hBridge8 : pow2z q11EdgeS003G033082F04LogK = N3.frac (64) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G033082F04LogArgument = N3.frac (79021845652699717528392070562018168366635721) (1701301249461360788202647913398418025000000) := rfl
  have hInt10 : (1701301249461360788202647913398418025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (108883279965527090444969466457498753600000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (64 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (79021845652699717528392070562018168366635721 : Int) * 1 * (108883279965527090444969466457498753600000000 : Int) = (79021845652699717528392070562018168366635721 : Int) * 1701301249461360788202647913398418025000000 * (64 : Int) := rfl
  have hBridge15 : (q11EdgeS003G033082F04LogArgument / pow2z q11EdgeS003G033082F04LogK) = N3.frac (79021845652699717528392070562018168366635721) (108883279965527090444969466457498753600000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (108883279965527090444969466457498753600000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (797968596932 : Int) * 108883279965527090444969466457498753600000000 ≤ (79021845652699717528392070562018168366635721 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 17897898369216292904730640154888810337386496 rfl
  have hInt18 : (79021845652699717528392070562018168366635721 : Int) * 1099511627776 < ((797968596932 : Int)+1) * 108883279965527090444969466457498753600000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 90985381596310797540238826302609943262613503 rfl
  have hBridge19 : (rdn (q11EdgeS003G033082F04LogArgument / pow2z q11EdgeS003G033082F04LogK)) = N3.frac (797968596932) 1099511627776 := root129_rdn_cert (797968596932 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS003G033082F04LogDown = N3.frac (199492149233) (274877906944) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (797968596932 : Int) * 274877906944 = (199492149233 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS003G033082F04LogArgument / pow2z q11EdgeS003G033082F04LogK)) = q11EdgeS003G033082F04LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS003G033082F04LogUp_exact : rup (q11EdgeS003G033082F04LogArgument / pow2z q11EdgeS003G033082F04LogK) = q11EdgeS003G033082F04LogUp := by
  have hBridge1 : (64 : Rat) = N3.frac (64) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (64 : Int)
  have hInt2 : 0 ≤ (6 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6 rfl
  have hInt3 : ((2 : Int) ^ 6) = 64 := rfl
  have hBridge4 : pow2z (6 : Int) = (64 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (6 : Int) = (64 : Rat) := hBridge4
  have hBridge6 : pow2z (6 : Int) = N3.frac (64) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS003G033082F04LogK = pow2z (6 : Int) := by simp only [q11EdgeS003G033082F04LogK]
  have hBridge8 : pow2z q11EdgeS003G033082F04LogK = N3.frac (64) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G033082F04LogArgument = N3.frac (79021845652699717528392070562018168366635721) (1701301249461360788202647913398418025000000) := rfl
  have hInt10 : (1701301249461360788202647913398418025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (108883279965527090444969466457498753600000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (64 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (79021845652699717528392070562018168366635721 : Int) * 1 * (108883279965527090444969466457498753600000000 : Int) = (79021845652699717528392070562018168366635721 : Int) * 1701301249461360788202647913398418025000000 * (64 : Int) := rfl
  have hBridge15 : (q11EdgeS003G033082F04LogArgument / pow2z q11EdgeS003G033082F04LogK) = N3.frac (79021845652699717528392070562018168366635721) (108883279965527090444969466457498753600000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (108883279965527090444969466457498753600000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((797968596933 : Int)-1) * 108883279965527090444969466457498753600000000 < (79021845652699717528392070562018168366635721 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 17897898369216292904730640154888810337386495 rfl
  have hInt18 : (79021845652699717528392070562018168366635721 : Int) * 1099511627776 ≤ (797968596933 : Int) * 108883279965527090444969466457498753600000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 90985381596310797540238826302609943262613504 rfl
  have hBridge19 : (rup (q11EdgeS003G033082F04LogArgument / pow2z q11EdgeS003G033082F04LogK)) = N3.frac (797968596933) 1099511627776 := root129_rup_cert (797968596933 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS003G033082F04LogUp = N3.frac (797968596933) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (797968596933 : Int) * 1099511627776 = (797968596933 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS003G033082F04LogArgument / pow2z q11EdgeS003G033082F04LogK)) = q11EdgeS003G033082F04LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS003G033082F04LogY_exact : logCoordinate q11EdgeS003G033082F04LogDown = q11EdgeS003G033082F04LogY := by
  have hBridge1 : q11EdgeS003G033082F04LogDown = N3.frac (199492149233) (274877906944) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((199492149233 : Int) * 1 - (1 : Int) * 274877906944) * (274877906944 : Int) = (-75385757711 : Int) * 274877906944 * 1 := rfl
  have hBridge7 : (q11EdgeS003G033082F04LogDown - (1 : Rat)) = N3.frac (-75385757711) (274877906944) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((199492149233 : Int) * 1 + (1 : Int) * 274877906944) * (274877906944 : Int) = (474370056177 : Int) * 274877906944 * 1 := rfl
  have hBridge13 : (q11EdgeS003G033082F04LogDown + (1 : Rat)) = N3.frac (474370056177) (274877906944) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (474370056177 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (474370056177 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-75385757711 : Int) * 274877906944 * (474370056177 : Int) = (-75385757711 : Int) * 274877906944 * (474370056177 : Int) := rfl
  have hBridge19 : ((q11EdgeS003G033082F04LogDown - (1 : Rat)) / (q11EdgeS003G033082F04LogDown + (1 : Rat))) = N3.frac (-75385757711) (474370056177) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS003G033082F04LogDown = ((q11EdgeS003G033082F04LogDown - (1 : Rat)) / (q11EdgeS003G033082F04LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS003G033082F04LogDown = N3.frac (-75385757711) (474370056177) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS003G033082F04LogY = N3.frac (-75385757711) (474370056177) := rfl
  have hInt23 : (474370056177 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (474370056177 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-75385757711 : Int) * 474370056177 = (-75385757711 : Int) * 474370056177 := rfl
  have hBridge26 : logCoordinate q11EdgeS003G033082F04LogDown = q11EdgeS003G033082F04LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS003G033082F04LogH0 : Rat := ((6789161029588674475848277231279334559646431499278949532306947288500846160118530559112165758784239084687770367921521676 : Rat) / 6731617963086626008259592812159465335871824170443625287824001339643866014417460458287372288311516011291682190932755905)
def q11EdgeS003G033082F04LogH1 : Rat := ((10125451395670924303873098284588637153094080062210325771334220187423130675781406407476549806251 : Rat) / 29914718913367282773260324121916846700430148066844472781454401825640747341853443042272902430945)
def q11EdgeS003G033082F04LogH2 : Rat := ((27076911317417414403368157806979285621803417778351355339832777199211616 : Rat) / 132938383100909540125065176794721520364672861194676360518727172794056705)
def q11EdgeS003G033082F04LogH3 : Rat := ((17217442340364510424376403239841494235440738455 : Rat) / 118153299401969298656409786441519060970974629229)
def q11EdgeS003G033082F04LogH4 : Rat := ((8506543987750928814964 : Rat) / 75008983399123378618443)
def q11EdgeS003G033082F04LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS003G033082F04LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS003G033082F04LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS003G033082F04LogP1 : Rat := ((5683012465661595959521 : Rat) / 225026950197370135855329)
def q11EdgeS003G033082F04LogP2 : Rat := ((32296630684865092394940666072184512670549441 : Rat) / 50637128315129699424175622760651026130417698241)
def q11EdgeS003G033082F04LogP3 : Rat := ((183542154780957127291073200399096265142572674510610004576665177761 : Rat) / 11394718551506532010719872296690416031257673816686545187319471953776289)
def q11EdgeS003G033082F04LogP4 : Rat := ((1043072353594569447030619909304408359016073925090432225222217498420124790552136825412481 : Rat) / 2564118764002909951993742067592872574322584120015240524124663013626349772158866546480534494081)
def q11EdgeS003G033082F04LogP5 : Rat := ((5927793188064918178409397147977215546902239295608855068108022623205199154877926573586558407961314223804181601 : Rat) / 576995825407425086422250812470811314503299214609453596099200114826617086950068039281774767569558515253572759222807649)
def q11EdgeS003G033082F04LogP6 : Rat := ((33687722581636823259205555012573086060716364797356568902398208164866296083456141446394511307969686895924239606952569330125728973121 : Rat) / 129839610868047118999706694124782435733849265083850978652389141750107356847536264231235200069280600419678470827492905704591725335447458611521)
theorem q11EdgeS003G033082F04LogH6_exact : hsum (q11EdgeS003G033082F04LogY ^ 2) 6 0 = q11EdgeS003G033082F04LogH6 := by
  have hBridge1 : q11EdgeS003G033082F04LogY = N3.frac (-75385757711) (474370056177) := rfl
  have hInt2 : (474370056177 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (474370056177 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (225026950197370135855329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-75385757711 : Int) * (-75385757711 : Int) * (225026950197370135855329 : Int) = (5683012465661595959521 : Int) * 474370056177 * 474370056177 := rfl
  have hBridge6 : (q11EdgeS003G033082F04LogY * q11EdgeS003G033082F04LogY) = N3.frac (5683012465661595959521) (225026950197370135855329) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G033082F04LogY ^ 2) = (q11EdgeS003G033082F04LogY * q11EdgeS003G033082F04LogY) := pow_two q11EdgeS003G033082F04LogY
  have hBridge8 : (q11EdgeS003G033082F04LogY ^ 2) = N3.frac (5683012465661595959521) (225026950197370135855329) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G033082F04LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS003G033082F04LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS003G033082F04LogH5_exact : hsum (q11EdgeS003G033082F04LogY ^ 2) 5 1 = q11EdgeS003G033082F04LogH5 := by
  have hBridge1 : q11EdgeS003G033082F04LogY = N3.frac (-75385757711) (474370056177) := rfl
  have hInt2 : (474370056177 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (474370056177 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (225026950197370135855329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-75385757711 : Int) * (-75385757711 : Int) * (225026950197370135855329 : Int) = (5683012465661595959521 : Int) * 474370056177 * 474370056177 := rfl
  have hBridge6 : (q11EdgeS003G033082F04LogY * q11EdgeS003G033082F04LogY) = N3.frac (5683012465661595959521) (225026950197370135855329) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G033082F04LogY ^ 2) = (q11EdgeS003G033082F04LogY * q11EdgeS003G033082F04LogY) := pow_two q11EdgeS003G033082F04LogY
  have hBridge8 : (q11EdgeS003G033082F04LogY ^ 2) = N3.frac (5683012465661595959521) (225026950197370135855329) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G033082F04LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G033082F04LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (225026950197370135855329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (5683012465661595959521 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 225026950197370135855329 * 1 := rfl
  have hBridge23 : ((q11EdgeS003G033082F04LogY ^ 2) * q11EdgeS003G033082F04LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS003G033082F04LogY ^ 2) * q11EdgeS003G033082F04LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS003G033082F04LogY ^ 2) * q11EdgeS003G033082F04LogH6)) = q11EdgeS003G033082F04LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G033082F04LogY ^ 2) 5 0 q11EdgeS003G033082F04LogH6 q11EdgeS003G033082F04LogH5 q11EdgeS003G033082F04LogH6_exact hBridge32
theorem q11EdgeS003G033082F04LogH4_exact : hsum (q11EdgeS003G033082F04LogY ^ 2) 4 2 = q11EdgeS003G033082F04LogH4 := by
  have hBridge1 : q11EdgeS003G033082F04LogY = N3.frac (-75385757711) (474370056177) := rfl
  have hInt2 : (474370056177 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (474370056177 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (225026950197370135855329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-75385757711 : Int) * (-75385757711 : Int) * (225026950197370135855329 : Int) = (5683012465661595959521 : Int) * 474370056177 * 474370056177 := rfl
  have hBridge6 : (q11EdgeS003G033082F04LogY * q11EdgeS003G033082F04LogY) = N3.frac (5683012465661595959521) (225026950197370135855329) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G033082F04LogY ^ 2) = (q11EdgeS003G033082F04LogY * q11EdgeS003G033082F04LogY) := pow_two q11EdgeS003G033082F04LogY
  have hBridge8 : (q11EdgeS003G033082F04LogY ^ 2) = N3.frac (5683012465661595959521) (225026950197370135855329) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G033082F04LogH4 = N3.frac (8506543987750928814964) (75008983399123378618443) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G033082F04LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (225026950197370135855329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (225026950197370135855329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (5683012465661595959521 : Int) * (1 : Int) * (225026950197370135855329 : Int) = (516637496878326905411 : Int) * 225026950197370135855329 * 11 := rfl
  have hBridge23 : ((q11EdgeS003G033082F04LogY ^ 2) * q11EdgeS003G033082F04LogH5) = N3.frac (516637496878326905411) (225026950197370135855329) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (225026950197370135855329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (75008983399123378618443 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 225026950197370135855329 + (516637496878326905411 : Int) * 9) * (75008983399123378618443 : Int) = (8506543987750928814964 : Int) * 9 * 225026950197370135855329 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS003G033082F04LogY ^ 2) * q11EdgeS003G033082F04LogH5)) = N3.frac (8506543987750928814964) (75008983399123378618443) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (75008983399123378618443 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (75008983399123378618443 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (8506543987750928814964 : Int) * 75008983399123378618443 = (8506543987750928814964 : Int) * 75008983399123378618443 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS003G033082F04LogY ^ 2) * q11EdgeS003G033082F04LogH5)) = q11EdgeS003G033082F04LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G033082F04LogY ^ 2) 4 1 q11EdgeS003G033082F04LogH5 q11EdgeS003G033082F04LogH4 q11EdgeS003G033082F04LogH5_exact hBridge32
theorem q11EdgeS003G033082F04LogH3_exact : hsum (q11EdgeS003G033082F04LogY ^ 2) 3 3 = q11EdgeS003G033082F04LogH3 := by
  have hBridge1 : q11EdgeS003G033082F04LogY = N3.frac (-75385757711) (474370056177) := rfl
  have hInt2 : (474370056177 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (474370056177 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (225026950197370135855329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-75385757711 : Int) * (-75385757711 : Int) * (225026950197370135855329 : Int) = (5683012465661595959521 : Int) * 474370056177 * 474370056177 := rfl
  have hBridge6 : (q11EdgeS003G033082F04LogY * q11EdgeS003G033082F04LogY) = N3.frac (5683012465661595959521) (225026950197370135855329) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G033082F04LogY ^ 2) = (q11EdgeS003G033082F04LogY * q11EdgeS003G033082F04LogY) := pow_two q11EdgeS003G033082F04LogY
  have hBridge8 : (q11EdgeS003G033082F04LogY ^ 2) = N3.frac (5683012465661595959521) (225026950197370135855329) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G033082F04LogH3 = N3.frac (17217442340364510424376403239841494235440738455) (118153299401969298656409786441519060970974629229) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G033082F04LogH4 = N3.frac (8506543987750928814964) (75008983399123378618443) := rfl
  have hInt19 : (225026950197370135855329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (75008983399123378618443 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (16879042771709899808058540920217008710139232747 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (5683012465661595959521 : Int) * (8506543987750928814964 : Int) * (16879042771709899808058540920217008710139232747 : Int) = (48342795522087230902551759946355075043072244 : Int) * 225026950197370135855329 * 75008983399123378618443 := rfl
  have hBridge23 : ((q11EdgeS003G033082F04LogY ^ 2) * q11EdgeS003G033082F04LogH4) = N3.frac (48342795522087230902551759946355075043072244) (16879042771709899808058540920217008710139232747) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (16879042771709899808058540920217008710139232747 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (118153299401969298656409786441519060970974629229 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 16879042771709899808058540920217008710139232747 + (48342795522087230902551759946355075043072244 : Int) * 7) * (118153299401969298656409786441519060970974629229 : Int) = (17217442340364510424376403239841494235440738455 : Int) * 7 * 16879042771709899808058540920217008710139232747 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS003G033082F04LogY ^ 2) * q11EdgeS003G033082F04LogH4)) = N3.frac (17217442340364510424376403239841494235440738455) (118153299401969298656409786441519060970974629229) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (118153299401969298656409786441519060970974629229 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (118153299401969298656409786441519060970974629229 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (17217442340364510424376403239841494235440738455 : Int) * 118153299401969298656409786441519060970974629229 = (17217442340364510424376403239841494235440738455 : Int) * 118153299401969298656409786441519060970974629229 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS003G033082F04LogY ^ 2) * q11EdgeS003G033082F04LogH4)) = q11EdgeS003G033082F04LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G033082F04LogY ^ 2) 3 2 q11EdgeS003G033082F04LogH4 q11EdgeS003G033082F04LogH3 q11EdgeS003G033082F04LogH4_exact hBridge32
theorem q11EdgeS003G033082F04LogH2_exact : hsum (q11EdgeS003G033082F04LogY ^ 2) 2 4 = q11EdgeS003G033082F04LogH2 := by
  have hBridge1 : q11EdgeS003G033082F04LogY = N3.frac (-75385757711) (474370056177) := rfl
  have hInt2 : (474370056177 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (474370056177 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (225026950197370135855329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-75385757711 : Int) * (-75385757711 : Int) * (225026950197370135855329 : Int) = (5683012465661595959521 : Int) * 474370056177 * 474370056177 := rfl
  have hBridge6 : (q11EdgeS003G033082F04LogY * q11EdgeS003G033082F04LogY) = N3.frac (5683012465661595959521) (225026950197370135855329) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G033082F04LogY ^ 2) = (q11EdgeS003G033082F04LogY * q11EdgeS003G033082F04LogY) := pow_two q11EdgeS003G033082F04LogY
  have hBridge8 : (q11EdgeS003G033082F04LogY ^ 2) = N3.frac (5683012465661595959521) (225026950197370135855329) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G033082F04LogH2 = N3.frac (27076911317417414403368157806979285621803417778351355339832777199211616) (132938383100909540125065176794721520364672861194676360518727172794056705) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G033082F04LogH3 = N3.frac (17217442340364510424376403239841494235440738455) (118153299401969298656409786441519060970974629229) := rfl
  have hInt19 : (225026950197370135855329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (118153299401969298656409786441519060970974629229 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (26587676620181908025013035358944304072934572238935272103745434558811341 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (5683012465661595959521 : Int) * (17217442340364510424376403239841494235440738455 : Int) * (26587676620181908025013035358944304072934572238935272103745434558811341 : Int) = (97846939447101275671024489606996309773769107883216647217468528080055 : Int) * 225026950197370135855329 * 118153299401969298656409786441519060970974629229 := rfl
  have hBridge23 : ((q11EdgeS003G033082F04LogY ^ 2) * q11EdgeS003G033082F04LogH3) = N3.frac (97846939447101275671024489606996309773769107883216647217468528080055) (26587676620181908025013035358944304072934572238935272103745434558811341) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (26587676620181908025013035358944304072934572238935272103745434558811341 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (132938383100909540125065176794721520364672861194676360518727172794056705 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 26587676620181908025013035358944304072934572238935272103745434558811341 + (97846939447101275671024489606996309773769107883216647217468528080055 : Int) * 5) * (132938383100909540125065176794721520364672861194676360518727172794056705 : Int) = (27076911317417414403368157806979285621803417778351355339832777199211616 : Int) * 5 * 26587676620181908025013035358944304072934572238935272103745434558811341 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS003G033082F04LogY ^ 2) * q11EdgeS003G033082F04LogH3)) = N3.frac (27076911317417414403368157806979285621803417778351355339832777199211616) (132938383100909540125065176794721520364672861194676360518727172794056705) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (132938383100909540125065176794721520364672861194676360518727172794056705 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (132938383100909540125065176794721520364672861194676360518727172794056705 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (27076911317417414403368157806979285621803417778351355339832777199211616 : Int) * 132938383100909540125065176794721520364672861194676360518727172794056705 = (27076911317417414403368157806979285621803417778351355339832777199211616 : Int) * 132938383100909540125065176794721520364672861194676360518727172794056705 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS003G033082F04LogY ^ 2) * q11EdgeS003G033082F04LogH3)) = q11EdgeS003G033082F04LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G033082F04LogY ^ 2) 2 3 q11EdgeS003G033082F04LogH3 q11EdgeS003G033082F04LogH2 q11EdgeS003G033082F04LogH3_exact hBridge32
theorem q11EdgeS003G033082F04LogH1_exact : hsum (q11EdgeS003G033082F04LogY ^ 2) 1 5 = q11EdgeS003G033082F04LogH1 := by
  have hBridge1 : q11EdgeS003G033082F04LogY = N3.frac (-75385757711) (474370056177) := rfl
  have hInt2 : (474370056177 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (474370056177 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (225026950197370135855329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-75385757711 : Int) * (-75385757711 : Int) * (225026950197370135855329 : Int) = (5683012465661595959521 : Int) * 474370056177 * 474370056177 := rfl
  have hBridge6 : (q11EdgeS003G033082F04LogY * q11EdgeS003G033082F04LogY) = N3.frac (5683012465661595959521) (225026950197370135855329) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G033082F04LogY ^ 2) = (q11EdgeS003G033082F04LogY * q11EdgeS003G033082F04LogY) := pow_two q11EdgeS003G033082F04LogY
  have hBridge8 : (q11EdgeS003G033082F04LogY ^ 2) = N3.frac (5683012465661595959521) (225026950197370135855329) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G033082F04LogH1 = N3.frac (10125451395670924303873098284588637153094080062210325771334220187423130675781406407476549806251) (29914718913367282773260324121916846700430148066844472781454401825640747341853443042272902430945) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G033082F04LogH2 = N3.frac (27076911317417414403368157806979285621803417778351355339832777199211616) (132938383100909540125065176794721520364672861194676360518727172794056705) := rfl
  have hInt19 : (225026950197370135855329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (132938383100909540125065176794721520364672861194676360518727172794056705 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (29914718913367282773260324121916846700430148066844472781454401825640747341853443042272902430945 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (5683012465661595959521 : Int) * (27076911317417414403368157806979285621803417778351355339832777199211616 : Int) * (29914718913367282773260324121916846700430148066844472781454401825640747341853443042272902430945 : Int) = (153878424548496712786323577283021586284030706595501510849419578876214895163592060052248995936 : Int) * 225026950197370135855329 * 132938383100909540125065176794721520364672861194676360518727172794056705 := rfl
  have hBridge23 : ((q11EdgeS003G033082F04LogY ^ 2) * q11EdgeS003G033082F04LogH2) = N3.frac (153878424548496712786323577283021586284030706595501510849419578876214895163592060052248995936) (29914718913367282773260324121916846700430148066844472781454401825640747341853443042272902430945) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (29914718913367282773260324121916846700430148066844472781454401825640747341853443042272902430945 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (29914718913367282773260324121916846700430148066844472781454401825640747341853443042272902430945 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 29914718913367282773260324121916846700430148066844472781454401825640747341853443042272902430945 + (153878424548496712786323577283021586284030706595501510849419578876214895163592060052248995936 : Int) * 3) * (29914718913367282773260324121916846700430148066844472781454401825640747341853443042272902430945 : Int) = (10125451395670924303873098284588637153094080062210325771334220187423130675781406407476549806251 : Int) * 3 * 29914718913367282773260324121916846700430148066844472781454401825640747341853443042272902430945 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS003G033082F04LogY ^ 2) * q11EdgeS003G033082F04LogH2)) = N3.frac (10125451395670924303873098284588637153094080062210325771334220187423130675781406407476549806251) (29914718913367282773260324121916846700430148066844472781454401825640747341853443042272902430945) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (29914718913367282773260324121916846700430148066844472781454401825640747341853443042272902430945 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (29914718913367282773260324121916846700430148066844472781454401825640747341853443042272902430945 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (10125451395670924303873098284588637153094080062210325771334220187423130675781406407476549806251 : Int) * 29914718913367282773260324121916846700430148066844472781454401825640747341853443042272902430945 = (10125451395670924303873098284588637153094080062210325771334220187423130675781406407476549806251 : Int) * 29914718913367282773260324121916846700430148066844472781454401825640747341853443042272902430945 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS003G033082F04LogY ^ 2) * q11EdgeS003G033082F04LogH2)) = q11EdgeS003G033082F04LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G033082F04LogY ^ 2) 1 4 q11EdgeS003G033082F04LogH2 q11EdgeS003G033082F04LogH1 q11EdgeS003G033082F04LogH2_exact hBridge32
theorem q11EdgeS003G033082F04LogH0_exact : hsum (q11EdgeS003G033082F04LogY ^ 2) 0 6 = q11EdgeS003G033082F04LogH0 := by
  have hBridge1 : q11EdgeS003G033082F04LogY = N3.frac (-75385757711) (474370056177) := rfl
  have hInt2 : (474370056177 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (474370056177 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (225026950197370135855329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-75385757711 : Int) * (-75385757711 : Int) * (225026950197370135855329 : Int) = (5683012465661595959521 : Int) * 474370056177 * 474370056177 := rfl
  have hBridge6 : (q11EdgeS003G033082F04LogY * q11EdgeS003G033082F04LogY) = N3.frac (5683012465661595959521) (225026950197370135855329) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G033082F04LogY ^ 2) = (q11EdgeS003G033082F04LogY * q11EdgeS003G033082F04LogY) := pow_two q11EdgeS003G033082F04LogY
  have hBridge8 : (q11EdgeS003G033082F04LogY ^ 2) = N3.frac (5683012465661595959521) (225026950197370135855329) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G033082F04LogH0 = N3.frac (6789161029588674475848277231279334559646431499278949532306947288500846160118530559112165758784239084687770367921521676) (6731617963086626008259592812159465335871824170443625287824001339643866014417460458287372288311516011291682190932755905) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G033082F04LogH1 = N3.frac (10125451395670924303873098284588637153094080062210325771334220187423130675781406407476549806251) (29914718913367282773260324121916846700430148066844472781454401825640747341853443042272902430945) := rfl
  have hInt19 : (225026950197370135855329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (29914718913367282773260324121916846700430148066844472781454401825640747341853443042272902430945 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (6731617963086626008259592812159465335871824170443625287824001339643866014417460458287372288311516011291682190932755905 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (5683012465661595959521 : Int) * (10125451395670924303873098284588637153094080062210325771334220187423130675781406407476549806251 : Int) * (6731617963086626008259592812159465335871824170443625287824001339643866014417460458287372288311516011291682190932755905 : Int) = (57543066502048467588684419119869223774607328835324244482945948856980145701070100824793470472723073396088176988765771 : Int) * 225026950197370135855329 * 29914718913367282773260324121916846700430148066844472781454401825640747341853443042272902430945 := rfl
  have hBridge23 : ((q11EdgeS003G033082F04LogY ^ 2) * q11EdgeS003G033082F04LogH1) = N3.frac (57543066502048467588684419119869223774607328835324244482945948856980145701070100824793470472723073396088176988765771) (6731617963086626008259592812159465335871824170443625287824001339643866014417460458287372288311516011291682190932755905) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (6731617963086626008259592812159465335871824170443625287824001339643866014417460458287372288311516011291682190932755905 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (6731617963086626008259592812159465335871824170443625287824001339643866014417460458287372288311516011291682190932755905 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 6731617963086626008259592812159465335871824170443625287824001339643866014417460458287372288311516011291682190932755905 + (57543066502048467588684419119869223774607328835324244482945948856980145701070100824793470472723073396088176988765771 : Int) * 1) * (6731617963086626008259592812159465335871824170443625287824001339643866014417460458287372288311516011291682190932755905 : Int) = (6789161029588674475848277231279334559646431499278949532306947288500846160118530559112165758784239084687770367921521676 : Int) * 1 * 6731617963086626008259592812159465335871824170443625287824001339643866014417460458287372288311516011291682190932755905 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS003G033082F04LogY ^ 2) * q11EdgeS003G033082F04LogH1)) = N3.frac (6789161029588674475848277231279334559646431499278949532306947288500846160118530559112165758784239084687770367921521676) (6731617963086626008259592812159465335871824170443625287824001339643866014417460458287372288311516011291682190932755905) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (6731617963086626008259592812159465335871824170443625287824001339643866014417460458287372288311516011291682190932755905 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (6731617963086626008259592812159465335871824170443625287824001339643866014417460458287372288311516011291682190932755905 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (6789161029588674475848277231279334559646431499278949532306947288500846160118530559112165758784239084687770367921521676 : Int) * 6731617963086626008259592812159465335871824170443625287824001339643866014417460458287372288311516011291682190932755905 = (6789161029588674475848277231279334559646431499278949532306947288500846160118530559112165758784239084687770367921521676 : Int) * 6731617963086626008259592812159465335871824170443625287824001339643866014417460458287372288311516011291682190932755905 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS003G033082F04LogY ^ 2) * q11EdgeS003G033082F04LogH1)) = q11EdgeS003G033082F04LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G033082F04LogY ^ 2) 0 5 q11EdgeS003G033082F04LogH1 q11EdgeS003G033082F04LogH0 q11EdgeS003G033082F04LogH1_exact hBridge32
theorem q11EdgeS003G033082F04LogP0_exact : (q11EdgeS003G033082F04LogY ^ 2) ^ (0 : Nat) = q11EdgeS003G033082F04LogP0 := by
  have hBridge1 : q11EdgeS003G033082F04LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS003G033082F04LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS003G033082F04LogP1_exact : (q11EdgeS003G033082F04LogY ^ 2) ^ (1 : Nat) = q11EdgeS003G033082F04LogP1 := by
  have hBridge1 : q11EdgeS003G033082F04LogP1 = N3.frac (5683012465661595959521) (225026950197370135855329) := rfl
  have hBridge2 : q11EdgeS003G033082F04LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS003G033082F04LogY = N3.frac (-75385757711) (474370056177) := rfl
  have hInt4 : (474370056177 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (474370056177 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (225026950197370135855329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-75385757711 : Int) * (-75385757711 : Int) * (225026950197370135855329 : Int) = (5683012465661595959521 : Int) * 474370056177 * 474370056177 := rfl
  have hBridge8 : (q11EdgeS003G033082F04LogY * q11EdgeS003G033082F04LogY) = N3.frac (5683012465661595959521) (225026950197370135855329) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G033082F04LogY ^ 2) = (q11EdgeS003G033082F04LogY * q11EdgeS003G033082F04LogY) := pow_two q11EdgeS003G033082F04LogY
  have hBridge10 : (q11EdgeS003G033082F04LogY ^ 2) = N3.frac (5683012465661595959521) (225026950197370135855329) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (225026950197370135855329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (225026950197370135855329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (5683012465661595959521 : Int) * (225026950197370135855329 : Int) = (5683012465661595959521 : Int) * 1 * 225026950197370135855329 := rfl
  have hBridge15 : (q11EdgeS003G033082F04LogP0 * (q11EdgeS003G033082F04LogY ^ 2)) = N3.frac (5683012465661595959521) (225026950197370135855329) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (225026950197370135855329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (225026950197370135855329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (5683012465661595959521 : Int) * 225026950197370135855329 = (5683012465661595959521 : Int) * 225026950197370135855329 := rfl
  have hBridge19 : (q11EdgeS003G033082F04LogP0 * (q11EdgeS003G033082F04LogY ^ 2)) = q11EdgeS003G033082F04LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G033082F04LogY ^ 2) 0 q11EdgeS003G033082F04LogP0 q11EdgeS003G033082F04LogP1 q11EdgeS003G033082F04LogP0_exact hBridge19
theorem q11EdgeS003G033082F04LogP2_exact : (q11EdgeS003G033082F04LogY ^ 2) ^ (2 : Nat) = q11EdgeS003G033082F04LogP2 := by
  have hBridge1 : q11EdgeS003G033082F04LogP2 = N3.frac (32296630684865092394940666072184512670549441) (50637128315129699424175622760651026130417698241) := rfl
  have hBridge2 : q11EdgeS003G033082F04LogP1 = N3.frac (5683012465661595959521) (225026950197370135855329) := rfl
  have hBridge3 : q11EdgeS003G033082F04LogY = N3.frac (-75385757711) (474370056177) := rfl
  have hInt4 : (474370056177 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (474370056177 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (225026950197370135855329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-75385757711 : Int) * (-75385757711 : Int) * (225026950197370135855329 : Int) = (5683012465661595959521 : Int) * 474370056177 * 474370056177 := rfl
  have hBridge8 : (q11EdgeS003G033082F04LogY * q11EdgeS003G033082F04LogY) = N3.frac (5683012465661595959521) (225026950197370135855329) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G033082F04LogY ^ 2) = (q11EdgeS003G033082F04LogY * q11EdgeS003G033082F04LogY) := pow_two q11EdgeS003G033082F04LogY
  have hBridge10 : (q11EdgeS003G033082F04LogY ^ 2) = N3.frac (5683012465661595959521) (225026950197370135855329) := hBridge9.trans hBridge8
  have hInt11 : (225026950197370135855329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (225026950197370135855329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (50637128315129699424175622760651026130417698241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5683012465661595959521 : Int) * (5683012465661595959521 : Int) * (50637128315129699424175622760651026130417698241 : Int) = (32296630684865092394940666072184512670549441 : Int) * 225026950197370135855329 * 225026950197370135855329 := rfl
  have hBridge15 : (q11EdgeS003G033082F04LogP1 * (q11EdgeS003G033082F04LogY ^ 2)) = N3.frac (32296630684865092394940666072184512670549441) (50637128315129699424175622760651026130417698241) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (50637128315129699424175622760651026130417698241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (50637128315129699424175622760651026130417698241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (32296630684865092394940666072184512670549441 : Int) * 50637128315129699424175622760651026130417698241 = (32296630684865092394940666072184512670549441 : Int) * 50637128315129699424175622760651026130417698241 := rfl
  have hBridge19 : (q11EdgeS003G033082F04LogP1 * (q11EdgeS003G033082F04LogY ^ 2)) = q11EdgeS003G033082F04LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G033082F04LogY ^ 2) 1 q11EdgeS003G033082F04LogP1 q11EdgeS003G033082F04LogP2 q11EdgeS003G033082F04LogP1_exact hBridge19
theorem q11EdgeS003G033082F04LogP3_exact : (q11EdgeS003G033082F04LogY ^ 2) ^ (3 : Nat) = q11EdgeS003G033082F04LogP3 := by
  have hBridge1 : q11EdgeS003G033082F04LogP3 = N3.frac (183542154780957127291073200399096265142572674510610004576665177761) (11394718551506532010719872296690416031257673816686545187319471953776289) := rfl
  have hBridge2 : q11EdgeS003G033082F04LogP2 = N3.frac (32296630684865092394940666072184512670549441) (50637128315129699424175622760651026130417698241) := rfl
  have hBridge3 : q11EdgeS003G033082F04LogY = N3.frac (-75385757711) (474370056177) := rfl
  have hInt4 : (474370056177 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (474370056177 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (225026950197370135855329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-75385757711 : Int) * (-75385757711 : Int) * (225026950197370135855329 : Int) = (5683012465661595959521 : Int) * 474370056177 * 474370056177 := rfl
  have hBridge8 : (q11EdgeS003G033082F04LogY * q11EdgeS003G033082F04LogY) = N3.frac (5683012465661595959521) (225026950197370135855329) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G033082F04LogY ^ 2) = (q11EdgeS003G033082F04LogY * q11EdgeS003G033082F04LogY) := pow_two q11EdgeS003G033082F04LogY
  have hBridge10 : (q11EdgeS003G033082F04LogY ^ 2) = N3.frac (5683012465661595959521) (225026950197370135855329) := hBridge9.trans hBridge8
  have hInt11 : (50637128315129699424175622760651026130417698241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (225026950197370135855329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (11394718551506532010719872296690416031257673816686545187319471953776289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (32296630684865092394940666072184512670549441 : Int) * (5683012465661595959521 : Int) * (11394718551506532010719872296690416031257673816686545187319471953776289 : Int) = (183542154780957127291073200399096265142572674510610004576665177761 : Int) * 50637128315129699424175622760651026130417698241 * 225026950197370135855329 := rfl
  have hBridge15 : (q11EdgeS003G033082F04LogP2 * (q11EdgeS003G033082F04LogY ^ 2)) = N3.frac (183542154780957127291073200399096265142572674510610004576665177761) (11394718551506532010719872296690416031257673816686545187319471953776289) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (11394718551506532010719872296690416031257673816686545187319471953776289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (11394718551506532010719872296690416031257673816686545187319471953776289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (183542154780957127291073200399096265142572674510610004576665177761 : Int) * 11394718551506532010719872296690416031257673816686545187319471953776289 = (183542154780957127291073200399096265142572674510610004576665177761 : Int) * 11394718551506532010719872296690416031257673816686545187319471953776289 := rfl
  have hBridge19 : (q11EdgeS003G033082F04LogP2 * (q11EdgeS003G033082F04LogY ^ 2)) = q11EdgeS003G033082F04LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G033082F04LogY ^ 2) 2 q11EdgeS003G033082F04LogP2 q11EdgeS003G033082F04LogP3 q11EdgeS003G033082F04LogP2_exact hBridge19
theorem q11EdgeS003G033082F04LogP4_exact : (q11EdgeS003G033082F04LogY ^ 2) ^ (4 : Nat) = q11EdgeS003G033082F04LogP4 := by
  have hBridge1 : q11EdgeS003G033082F04LogP4 = N3.frac (1043072353594569447030619909304408359016073925090432225222217498420124790552136825412481) (2564118764002909951993742067592872574322584120015240524124663013626349772158866546480534494081) := rfl
  have hBridge2 : q11EdgeS003G033082F04LogP3 = N3.frac (183542154780957127291073200399096265142572674510610004576665177761) (11394718551506532010719872296690416031257673816686545187319471953776289) := rfl
  have hBridge3 : q11EdgeS003G033082F04LogY = N3.frac (-75385757711) (474370056177) := rfl
  have hInt4 : (474370056177 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (474370056177 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (225026950197370135855329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-75385757711 : Int) * (-75385757711 : Int) * (225026950197370135855329 : Int) = (5683012465661595959521 : Int) * 474370056177 * 474370056177 := rfl
  have hBridge8 : (q11EdgeS003G033082F04LogY * q11EdgeS003G033082F04LogY) = N3.frac (5683012465661595959521) (225026950197370135855329) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G033082F04LogY ^ 2) = (q11EdgeS003G033082F04LogY * q11EdgeS003G033082F04LogY) := pow_two q11EdgeS003G033082F04LogY
  have hBridge10 : (q11EdgeS003G033082F04LogY ^ 2) = N3.frac (5683012465661595959521) (225026950197370135855329) := hBridge9.trans hBridge8
  have hInt11 : (11394718551506532010719872296690416031257673816686545187319471953776289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (225026950197370135855329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2564118764002909951993742067592872574322584120015240524124663013626349772158866546480534494081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (183542154780957127291073200399096265142572674510610004576665177761 : Int) * (5683012465661595959521 : Int) * (2564118764002909951993742067592872574322584120015240524124663013626349772158866546480534494081 : Int) = (1043072353594569447030619909304408359016073925090432225222217498420124790552136825412481 : Int) * 11394718551506532010719872296690416031257673816686545187319471953776289 * 225026950197370135855329 := rfl
  have hBridge15 : (q11EdgeS003G033082F04LogP3 * (q11EdgeS003G033082F04LogY ^ 2)) = N3.frac (1043072353594569447030619909304408359016073925090432225222217498420124790552136825412481) (2564118764002909951993742067592872574322584120015240524124663013626349772158866546480534494081) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (2564118764002909951993742067592872574322584120015240524124663013626349772158866546480534494081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2564118764002909951993742067592872574322584120015240524124663013626349772158866546480534494081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1043072353594569447030619909304408359016073925090432225222217498420124790552136825412481 : Int) * 2564118764002909951993742067592872574322584120015240524124663013626349772158866546480534494081 = (1043072353594569447030619909304408359016073925090432225222217498420124790552136825412481 : Int) * 2564118764002909951993742067592872574322584120015240524124663013626349772158866546480534494081 := rfl
  have hBridge19 : (q11EdgeS003G033082F04LogP3 * (q11EdgeS003G033082F04LogY ^ 2)) = q11EdgeS003G033082F04LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G033082F04LogY ^ 2) 3 q11EdgeS003G033082F04LogP3 q11EdgeS003G033082F04LogP4 q11EdgeS003G033082F04LogP3_exact hBridge19
theorem q11EdgeS003G033082F04LogP5_exact : (q11EdgeS003G033082F04LogY ^ 2) ^ (5 : Nat) = q11EdgeS003G033082F04LogP5 := by
  have hBridge1 : q11EdgeS003G033082F04LogP5 = N3.frac (5927793188064918178409397147977215546902239295608855068108022623205199154877926573586558407961314223804181601) (576995825407425086422250812470811314503299214609453596099200114826617086950068039281774767569558515253572759222807649) := rfl
  have hBridge2 : q11EdgeS003G033082F04LogP4 = N3.frac (1043072353594569447030619909304408359016073925090432225222217498420124790552136825412481) (2564118764002909951993742067592872574322584120015240524124663013626349772158866546480534494081) := rfl
  have hBridge3 : q11EdgeS003G033082F04LogY = N3.frac (-75385757711) (474370056177) := rfl
  have hInt4 : (474370056177 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (474370056177 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (225026950197370135855329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-75385757711 : Int) * (-75385757711 : Int) * (225026950197370135855329 : Int) = (5683012465661595959521 : Int) * 474370056177 * 474370056177 := rfl
  have hBridge8 : (q11EdgeS003G033082F04LogY * q11EdgeS003G033082F04LogY) = N3.frac (5683012465661595959521) (225026950197370135855329) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G033082F04LogY ^ 2) = (q11EdgeS003G033082F04LogY * q11EdgeS003G033082F04LogY) := pow_two q11EdgeS003G033082F04LogY
  have hBridge10 : (q11EdgeS003G033082F04LogY ^ 2) = N3.frac (5683012465661595959521) (225026950197370135855329) := hBridge9.trans hBridge8
  have hInt11 : (2564118764002909951993742067592872574322584120015240524124663013626349772158866546480534494081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (225026950197370135855329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (576995825407425086422250812470811314503299214609453596099200114826617086950068039281774767569558515253572759222807649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1043072353594569447030619909304408359016073925090432225222217498420124790552136825412481 : Int) * (5683012465661595959521 : Int) * (576995825407425086422250812470811314503299214609453596099200114826617086950068039281774767569558515253572759222807649 : Int) = (5927793188064918178409397147977215546902239295608855068108022623205199154877926573586558407961314223804181601 : Int) * 2564118764002909951993742067592872574322584120015240524124663013626349772158866546480534494081 * 225026950197370135855329 := rfl
  have hBridge15 : (q11EdgeS003G033082F04LogP4 * (q11EdgeS003G033082F04LogY ^ 2)) = N3.frac (5927793188064918178409397147977215546902239295608855068108022623205199154877926573586558407961314223804181601) (576995825407425086422250812470811314503299214609453596099200114826617086950068039281774767569558515253572759222807649) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (576995825407425086422250812470811314503299214609453596099200114826617086950068039281774767569558515253572759222807649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (576995825407425086422250812470811314503299214609453596099200114826617086950068039281774767569558515253572759222807649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (5927793188064918178409397147977215546902239295608855068108022623205199154877926573586558407961314223804181601 : Int) * 576995825407425086422250812470811314503299214609453596099200114826617086950068039281774767569558515253572759222807649 = (5927793188064918178409397147977215546902239295608855068108022623205199154877926573586558407961314223804181601 : Int) * 576995825407425086422250812470811314503299214609453596099200114826617086950068039281774767569558515253572759222807649 := rfl
  have hBridge19 : (q11EdgeS003G033082F04LogP4 * (q11EdgeS003G033082F04LogY ^ 2)) = q11EdgeS003G033082F04LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G033082F04LogY ^ 2) 4 q11EdgeS003G033082F04LogP4 q11EdgeS003G033082F04LogP5 q11EdgeS003G033082F04LogP4_exact hBridge19
theorem q11EdgeS003G033082F04LogP6_exact : (q11EdgeS003G033082F04LogY ^ 2) ^ (6 : Nat) = q11EdgeS003G033082F04LogP6 := by
  have hBridge1 : q11EdgeS003G033082F04LogP6 = N3.frac (33687722581636823259205555012573086060716364797356568902398208164866296083456141446394511307969686895924239606952569330125728973121) (129839610868047118999706694124782435733849265083850978652389141750107356847536264231235200069280600419678470827492905704591725335447458611521) := rfl
  have hBridge2 : q11EdgeS003G033082F04LogP5 = N3.frac (5927793188064918178409397147977215546902239295608855068108022623205199154877926573586558407961314223804181601) (576995825407425086422250812470811314503299214609453596099200114826617086950068039281774767569558515253572759222807649) := rfl
  have hBridge3 : q11EdgeS003G033082F04LogY = N3.frac (-75385757711) (474370056177) := rfl
  have hInt4 : (474370056177 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (474370056177 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (225026950197370135855329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-75385757711 : Int) * (-75385757711 : Int) * (225026950197370135855329 : Int) = (5683012465661595959521 : Int) * 474370056177 * 474370056177 := rfl
  have hBridge8 : (q11EdgeS003G033082F04LogY * q11EdgeS003G033082F04LogY) = N3.frac (5683012465661595959521) (225026950197370135855329) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G033082F04LogY ^ 2) = (q11EdgeS003G033082F04LogY * q11EdgeS003G033082F04LogY) := pow_two q11EdgeS003G033082F04LogY
  have hBridge10 : (q11EdgeS003G033082F04LogY ^ 2) = N3.frac (5683012465661595959521) (225026950197370135855329) := hBridge9.trans hBridge8
  have hInt11 : (576995825407425086422250812470811314503299214609453596099200114826617086950068039281774767569558515253572759222807649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (225026950197370135855329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (129839610868047118999706694124782435733849265083850978652389141750107356847536264231235200069280600419678470827492905704591725335447458611521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5927793188064918178409397147977215546902239295608855068108022623205199154877926573586558407961314223804181601 : Int) * (5683012465661595959521 : Int) * (129839610868047118999706694124782435733849265083850978652389141750107356847536264231235200069280600419678470827492905704591725335447458611521 : Int) = (33687722581636823259205555012573086060716364797356568902398208164866296083456141446394511307969686895924239606952569330125728973121 : Int) * 576995825407425086422250812470811314503299214609453596099200114826617086950068039281774767569558515253572759222807649 * 225026950197370135855329 := rfl
  have hBridge15 : (q11EdgeS003G033082F04LogP5 * (q11EdgeS003G033082F04LogY ^ 2)) = N3.frac (33687722581636823259205555012573086060716364797356568902398208164866296083456141446394511307969686895924239606952569330125728973121) (129839610868047118999706694124782435733849265083850978652389141750107356847536264231235200069280600419678470827492905704591725335447458611521) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (129839610868047118999706694124782435733849265083850978652389141750107356847536264231235200069280600419678470827492905704591725335447458611521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (129839610868047118999706694124782435733849265083850978652389141750107356847536264231235200069280600419678470827492905704591725335447458611521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (33687722581636823259205555012573086060716364797356568902398208164866296083456141446394511307969686895924239606952569330125728973121 : Int) * 129839610868047118999706694124782435733849265083850978652389141750107356847536264231235200069280600419678470827492905704591725335447458611521 = (33687722581636823259205555012573086060716364797356568902398208164866296083456141446394511307969686895924239606952569330125728973121 : Int) * 129839610868047118999706694124782435733849265083850978652389141750107356847536264231235200069280600419678470827492905704591725335447458611521 := rfl
  have hBridge19 : (q11EdgeS003G033082F04LogP5 * (q11EdgeS003G033082F04LogY ^ 2)) = q11EdgeS003G033082F04LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G033082F04LogY ^ 2) 5 q11EdgeS003G033082F04LogP5 q11EdgeS003G033082F04LogP6 q11EdgeS003G033082F04LogP5_exact hBridge19
def q11EdgeS003G033082F04LogPositive : QI := ⟨((1055072375575 : Rat) / 274877906944), ((527536187811 : Rat) / 137438953472)⟩
theorem q11EdgeS003G033082F04LogPositive_exact : logPos q11EdgeS003G033082F04LogArgument q11EdgeS003G033082F04LogK = q11EdgeS003G033082F04LogPositive := by
  refine q11LogPos082_exact q11EdgeS003G033082F04LogArgument q11EdgeS003G033082F04LogK q11EdgeS003G033082F04LogDown q11EdgeS003G033082F04LogUp q11EdgeS003G033082F04LogY q11EdgeS003G033082F04LogH0 q11EdgeS003G033082F04LogP6 q11EdgeS003G033082F04LogPositive
    q11EdgeS003G033082F04LogDown_exact q11EdgeS003G033082F04LogUp_exact q11EdgeS003G033082F04LogY_exact q11EdgeS003G033082F04LogH0_exact q11EdgeS003G033082F04LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G033082F04LogDown = N3.frac (199492149233) (274877906944) := rfl
  have hBridge5 : q11EdgeS003G033082F04LogUp = N3.frac (797968596933) (1099511627776) := rfl
  have hBridge6 : q11EdgeS003G033082F04LogY = N3.frac (-75385757711) (474370056177) := rfl
  have hBridge7 : q11EdgeS003G033082F04LogH0 = N3.frac (6789161029588674475848277231279334559646431499278949532306947288500846160118530559112165758784239084687770367921521676) (6731617963086626008259592812159465335871824170443625287824001339643866014417460458287372288311516011291682190932755905) := rfl
  have hBridge8 : q11EdgeS003G033082F04LogP6 = N3.frac (33687722581636823259205555012573086060716364797356568902398208164866296083456141446394511307969686895924239606952569330125728973121) (129839610868047118999706694124782435733849265083850978652389141750107356847536264231235200069280600419678470827492905704591725335447458611521) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (274877906944 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 274877906943 rfl
  have hInt11 : (0 : Int) * 274877906944 < (199492149233 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 199492149232 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS003G033082F04LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (474370056177 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 474370056176 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-75385757711 : Int) * 1 < (0 : Int) * 474370056177 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 75385757710 rfl
  have hBridge16 : q11EdgeS003G033082F04LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS003G033082F04LogY) = N3.frac (75385757711) (474370056177) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-75385757711) (474370056177))
  have hInt18 : (474370056177 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (6731617963086626008259592812159465335871824170443625287824001339643866014417460458287372288311516011291682190932755905 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3193277991311505091855492308303230980059801405004808950796609309575783978432671809527456957616046890752470247245601858684278475185 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-75385757711 : Int) * (6789161029588674475848277231279334559646431499278949532306947288500846160118530559112165758784239084687770367921521676 : Int) * (3193277991311505091855492308303230980059801405004808950796609309575783978432671809527456957616046890752470247245601858684278475185 : Int) = (-511806048437535116025948148553981825674814762830401360645088295172973205045180255770579091164179117563768667040937159729370643636 : Int) * 474370056177 * 6731617963086626008259592812159465335871824170443625287824001339643866014417460458287372288311516011291682190932755905 := rfl
  have hBridge22 : (q11EdgeS003G033082F04LogY * q11EdgeS003G033082F04LogH0) = N3.frac (-511806048437535116025948148553981825674814762830401360645088295172973205045180255770579091164179117563768667040937159729370643636) (3193277991311505091855492308303230980059801405004808950796609309575783978432671809527456957616046890752470247245601858684278475185) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (3193277991311505091855492308303230980059801405004808950796609309575783978432671809527456957616046890752470247245601858684278475185 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (3193277991311505091855492308303230980059801405004808950796609309575783978432671809527456957616046890752470247245601858684278475185 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-511806048437535116025948148553981825674814762830401360645088295172973205045180255770579091164179117563768667040937159729370643636 : Int) * (3193277991311505091855492308303230980059801405004808950796609309575783978432671809527456957616046890752470247245601858684278475185 : Int) = (-1023612096875070232051896297107963651349629525660802721290176590345946410090360511541158182328358235127537334081874319458741287272 : Int) * 1 * 3193277991311505091855492308303230980059801405004808950796609309575783978432671809527456957616046890752470247245601858684278475185 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS003G033082F04LogY * q11EdgeS003G033082F04LogH0)) = N3.frac (-1023612096875070232051896297107963651349629525660802721290176590345946410090360511541158182328358235127537334081874319458741287272) (3193277991311505091855492308303230980059801405004808950796609309575783978432671809527456957616046890752470247245601858684278475185) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (474370056177 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (129839610868047118999706694124782435733849265083850978652389141750107356847536264231235200069280600419678470827492905704591725335447458611521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (61592023501475331574173868538495999886968968098276553358830264927263242963546763287415757574964472713059165982715265355156140514225565110979099189415217 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (75385757711 : Int) * (33687722581636823259205555012573086060716364797356568902398208164866296083456141446394511307969686895924239606952569330125728973121 : Int) * (61592023501475331574173868538495999886968968098276553358830264927263242963546763287415757574964472713059165982715265355156140514225565110979099189415217 : Int) = (2539574492374656976014199320523116224452715311706211916550468527557152539257412914572841723982852519668676400421636262589787777534952537486031 : Int) * 474370056177 * 129839610868047118999706694124782435733849265083850978652389141750107356847536264231235200069280600419678470827492905704591725335447458611521 := rfl
  have hBridge32 : ((-q11EdgeS003G033082F04LogY) * q11EdgeS003G033082F04LogP6) = N3.frac (2539574492374656976014199320523116224452715311706211916550468527557152539257412914572841723982852519668676400421636262589787777534952537486031) (61592023501475331574173868538495999886968968098276553358830264927263242963546763287415757574964472713059165982715265355156140514225565110979099189415217) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (474370056177 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (474370056177 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (225026950197370135855329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-75385757711 : Int) * (-75385757711 : Int) * (225026950197370135855329 : Int) = (5683012465661595959521 : Int) * 474370056177 * 474370056177 := rfl
  have hBridge37 : (q11EdgeS003G033082F04LogY * q11EdgeS003G033082F04LogY) = N3.frac (5683012465661595959521) (225026950197370135855329) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS003G033082F04LogY ^ 2) = (q11EdgeS003G033082F04LogY * q11EdgeS003G033082F04LogY) := pow_two q11EdgeS003G033082F04LogY
  have hBridge39 : (q11EdgeS003G033082F04LogY ^ 2) = N3.frac (5683012465661595959521) (225026950197370135855329) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (225026950197370135855329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (225026950197370135855329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 225026950197370135855329 - (5683012465661595959521 : Int) * 1) * (225026950197370135855329 : Int) = (219343937731708539895808 : Int) * 1 * 225026950197370135855329 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS003G033082F04LogY ^ 2)) = N3.frac (219343937731708539895808) (225026950197370135855329) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (61592023501475331574173868538495999886968968098276553358830264927263242963546763287415757574964472713059165982715265355156140514225565110979099189415217 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (225026950197370135855329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (60036528761679951149750603440274425915359848462355639057616645250508174715684278956717846781358503307375754758483891369934079273392629587086591744016384 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (219343937731708539895808 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (2539574492374656976014199320523116224452715311706211916550468527557152539257412914572841723982852519668676400421636262589787777534952537486031 : Int) * 225026950197370135855329 * (60036528761679951149750603440274425915359848462355639057616645250508174715684278956717846781358503307375754758483891369934079273392629587086591744016384 : Int) = (2539574492374656976014199320523116224452715311706211916550468527557152539257412914572841723982852519668676400421636262589787777534952537486031 : Int) * 61592023501475331574173868538495999886968968098276553358830264927263242963546763287415757574964472713059165982715265355156140514225565110979099189415217 * (219343937731708539895808 : Int) := rfl
  have hBridge50 : (((-q11EdgeS003G033082F04LogY) * q11EdgeS003G033082F04LogP6) / ((1 : Rat) - (q11EdgeS003G033082F04LogY ^ 2))) = N3.frac (2539574492374656976014199320523116224452715311706211916550468527557152539257412914572841723982852519668676400421636262589787777534952537486031) (60036528761679951149750603440274425915359848462355639057616645250508174715684278956717846781358503307375754758483891369934079273392629587086591744016384) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (60036528761679951149750603440274425915359848462355639057616645250508174715684278956717846781358503307375754758483891369934079273392629587086591744016384 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (30018264380839975574875301720137212957679924231177819528808322625254087357842139478358923390679251653687877379241945684967039636696314793543295872008192 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (2539574492374656976014199320523116224452715311706211916550468527557152539257412914572841723982852519668676400421636262589787777534952537486031 : Int) * (30018264380839975574875301720137212957679924231177819528808322625254087357842139478358923390679251653687877379241945684967039636696314793543295872008192 : Int) = (2539574492374656976014199320523116224452715311706211916550468527557152539257412914572841723982852519668676400421636262589787777534952537486031 : Int) * 1 * 60036528761679951149750603440274425915359848462355639057616645250508174715684278956717846781358503307375754758483891369934079273392629587086591744016384 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS003G033082F04LogY) * q11EdgeS003G033082F04LogP6) / ((1 : Rat) - (q11EdgeS003G033082F04LogY ^ 2)))) = N3.frac (2539574492374656976014199320523116224452715311706211916550468527557152539257412914572841723982852519668676400421636262589787777534952537486031) (30018264380839975574875301720137212957679924231177819528808322625254087357842139478358923390679251653687877379241945684967039636696314793543295872008192) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (6 : Rat) = N3.frac (6) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (6 : Int)
  have hBridge61 : (q11EdgeS003G033082F04LogK : Rat) = (6 : Rat) := by simp only [q11EdgeS003G033082F04LogK, Int.cast_ofNat]
  have hBridge62 : (q11EdgeS003G033082F04LogK : Rat) = N3.frac (6) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (6 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS003G033082F04LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((797968596933 : Int) * 274877906944 - (199492149233 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 274877906944 := rfl
  have hBridge71 : (q11EdgeS003G033082F04LogUp - q11EdgeS003G033082F04LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (797968596932 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (199492149233 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 274877906944 * (797968596932 : Int) = (1 : Int) * 1099511627776 * (199492149233 : Int) := rfl
  have hBridge77 : ((q11EdgeS003G033082F04LogUp - q11EdgeS003G033082F04LogDown) / q11EdgeS003G033082F04LogDown) = N3.frac (1) (797968596932) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (3193277991311505091855492308303230980059801405004808950796609309575783978432671809527456957616046890752470247245601858684278475185 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (30018264380839975574875301720137212957679924231177819528808322625254087357842139478358923390679251653687877379241945684967039636696314793543295872008192 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (1050639253329399145120635560204802453518797348091223683508291291883893057524474881742562318673773807879075708273468098973846387284371017774015355520286720 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-1023612096875070232051896297107963651349629525660802721290176590345946410090360511541158182328358235127537334081874319458741287272 : Int) * 30018264380839975574875301720137212957679924231177819528808322625254087357842139478358923390679251653687877379241945684967039636696314793543295872008192 - (2539574492374656976014199320523116224452715311706211916550468527557152539257412914572841723982852519668676400421636262589787777534952537486031 : Int) * 3193277991311505091855492308303230980059801405004808950796609309575783978432671809527456957616046890752470247245601858684278475185) * (1050639253329399145120635560204802453518797348091223683508291291883893057524474881742562318673773807879075708273468098973846387284371017774015355520286720 : Int) = (-336784662146468629243978792787391057483678413401419780612975838535258023026171334416367976307497085021329119379893697291869496975661069691429134826844749 : Int) * 3193277991311505091855492308303230980059801405004808950796609309575783978432671809527456957616046890752470247245601858684278475185 * 30018264380839975574875301720137212957679924231177819528808322625254087357842139478358923390679251653687877379241945684967039636696314793543295872008192 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS003G033082F04LogY * q11EdgeS003G033082F04LogH0)) - ((2 : Rat) * (((-q11EdgeS003G033082F04LogY) * q11EdgeS003G033082F04LogP6) / ((1 : Rat) - (q11EdgeS003G033082F04LogY ^ 2))))) = N3.frac (-336784662146468629243978792787391057483678413401419780612975838535258023026171334416367976307497085021329119379893697291869496975661069691429134826844749) (1050639253329399145120635560204802453518797348091223683508291291883893057524474881742562318673773807879075708273468098973846387284371017774015355520286720) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (6 : Int) * (693147180559945309417 : Int) * (500000000000000000000 : Int) = (2079441541679835928251 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS003G033082F04LogK : Rat) * L2.lo) = N3.frac (2079441541679835928251) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (1050639253329399145120635560204802453518797348091223683508291291883893057524474881742562318673773807879075708273468098973846387284371017774015355520286720 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (100196767170848764907897525806884999610786185082552307463482979954137140037963379072433692805650120532901354625078973672279967049061872270013366272000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-336784662146468629243978792787391057483678413401419780612975838535258023026171334416367976307497085021329119379893697291869496975661069691429134826844749 : Int) * 500000000000000000000 + (2079441541679835928251 : Int) * 1050639253329399145120635560204802453518797348091223683508291291883893057524474881742562318673773807879075708273468098973846387284371017774015355520286720) * (100196767170848764907897525806884999610786185082552307463482979954137140037963379072433692805650120532901354625078973672279967049061872270013366272000000000000000000000 : Int) = (384588351749306323310065699369268473482280901896829904769982114202237894397277154040551850597107896263435070172611708868518708687779605644488435211262674000987514372419 : Int) * 1050639253329399145120635560204802453518797348091223683508291291883893057524474881742562318673773807879075708273468098973846387284371017774015355520286720 * 500000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS003G033082F04LogY * q11EdgeS003G033082F04LogH0)) - ((2 : Rat) * (((-q11EdgeS003G033082F04LogY) * q11EdgeS003G033082F04LogP6) / ((1 : Rat) - (q11EdgeS003G033082F04LogY ^ 2))))) + ((q11EdgeS003G033082F04LogK : Rat) * L2.lo)) = N3.frac (384588351749306323310065699369268473482280901896829904769982114202237894397277154040551850597107896263435070172611708868518708687779605644488435211262674000987514372419) (100196767170848764907897525806884999610786185082552307463482979954137140037963379072433692805650120532901354625078973672279967049061872270013366272000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (3193277991311505091855492308303230980059801405004808950796609309575783978432671809527456957616046890752470247245601858684278475185 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (30018264380839975574875301720137212957679924231177819528808322625254087357842139478358923390679251653687877379241945684967039636696314793543295872008192 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (1050639253329399145120635560204802453518797348091223683508291291883893057524474881742562318673773807879075708273468098973846387284371017774015355520286720 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-1023612096875070232051896297107963651349629525660802721290176590345946410090360511541158182328358235127537334081874319458741287272 : Int) * 30018264380839975574875301720137212957679924231177819528808322625254087357842139478358923390679251653687877379241945684967039636696314793543295872008192 + (2539574492374656976014199320523116224452715311706211916550468527557152539257412914572841723982852519668676400421636262589787777534952537486031 : Int) * 3193277991311505091855492308303230980059801405004808950796609309575783978432671809527456957616046890752470247245601858684278475185) * (1050639253329399145120635560204802453518797348091223683508291291883893057524474881742562318673773807879075708273468098973846387284371017774015355520286720 : Int) = (-336784661968698414777752804466397105047060277689729708793541004376725226097170656668349072287398164342529443003086349262354958594375925263982457202822579 : Int) * 3193277991311505091855492308303230980059801405004808950796609309575783978432671809527456957616046890752470247245601858684278475185 * 30018264380839975574875301720137212957679924231177819528808322625254087357842139478358923390679251653687877379241945684967039636696314793543295872008192 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS003G033082F04LogY * q11EdgeS003G033082F04LogH0)) + ((2 : Rat) * (((-q11EdgeS003G033082F04LogY) * q11EdgeS003G033082F04LogP6) / ((1 : Rat) - (q11EdgeS003G033082F04LogY ^ 2))))) = N3.frac (-336784661968698414777752804466397105047060277689729708793541004376725226097170656668349072287398164342529443003086349262354958594375925263982457202822579) (1050639253329399145120635560204802453518797348091223683508291291883893057524474881742562318673773807879075708273468098973846387284371017774015355520286720) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (1050639253329399145120635560204802453518797348091223683508291291883893057524474881742562318673773807879075708273468098973846387284371017774015355520286720 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (797968596932 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (1050639253329399145120635560204802453518797348091223683508291291883893057524474881742562318673773807879075708273468098973846387284371017774015355520286720 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-336784661968698414777752804466397105047060277689729708793541004376725226097170656668349072287398164342529443003086349262354958594375925263982457202822579 : Int) * 797968596932 + (1 : Int) * 1050639253329399145120635560204802453518797348091223683508291291883893057524474881742562318673773807879075708273468098973846387284371017774015355520286720) * (1050639253329399145120635560204802453518797348091223683508291291883893057524474881742562318673773807879075708273468098973846387284371017774015355520286720 : Int) = (-336784661967381772421939733760663650766534652763922584778300955880750873124468212013539879190455293733216619369110252186214200764338889458515930238045619 : Int) * 1050639253329399145120635560204802453518797348091223683508291291883893057524474881742562318673773807879075708273468098973846387284371017774015355520286720 * 797968596932 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS003G033082F04LogY * q11EdgeS003G033082F04LogH0)) + ((2 : Rat) * (((-q11EdgeS003G033082F04LogY) * q11EdgeS003G033082F04LogP6) / ((1 : Rat) - (q11EdgeS003G033082F04LogY ^ 2))))) + ((q11EdgeS003G033082F04LogUp - q11EdgeS003G033082F04LogDown) / q11EdgeS003G033082F04LogDown)) = N3.frac (-336784661967381772421939733760663650766534652763922584778300955880750873124468212013539879190455293733216619369110252186214200764338889458515930238045619) (1050639253329399145120635560204802453518797348091223683508291291883893057524474881742562318673773807879075708273468098973846387284371017774015355520286720) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (6 : Int) * (693147180559945309418 : Int) * (250000000000000000000 : Int) = (1039720770839917964127 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS003G033082F04LogK : Rat) * L2.hi) = N3.frac (1039720770839917964127) (250000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (1050639253329399145120635560204802453518797348091223683508291291883893057524474881742562318673773807879075708273468098973846387284371017774015355520286720 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (100196767170848764907897525806884999610786185082552307463482979954137140037963379072433692805650120532901354625078973672279967049061872270013366272000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-336784661967381772421939733760663650766534652763922584778300955880750873124468212013539879190455293733216619369110252186214200764338889458515930238045619 : Int) * 250000000000000000000 + (1039720770839917964127 : Int) * 1050639253329399145120635560204802453518797348091223683508291291883893057524474881742562318673773807879075708273468098973846387284371017774015355520286720) * (100196767170848764907897525806884999610786185082552307463482979954137140037963379072433692805650120532901354625078973672279967049061872270013366272000000000000000000000 : Int) = (384588351766385376886377086864948691376631676089518466262500316673308612399859024134291498983318208208260039838408569368180130507558333064032300692878251327442067226301 : Int) * 1050639253329399145120635560204802453518797348091223683508291291883893057524474881742562318673773807879075708273468098973846387284371017774015355520286720 * 250000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS003G033082F04LogY * q11EdgeS003G033082F04LogH0)) + ((2 : Rat) * (((-q11EdgeS003G033082F04LogY) * q11EdgeS003G033082F04LogP6) / ((1 : Rat) - (q11EdgeS003G033082F04LogY ^ 2))))) + ((q11EdgeS003G033082F04LogUp - q11EdgeS003G033082F04LogDown) / q11EdgeS003G033082F04LogDown)) + ((q11EdgeS003G033082F04LogK : Rat) * L2.hi)) = N3.frac (384588351766385376886377086864948691376631676089518466262500316673308612399859024134291498983318208208260039838408569368180130507558333064032300692878251327442067226301) (100196767170848764907897525806884999610786185082552307463482979954137140037963379072433692805650120532901354625078973672279967049061872270013366272000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (100196767170848764907897525806884999610786185082552307463482979954137140037963379072433692805650120532901354625078973672279967049061872270013366272000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (4220289502300 : Int) * 100196767170848764907897525806884999610786185082552307463482979954137140037963379072433692805650120532901354625078973672279967049061872270013366272000000000000000000000 ≤ (384588351749306323310065699369268473482280901896829904769982114202237894397277154040551850597107896263435070172611708868518708687779605644488435211262674000987514372419 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 38339499779514952068134868120842784100452529058940353742207373979121890116435702847022766779173429102740413640795107464378556985956203536050713536216559070609768710144 rfl
  have hInt115 : (384588351749306323310065699369268473482280901896829904769982114202237894397277154040551850597107896263435070172611708868518708687779605644488435211262674000987514372419 : Int) * 1099511627776 < ((4220289502300 : Int)+1) * 100196767170848764907897525806884999610786185082552307463482979954137140037963379072433692805650120532901354625078973672279967049061872270013366272000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 61857267391333812839762657686042215510333656023611953721275605975015249921527676225410926026476691430160940984283866207901410063105668733962652735783440929390231289855 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS003G033082F04LogY * q11EdgeS003G033082F04LogH0)) - ((2 : Rat) * (((-q11EdgeS003G033082F04LogY) * q11EdgeS003G033082F04LogP6) / ((1 : Rat) - (q11EdgeS003G033082F04LogY ^ 2))))) + ((q11EdgeS003G033082F04LogK : Rat) * L2.lo))) = N3.frac (4220289502300) 1099511627776 := root129_rdn_cert (4220289502300 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (100196767170848764907897525806884999610786185082552307463482979954137140037963379072433692805650120532901354625078973672279967049061872270013366272000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((4220289502488 : Int)-1) * 100196767170848764907897525806884999610786185082552307463482979954137140037963379072433692805650120532901354625078973672279967049061872270013366272000000000000000000000 < (384588351766385376886377086864948691376631676089518466262500316673308612399859024134291498983318208208260039838408569368180130507558333064032300692878251327442067226301 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 80162037394443813511746087613330784212248443076219702347400823183336060491138320573913810453839586100315898884153632683497416011865700169872849160260114328633869336575 rfl
  have hInt119 : (384588351766385376886377086864948691376631676089518466262500316673308612399859024134291498983318208208260039838408569368180130507558333064032300692878251327442067226301 : Int) * 1099511627776 ≤ (4220289502488 : Int) * 100196767170848764907897525806884999610786185082552307463482979954137140037963379072433692805650120532901354625078973672279967049061872270013366272000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 20034729776404951396151438193554215398537742006332605116082156770801079546825058498519882351810534432585455740925340988782551037196172100140517111739885671366130663424 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS003G033082F04LogY * q11EdgeS003G033082F04LogH0)) + ((2 : Rat) * (((-q11EdgeS003G033082F04LogY) * q11EdgeS003G033082F04LogP6) / ((1 : Rat) - (q11EdgeS003G033082F04LogY ^ 2))))) + ((q11EdgeS003G033082F04LogUp - q11EdgeS003G033082F04LogDown) / q11EdgeS003G033082F04LogDown)) + ((q11EdgeS003G033082F04LogK : Rat) * L2.hi))) = N3.frac (4220289502488) 1099511627776 := root129_rup_cert (4220289502488 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS003G033082F04LogPositive.lo = N3.frac (1055072375575) (274877906944) := rfl
  have hBridge122 : q11EdgeS003G033082F04LogPositive.hi = N3.frac (527536187811) (137438953472) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (4220289502300 : Int) * 274877906944 = (1055072375575 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS003G033082F04LogY * q11EdgeS003G033082F04LogH0)) - ((2 : Rat) * (((-q11EdgeS003G033082F04LogY) * q11EdgeS003G033082F04LogP6) / ((1 : Rat) - (q11EdgeS003G033082F04LogY ^ 2))))) + ((q11EdgeS003G033082F04LogK : Rat) * L2.lo))) = q11EdgeS003G033082F04LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (4220289502488 : Int) * 137438953472 = (527536187811 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS003G033082F04LogY * q11EdgeS003G033082F04LogH0)) + ((2 : Rat) * (((-q11EdgeS003G033082F04LogY) * q11EdgeS003G033082F04LogP6) / ((1 : Rat) - (q11EdgeS003G033082F04LogY ^ 2))))) + ((q11EdgeS003G033082F04LogUp - q11EdgeS003G033082F04LogDown) / q11EdgeS003G033082F04LogDown)) + ((q11EdgeS003G033082F04LogK : Rat) * L2.hi))) = q11EdgeS003G033082F04LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS003G033082F04LogValue : QI := ⟨((1055072375575 : Rat) / 274877906944), ((527536187811 : Rat) / 137438953472)⟩
theorem q11EdgeS003G033082F04LogValue_exact : logI q11EdgeS003G033082F04LogArgument = q11EdgeS003G033082F04LogValue := by
  refine q11LogI082_exact q11EdgeS003G033082F04LogArgument q11EdgeS003G033082F04LogK q11EdgeS003G033082F04LogPositive q11EdgeS003G033082F04LogValue q11EdgeS003G033082F04LogK_exact q11EdgeS003G033082F04LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G033082F04LogArgument = N3.frac (79021845652699717528392070562018168366635721) (1701301249461360788202647913398418025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (1701301249461360788202647913398418025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1701301249461360788202647913398418024999999 rfl
  have hInt7 : (0 : Int) * 1701301249461360788202647913398418025000000 < (79021845652699717528392070562018168366635721 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 79021845652699717528392070562018168366635720 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS003G033082F04LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS003G033082F04LogPositive.lo = N3.frac (1055072375575) (274877906944) := rfl
  have hBridge10 : q11EdgeS003G033082F04LogPositive.hi = N3.frac (527536187811) (137438953472) := rfl
  have hBridge11 : q11EdgeS003G033082F04LogValue.lo = N3.frac (1055072375575) (274877906944) := rfl
  have hBridge12 : q11EdgeS003G033082F04LogValue.hi = N3.frac (527536187811) (137438953472) := rfl
  have hInt13 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1055072375575 : Int) * 274877906944 = (1055072375575 : Int) * 274877906944 := rfl
  have hBridge16 : q11EdgeS003G033082F04LogPositive.lo = q11EdgeS003G033082F04LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (527536187811 : Int) * 137438953472 = (527536187811 : Int) * 137438953472 := rfl
  have hBridge20 : q11EdgeS003G033082F04LogPositive.hi = q11EdgeS003G033082F04LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS003G033082F04AtanMagnitude : Rat := ((8869365487218937956061 : Rat) / 596826194825000000000)
def q11EdgeS003G033082F04AtanReduced : Rat := ((596826194825000000000 : Rat) / 8869365487218937956061)
def q11EdgeS003G033082F04AtanRatio : Rat := ((596826194825000000000 : Rat) / 8869365487218937956061)
def q11EdgeS003G033082F04AtanDown : Rat := ((73986954525 : Rat) / 1099511627776)
def q11EdgeS003G033082F04AtanUp : Rat := ((36993477263 : Rat) / 549755813888)
def q11EdgeS003G033082F04AtanIndex : Nat := 0
theorem q11EdgeS003G033082F04AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS003G033082F04AtanArgument = q11EdgeS003G033082F04AtanMagnitude := by
  have hBridge1 : q11EdgeS003G033082F04AtanArgument = N3.frac (8869365487218937956061) (596826194825000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (596826194825000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 596826194824999999999 rfl
  have hInt5 : (0 : Int) * 596826194825000000000 ≤ (8869365487218937956061 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 8869365487218937956061 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS003G033082F04AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS003G033082F04AtanMagnitude = N3.frac (8869365487218937956061) (596826194825000000000) := rfl
  have hInt8 : (596826194825000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (596826194825000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (8869365487218937956061 : Int) * 596826194825000000000 = (8869365487218937956061 : Int) * 596826194825000000000 := rfl
  have hBridge11 : q11EdgeS003G033082F04AtanArgument = q11EdgeS003G033082F04AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS003G033082F04AtanReduced_exact : q11AtanPArg082 q11EdgeS003G033082F04AtanMagnitude = q11EdgeS003G033082F04AtanReduced := by
  have hBridge1 : q11EdgeS003G033082F04AtanMagnitude = N3.frac (8869365487218937956061) (596826194825000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (596826194825000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 596826194824999999999 rfl
  have hInt5 : (1 : Int) * 596826194825000000000 < (8869365487218937956061 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 8272539292393937956060 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS003G033082F04AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (596826194825000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (8869365487218937956061 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (8869365487218937956061 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 596826194825000000000 * (8869365487218937956061 : Int) = (596826194825000000000 : Int) * 1 * (8869365487218937956061 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS003G033082F04AtanMagnitude) = N3.frac (596826194825000000000) (8869365487218937956061) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS003G033082F04AtanReduced = N3.frac (596826194825000000000) (8869365487218937956061) := rfl
  have hInt14 : (8869365487218937956061 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (8869365487218937956061 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (596826194825000000000 : Int) * 8869365487218937956061 = (596826194825000000000 : Int) * 8869365487218937956061 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS003G033082F04AtanMagnitude) = q11EdgeS003G033082F04AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS003G033082F04AtanIndex_exact : atIdx q11EdgeS003G033082F04AtanReduced = q11EdgeS003G033082F04AtanIndex := by
  have hBridge1 : q11EdgeS003G033082F04AtanReduced = N3.frac (596826194825000000000) (8869365487218937956061) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (8869365487218937956061 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 8869365487218937956060 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (596826194825000000000 : Int) * 8 < (1 : Int) * 8869365487218937956061 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4094755928618937956060 rfl
  have hBridge13 : q11EdgeS003G033082F04AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS003G033082F04AtanIndex]
theorem q11EdgeS003G033082F04AtanRatio_exact : (q11EdgeS003G033082F04AtanReduced - (q11EdgeS003G033082F04AtanIndex : Rat) / 4) / (1 + q11EdgeS003G033082F04AtanReduced * ((q11EdgeS003G033082F04AtanIndex : Rat) / 4)) = q11EdgeS003G033082F04AtanRatio := by
  have hBridge1 : q11EdgeS003G033082F04AtanReduced = N3.frac (596826194825000000000) (8869365487218937956061) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS003G033082F04AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS003G033082F04AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS003G033082F04AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS003G033082F04AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (8869365487218937956061 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (8869365487218937956061 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((596826194825000000000 : Int) * 1 - (0 : Int) * 8869365487218937956061) * (8869365487218937956061 : Int) = (596826194825000000000 : Int) * 8869365487218937956061 * 1 := rfl
  have hBridge16 : (q11EdgeS003G033082F04AtanReduced - ((q11EdgeS003G033082F04AtanIndex : Rat) / (4 : Rat))) = N3.frac (596826194825000000000) (8869365487218937956061) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (8869365487218937956061 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (596826194825000000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 8869365487218937956061 * 1 := rfl
  have hBridge22 : (q11EdgeS003G033082F04AtanReduced * ((q11EdgeS003G033082F04AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS003G033082F04AtanReduced * ((q11EdgeS003G033082F04AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (8869365487218937956061 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (8869365487218937956061 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (596826194825000000000 : Int) * 1 * (8869365487218937956061 : Int) = (596826194825000000000 : Int) * 8869365487218937956061 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS003G033082F04AtanReduced - ((q11EdgeS003G033082F04AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS003G033082F04AtanReduced * ((q11EdgeS003G033082F04AtanIndex : Rat) / (4 : Rat))))) = N3.frac (596826194825000000000) (8869365487218937956061) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS003G033082F04AtanRatio = N3.frac (596826194825000000000) (8869365487218937956061) := rfl
  have hInt35 : (8869365487218937956061 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (8869365487218937956061 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (596826194825000000000 : Int) * 8869365487218937956061 = (596826194825000000000 : Int) * 8869365487218937956061 := rfl
  have hBridge38 : ((q11EdgeS003G033082F04AtanReduced - ((q11EdgeS003G033082F04AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS003G033082F04AtanReduced * ((q11EdgeS003G033082F04AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS003G033082F04AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS003G033082F04AtanDown_exact : rdn q11EdgeS003G033082F04AtanRatio = q11EdgeS003G033082F04AtanDown := by
  have hBridge1 : q11EdgeS003G033082F04AtanRatio = N3.frac (596826194825000000000) (8869365487218937956061) := rfl
  have hInt2 : 0 < (8869365487218937956061 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (73986954525 : Int) * 8869365487218937956061 ≤ (596826194825000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2919826185318344873975 rfl
  have hInt4 : (596826194825000000000 : Int) * 1099511627776 < ((73986954525 : Int)+1) * 8869365487218937956061 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5949539301900593082085 rfl
  have hBridge5 : (rdn q11EdgeS003G033082F04AtanRatio) = N3.frac (73986954525) 1099511627776 := root129_rdn_cert (73986954525 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS003G033082F04AtanDown = N3.frac (73986954525) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (73986954525 : Int) * 1099511627776 = (73986954525 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS003G033082F04AtanRatio) = q11EdgeS003G033082F04AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS003G033082F04AtanUp_exact : rup q11EdgeS003G033082F04AtanRatio = q11EdgeS003G033082F04AtanUp := by
  have hBridge1 : q11EdgeS003G033082F04AtanRatio = N3.frac (596826194825000000000) (8869365487218937956061) := rfl
  have hInt2 : 0 < (8869365487218937956061 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((73986954526 : Int)-1) * 8869365487218937956061 < (596826194825000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2919826185318344873974 rfl
  have hInt4 : (596826194825000000000 : Int) * 1099511627776 ≤ (73986954526 : Int) * 8869365487218937956061 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5949539301900593082086 rfl
  have hBridge5 : (rup q11EdgeS003G033082F04AtanRatio) = N3.frac (73986954526) 1099511627776 := root129_rup_cert (73986954526 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS003G033082F04AtanUp = N3.frac (36993477263) (549755813888) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (73986954526 : Int) * 549755813888 = (36993477263 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS003G033082F04AtanRatio) = q11EdgeS003G033082F04AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS003G033082F04AtanH0 : Rat := ((18048540433295061533002508810893181737499729320827378308481559114117328966863494751755389291928102507703670419544086885507 : Rat) / (7 * 2 ^ 400))
def q11EdgeS003G033082F04AtanH1 : Rat := ((14911418431261126949709287432933151955754300347102359093091628890796621189325895953533400974633407 : Rat) / (21 * 2 ^ 320))
def q11EdgeS003G033082F04AtanH2 : Rat := ((12328068003127903595405438874458550105954463320367394141345057699608147807 : Rat) / (35 * 2 ^ 240))
def q11EdgeS003G033082F04AtanH3 : Rat := ((1456373572112682761517866325708192204671920916101 : Rat) / (7 * 2 ^ 160))
def q11EdgeS003G033082F04AtanH4 : Rat := ((1204447035527451014544301 : Rat) / (9 * 2 ^ 80))
def q11EdgeS003G033082F04AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS003G033082F04AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS003G033082F04AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS003G033082F04AtanP1 : Rat := ((5474069439884417975625 : Rat) / (1 * 2 ^ 80))
def q11EdgeS003G033082F04AtanP2 : Rat := ((29965436232676505545124314004358623094140625 : Rat) / (1 * 2 ^ 160))
def q11EdgeS003G033082F04AtanP3 : Rat := ((164032878734099722629502824256817184356456506144291600361572265625 : Rat) / (1 * 2 ^ 240))
def q11EdgeS003G033082F04AtanP4 : Rat := ((897927368614601925370491719373289726025141841911432055406178840589275995581207275390625 : Rat) / (1 * 2 ^ 320))
def q11EdgeS003G033082F04AtanP5 : Rat := ((4915316767769023274429576869075287136685862395635306384900710842025274005858062847036614883403873443603515625 : Rat) / (1 * 2 ^ 400))
def q11EdgeS003G033082F04AtanP6 : Rat := ((26906785305795865022740554708660848706254786198449870762491642778417033050596210814051387581513838877286494076047003269195556640625 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS003G033082F04AtanH6_exact : hsum (-q11EdgeS003G033082F04AtanDown ^ 2) 6 0 = q11EdgeS003G033082F04AtanH6 := by
  have hBridge1 : q11EdgeS003G033082F04AtanDown = N3.frac (73986954525) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (73986954525 : Int) * (73986954525 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (5474069439884417975625 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G033082F04AtanDown * q11EdgeS003G033082F04AtanDown) = N3.frac (5474069439884417975625) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G033082F04AtanDown ^ 2) = (q11EdgeS003G033082F04AtanDown * q11EdgeS003G033082F04AtanDown) := pow_two q11EdgeS003G033082F04AtanDown
  have hBridge8 : (q11EdgeS003G033082F04AtanDown ^ 2) = N3.frac (5474069439884417975625) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G033082F04AtanDown ^ 2)) = N3.frac (-5474069439884417975625) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (5474069439884417975625) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G033082F04AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS003G033082F04AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS003G033082F04AtanH5_exact : hsum (-q11EdgeS003G033082F04AtanDown ^ 2) 5 1 = q11EdgeS003G033082F04AtanH5 := by
  have hBridge1 : q11EdgeS003G033082F04AtanDown = N3.frac (73986954525) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (73986954525 : Int) * (73986954525 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (5474069439884417975625 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G033082F04AtanDown * q11EdgeS003G033082F04AtanDown) = N3.frac (5474069439884417975625) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G033082F04AtanDown ^ 2) = (q11EdgeS003G033082F04AtanDown * q11EdgeS003G033082F04AtanDown) := pow_two q11EdgeS003G033082F04AtanDown
  have hBridge8 : (q11EdgeS003G033082F04AtanDown ^ 2) = N3.frac (5474069439884417975625) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G033082F04AtanDown ^ 2)) = N3.frac (-5474069439884417975625) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (5474069439884417975625) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G033082F04AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G033082F04AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-5474069439884417975625 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS003G033082F04AtanDown ^ 2)) * q11EdgeS003G033082F04AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS003G033082F04AtanDown ^ 2)) * q11EdgeS003G033082F04AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS003G033082F04AtanDown ^ 2)) * q11EdgeS003G033082F04AtanH6)) = q11EdgeS003G033082F04AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G033082F04AtanDown ^ 2) 5 0 q11EdgeS003G033082F04AtanH6 q11EdgeS003G033082F04AtanH5 q11EdgeS003G033082F04AtanH6_exact hBridge33
private theorem root158SharedFracBridge_2f2039ddd6583776 : q11EdgeS003G033082F04AtanH4 = N3.frac (1204447035527451014544301) (((9 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS003G033082F04AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G033082F04AtanH4_exact : hsum (-q11EdgeS003G033082F04AtanDown ^ 2) 4 2 = q11EdgeS003G033082F04AtanH4 := by
  have hBridge1 : q11EdgeS003G033082F04AtanDown = N3.frac (73986954525) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (73986954525 : Int) * (73986954525 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (5474069439884417975625 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G033082F04AtanDown * q11EdgeS003G033082F04AtanDown) = N3.frac (5474069439884417975625) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G033082F04AtanDown ^ 2) = (q11EdgeS003G033082F04AtanDown * q11EdgeS003G033082F04AtanDown) := pow_two q11EdgeS003G033082F04AtanDown
  have hBridge8 : (q11EdgeS003G033082F04AtanDown ^ 2) = N3.frac (5474069439884417975625) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G033082F04AtanDown ^ 2)) = N3.frac (-5474069439884417975625) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (5474069439884417975625) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G033082F04AtanH4 = N3.frac (1204447035527451014544301) (((9 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_2f2039ddd6583776
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G033082F04AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt23 : (-5474069439884417975625 : Int) * (1 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (-497642676353128906875 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS003G033082F04AtanDown ^ 2)) * q11EdgeS003G033082F04AtanH5) = N3.frac (-497642676353128906875) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt27 : (((9 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt28 : ((1 : Int) * ((1 * 2 ^ 80 : Nat) : Int) + (-497642676353128906875 : Int) * 9) * (((9 * 2 ^ 80 : Nat) : Int) : Int) = (1204447035527451014544301 : Int) * 9 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS003G033082F04AtanDown ^ 2)) * q11EdgeS003G033082F04AtanH5)) = N3.frac (1204447035527451014544301) (((9 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((9 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt31 : (((9 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt32 : (1204447035527451014544301 : Int) * ((9 * 2 ^ 80 : Nat) : Int) = (1204447035527451014544301 : Int) * ((9 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS003G033082F04AtanDown ^ 2)) * q11EdgeS003G033082F04AtanH5)) = q11EdgeS003G033082F04AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G033082F04AtanDown ^ 2) 4 1 q11EdgeS003G033082F04AtanH5 q11EdgeS003G033082F04AtanH4 q11EdgeS003G033082F04AtanH5_exact hBridge33
private theorem root158SharedFracBridge_360fb03d54af1e82 : q11EdgeS003G033082F04AtanH3 = N3.frac (1456373572112682761517866325708192204671920916101) (((7 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS003G033082F04AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G033082F04AtanH3_exact : hsum (-q11EdgeS003G033082F04AtanDown ^ 2) 3 3 = q11EdgeS003G033082F04AtanH3 := by
  have hBridge1 : q11EdgeS003G033082F04AtanDown = N3.frac (73986954525) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (73986954525 : Int) * (73986954525 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (5474069439884417975625 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G033082F04AtanDown * q11EdgeS003G033082F04AtanDown) = N3.frac (5474069439884417975625) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G033082F04AtanDown ^ 2) = (q11EdgeS003G033082F04AtanDown * q11EdgeS003G033082F04AtanDown) := pow_two q11EdgeS003G033082F04AtanDown
  have hBridge8 : (q11EdgeS003G033082F04AtanDown ^ 2) = N3.frac (5474069439884417975625) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G033082F04AtanDown ^ 2)) = N3.frac (-5474069439884417975625) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (5474069439884417975625) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G033082F04AtanH3 = N3.frac (1456373572112682761517866325708192204671920916101) (((7 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_360fb03d54af1e82
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G033082F04AtanH4 = N3.frac (1204447035527451014544301) (((9 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_2f2039ddd6583776
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((9 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt22 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt23 : (-5474069439884417975625 : Int) * (1204447035527451014544301 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (-732580745460022383688358144012973569144518125 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((9 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G033082F04AtanDown ^ 2)) * q11EdgeS003G033082F04AtanH4) = N3.frac (-732580745460022383688358144012973569144518125) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt27 : (((7 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 7 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6)
  have hInt28 : ((1 : Int) * ((1 * 2 ^ 160 : Nat) : Int) + (-732580745460022383688358144012973569144518125 : Int) * 7) * (((7 * 2 ^ 160 : Nat) : Int) : Int) = (1456373572112682761517866325708192204671920916101 : Int) * 7 * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS003G033082F04AtanDown ^ 2)) * q11EdgeS003G033082F04AtanH4)) = N3.frac (1456373572112682761517866325708192204671920916101) (((7 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((7 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 7 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6)
  have hInt31 : (((7 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 7 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6)
  have hInt32 : (1456373572112682761517866325708192204671920916101 : Int) * ((7 * 2 ^ 160 : Nat) : Int) = (1456373572112682761517866325708192204671920916101 : Int) * ((7 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS003G033082F04AtanDown ^ 2)) * q11EdgeS003G033082F04AtanH4)) = q11EdgeS003G033082F04AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G033082F04AtanDown ^ 2) 3 2 q11EdgeS003G033082F04AtanH4 q11EdgeS003G033082F04AtanH3 q11EdgeS003G033082F04AtanH4_exact hBridge33
private theorem root158SharedFracBridge_4ba68fde6886fa57 : q11EdgeS003G033082F04AtanH2 = N3.frac (12328068003127903595405438874458550105954463320367394141345057699608147807) (((35 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS003G033082F04AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G033082F04AtanH2_exact : hsum (-q11EdgeS003G033082F04AtanDown ^ 2) 2 4 = q11EdgeS003G033082F04AtanH2 := by
  have hBridge1 : q11EdgeS003G033082F04AtanDown = N3.frac (73986954525) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (73986954525 : Int) * (73986954525 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (5474069439884417975625 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G033082F04AtanDown * q11EdgeS003G033082F04AtanDown) = N3.frac (5474069439884417975625) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G033082F04AtanDown ^ 2) = (q11EdgeS003G033082F04AtanDown * q11EdgeS003G033082F04AtanDown) := pow_two q11EdgeS003G033082F04AtanDown
  have hBridge8 : (q11EdgeS003G033082F04AtanDown ^ 2) = N3.frac (5474069439884417975625) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G033082F04AtanDown ^ 2)) = N3.frac (-5474069439884417975625) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (5474069439884417975625) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G033082F04AtanH2 = N3.frac (12328068003127903595405438874458550105954463320367394141345057699608147807) (((35 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_4ba68fde6886fa57
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G033082F04AtanH3 = N3.frac (1456373572112682761517866325708192204671920916101) (((7 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_360fb03d54af1e82
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((7 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 7 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6)
  have hInt22 : (((7 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 7 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6)
  have hInt23 : (-5474069439884417975625 : Int) * (1456373572112682761517866325708192204671920916101 : Int) * (((7 * 2 ^ 240 : Nat) : Int) : Int) = (-7972290064157342335528726148375900967584791552387713101237141888038125 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((7 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G033082F04AtanDown ^ 2)) * q11EdgeS003G033082F04AtanH3) = N3.frac (-7972290064157342335528726148375900967584791552387713101237141888038125) (((7 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((7 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 7 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6)
  have hInt27 : (((35 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 35 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 34)
  have hInt28 : ((1 : Int) * ((7 * 2 ^ 240 : Nat) : Int) + (-7972290064157342335528726148375900967584791552387713101237141888038125 : Int) * 5) * (((35 * 2 ^ 240 : Nat) : Int) : Int) = (12328068003127903595405438874458550105954463320367394141345057699608147807 : Int) * 5 * ((7 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS003G033082F04AtanDown ^ 2)) * q11EdgeS003G033082F04AtanH3)) = N3.frac (12328068003127903595405438874458550105954463320367394141345057699608147807) (((35 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((35 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 35 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 34)
  have hInt31 : (((35 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 35 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 34)
  have hInt32 : (12328068003127903595405438874458550105954463320367394141345057699608147807 : Int) * ((35 * 2 ^ 240 : Nat) : Int) = (12328068003127903595405438874458550105954463320367394141345057699608147807 : Int) * ((35 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS003G033082F04AtanDown ^ 2)) * q11EdgeS003G033082F04AtanH3)) = q11EdgeS003G033082F04AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G033082F04AtanDown ^ 2) 2 3 q11EdgeS003G033082F04AtanH3 q11EdgeS003G033082F04AtanH2 q11EdgeS003G033082F04AtanH3_exact hBridge33
private theorem root158SharedFracBridge_d4fc659d05810036 : q11EdgeS003G033082F04AtanH1 = N3.frac (14911418431261126949709287432933151955754300347102359093091628890796621189325895953533400974633407) (((21 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS003G033082F04AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G033082F04AtanH1_exact : hsum (-q11EdgeS003G033082F04AtanDown ^ 2) 1 5 = q11EdgeS003G033082F04AtanH1 := by
  have hBridge1 : q11EdgeS003G033082F04AtanDown = N3.frac (73986954525) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (73986954525 : Int) * (73986954525 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (5474069439884417975625 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G033082F04AtanDown * q11EdgeS003G033082F04AtanDown) = N3.frac (5474069439884417975625) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G033082F04AtanDown ^ 2) = (q11EdgeS003G033082F04AtanDown * q11EdgeS003G033082F04AtanDown) := pow_two q11EdgeS003G033082F04AtanDown
  have hBridge8 : (q11EdgeS003G033082F04AtanDown ^ 2) = N3.frac (5474069439884417975625) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G033082F04AtanDown ^ 2)) = N3.frac (-5474069439884417975625) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (5474069439884417975625) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G033082F04AtanH1 = N3.frac (14911418431261126949709287432933151955754300347102359093091628890796621189325895953533400974633407) (((21 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_d4fc659d05810036
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G033082F04AtanH2 = N3.frac (12328068003127903595405438874458550105954463320367394141345057699608147807) (((35 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_4ba68fde6886fa57
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((35 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 35 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 34)
  have hInt22 : (((7 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 7 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6)
  have hInt23 : (-5474069439884417975625 : Int) * (12328068003127903595405438874458550105954463320367394141345057699608147807 : Int) * (((7 * 2 ^ 320 : Nat) : Int) : Int) = (-13496940061747875685288170084570948821543769798070098845887454652972297046195965542444544640875 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((35 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G033082F04AtanDown ^ 2)) * q11EdgeS003G033082F04AtanH2) = N3.frac (-13496940061747875685288170084570948821543769798070098845887454652972297046195965542444544640875) (((7 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((7 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 7 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6)
  have hInt27 : (((21 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 21 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 20)
  have hInt28 : ((1 : Int) * ((7 * 2 ^ 320 : Nat) : Int) + (-13496940061747875685288170084570948821543769798070098845887454652972297046195965542444544640875 : Int) * 3) * (((21 * 2 ^ 320 : Nat) : Int) : Int) = (14911418431261126949709287432933151955754300347102359093091628890796621189325895953533400974633407 : Int) * 3 * ((7 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS003G033082F04AtanDown ^ 2)) * q11EdgeS003G033082F04AtanH2)) = N3.frac (14911418431261126949709287432933151955754300347102359093091628890796621189325895953533400974633407) (((21 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((21 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 21 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 20)
  have hInt31 : (((21 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 21 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 20)
  have hInt32 : (14911418431261126949709287432933151955754300347102359093091628890796621189325895953533400974633407 : Int) * ((21 * 2 ^ 320 : Nat) : Int) = (14911418431261126949709287432933151955754300347102359093091628890796621189325895953533400974633407 : Int) * ((21 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS003G033082F04AtanDown ^ 2)) * q11EdgeS003G033082F04AtanH2)) = q11EdgeS003G033082F04AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G033082F04AtanDown ^ 2) 1 4 q11EdgeS003G033082F04AtanH2 q11EdgeS003G033082F04AtanH1 q11EdgeS003G033082F04AtanH2_exact hBridge33
private theorem root158SharedFracBridge_22bdef54e4155978 : q11EdgeS003G033082F04AtanH0 = N3.frac (18048540433295061533002508810893181737499729320827378308481559114117328966863494751755389291928102507703670419544086885507) (((7 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS003G033082F04AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G033082F04AtanH0_exact : hsum (-q11EdgeS003G033082F04AtanDown ^ 2) 0 6 = q11EdgeS003G033082F04AtanH0 := by
  have hBridge1 : q11EdgeS003G033082F04AtanDown = N3.frac (73986954525) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (73986954525 : Int) * (73986954525 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (5474069439884417975625 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G033082F04AtanDown * q11EdgeS003G033082F04AtanDown) = N3.frac (5474069439884417975625) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G033082F04AtanDown ^ 2) = (q11EdgeS003G033082F04AtanDown * q11EdgeS003G033082F04AtanDown) := pow_two q11EdgeS003G033082F04AtanDown
  have hBridge8 : (q11EdgeS003G033082F04AtanDown ^ 2) = N3.frac (5474069439884417975625) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G033082F04AtanDown ^ 2)) = N3.frac (-5474069439884417975625) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (5474069439884417975625) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G033082F04AtanH0 = N3.frac (18048540433295061533002508810893181737499729320827378308481559114117328966863494751755389291928102507703670419544086885507) (((7 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_22bdef54e4155978
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G033082F04AtanH1 = N3.frac (14911418431261126949709287432933151955754300347102359093091628890796621189325895953533400974633407) (((21 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_d4fc659d05810036
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((21 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 21 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 20)
  have hInt22 : (((7 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 7 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6)
  have hInt23 : (-5474069439884417975625 : Int) * (14911418431261126949709287432933151955754300347102359093091628890796621189325895953533400974633407 : Int) * (((7 * 2 ^ 400 : Nat) : Int) : Int) = (-27208713313298594588925393127901382808211228977186281333056381667204387254393610652128181032862312347651784265145568125 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((21 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G033082F04AtanDown ^ 2)) * q11EdgeS003G033082F04AtanH1) = N3.frac (-27208713313298594588925393127901382808211228977186281333056381667204387254393610652128181032862312347651784265145568125) (((7 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((7 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 7 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6)
  have hInt27 : (((7 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 7 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6)
  have hInt28 : ((1 : Int) * ((7 * 2 ^ 400 : Nat) : Int) + (-27208713313298594588925393127901382808211228977186281333056381667204387254393610652128181032862312347651784265145568125 : Int) * 1) * (((7 * 2 ^ 400 : Nat) : Int) : Int) = (18048540433295061533002508810893181737499729320827378308481559114117328966863494751755389291928102507703670419544086885507 : Int) * 1 * ((7 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS003G033082F04AtanDown ^ 2)) * q11EdgeS003G033082F04AtanH1)) = N3.frac (18048540433295061533002508810893181737499729320827378308481559114117328966863494751755389291928102507703670419544086885507) (((7 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((7 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 7 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6)
  have hInt31 : (((7 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 7 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6)
  have hInt32 : (18048540433295061533002508810893181737499729320827378308481559114117328966863494751755389291928102507703670419544086885507 : Int) * ((7 * 2 ^ 400 : Nat) : Int) = (18048540433295061533002508810893181737499729320827378308481559114117328966863494751755389291928102507703670419544086885507 : Int) * ((7 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS003G033082F04AtanDown ^ 2)) * q11EdgeS003G033082F04AtanH1)) = q11EdgeS003G033082F04AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G033082F04AtanDown ^ 2) 0 5 q11EdgeS003G033082F04AtanH1 q11EdgeS003G033082F04AtanH0 q11EdgeS003G033082F04AtanH1_exact hBridge33
theorem q11EdgeS003G033082F04AtanP0_exact : (q11EdgeS003G033082F04AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS003G033082F04AtanP0 := by
  have hBridge1 : q11EdgeS003G033082F04AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS003G033082F04AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_7065ab691df4481d : q11EdgeS003G033082F04AtanP1 = N3.frac (5474069439884417975625) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS003G033082F04AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G033082F04AtanP1_exact : (q11EdgeS003G033082F04AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS003G033082F04AtanP1 := by
  have hBridge1 : q11EdgeS003G033082F04AtanP1 = N3.frac (5474069439884417975625) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_7065ab691df4481d
  have hBridge2 : q11EdgeS003G033082F04AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS003G033082F04AtanDown = N3.frac (73986954525) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (73986954525 : Int) * (73986954525 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (5474069439884417975625 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G033082F04AtanDown * q11EdgeS003G033082F04AtanDown) = N3.frac (5474069439884417975625) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G033082F04AtanDown ^ 2) = (q11EdgeS003G033082F04AtanDown * q11EdgeS003G033082F04AtanDown) := pow_two q11EdgeS003G033082F04AtanDown
  have hBridge10 : (q11EdgeS003G033082F04AtanDown ^ 2) = N3.frac (5474069439884417975625) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (5474069439884417975625 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (5474069439884417975625 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G033082F04AtanP0 * (q11EdgeS003G033082F04AtanDown ^ 2)) = N3.frac (5474069439884417975625) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (5474069439884417975625 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (5474069439884417975625 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G033082F04AtanP0 * (q11EdgeS003G033082F04AtanDown ^ 2)) = q11EdgeS003G033082F04AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G033082F04AtanDown ^ 2) 0 q11EdgeS003G033082F04AtanP0 q11EdgeS003G033082F04AtanP1 q11EdgeS003G033082F04AtanP0_exact hBridge19
private theorem root158SharedFracBridge_e58d93e370c0d63b : q11EdgeS003G033082F04AtanP2 = N3.frac (29965436232676505545124314004358623094140625) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS003G033082F04AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G033082F04AtanP2_exact : (q11EdgeS003G033082F04AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS003G033082F04AtanP2 := by
  have hBridge1 : q11EdgeS003G033082F04AtanP2 = N3.frac (29965436232676505545124314004358623094140625) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_e58d93e370c0d63b
  have hBridge2 : q11EdgeS003G033082F04AtanP1 = N3.frac (5474069439884417975625) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_7065ab691df4481d
  have hBridge3 : q11EdgeS003G033082F04AtanDown = N3.frac (73986954525) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (73986954525 : Int) * (73986954525 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (5474069439884417975625 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G033082F04AtanDown * q11EdgeS003G033082F04AtanDown) = N3.frac (5474069439884417975625) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G033082F04AtanDown ^ 2) = (q11EdgeS003G033082F04AtanDown * q11EdgeS003G033082F04AtanDown) := pow_two q11EdgeS003G033082F04AtanDown
  have hBridge10 : (q11EdgeS003G033082F04AtanDown ^ 2) = N3.frac (5474069439884417975625) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (5474069439884417975625 : Int) * (5474069439884417975625 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (29965436232676505545124314004358623094140625 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G033082F04AtanP1 * (q11EdgeS003G033082F04AtanDown ^ 2)) = N3.frac (29965436232676505545124314004358623094140625) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (29965436232676505545124314004358623094140625 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (29965436232676505545124314004358623094140625 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G033082F04AtanP1 * (q11EdgeS003G033082F04AtanDown ^ 2)) = q11EdgeS003G033082F04AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G033082F04AtanDown ^ 2) 1 q11EdgeS003G033082F04AtanP1 q11EdgeS003G033082F04AtanP2 q11EdgeS003G033082F04AtanP1_exact hBridge19
private theorem root158SharedFracBridge_7808996f74fc8ecb : q11EdgeS003G033082F04AtanP3 = N3.frac (164032878734099722629502824256817184356456506144291600361572265625) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS003G033082F04AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G033082F04AtanP3_exact : (q11EdgeS003G033082F04AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS003G033082F04AtanP3 := by
  have hBridge1 : q11EdgeS003G033082F04AtanP3 = N3.frac (164032878734099722629502824256817184356456506144291600361572265625) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_7808996f74fc8ecb
  have hBridge2 : q11EdgeS003G033082F04AtanP2 = N3.frac (29965436232676505545124314004358623094140625) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_e58d93e370c0d63b
  have hBridge3 : q11EdgeS003G033082F04AtanDown = N3.frac (73986954525) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (73986954525 : Int) * (73986954525 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (5474069439884417975625 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G033082F04AtanDown * q11EdgeS003G033082F04AtanDown) = N3.frac (5474069439884417975625) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G033082F04AtanDown ^ 2) = (q11EdgeS003G033082F04AtanDown * q11EdgeS003G033082F04AtanDown) := pow_two q11EdgeS003G033082F04AtanDown
  have hBridge10 : (q11EdgeS003G033082F04AtanDown ^ 2) = N3.frac (5474069439884417975625) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (29965436232676505545124314004358623094140625 : Int) * (5474069439884417975625 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (164032878734099722629502824256817184356456506144291600361572265625 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G033082F04AtanP2 * (q11EdgeS003G033082F04AtanDown ^ 2)) = N3.frac (164032878734099722629502824256817184356456506144291600361572265625) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (164032878734099722629502824256817184356456506144291600361572265625 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (164032878734099722629502824256817184356456506144291600361572265625 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G033082F04AtanP2 * (q11EdgeS003G033082F04AtanDown ^ 2)) = q11EdgeS003G033082F04AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G033082F04AtanDown ^ 2) 2 q11EdgeS003G033082F04AtanP2 q11EdgeS003G033082F04AtanP3 q11EdgeS003G033082F04AtanP2_exact hBridge19
private theorem root158SharedFracBridge_cd2fdb02d9e9f058 : q11EdgeS003G033082F04AtanP4 = N3.frac (897927368614601925370491719373289726025141841911432055406178840589275995581207275390625) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS003G033082F04AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G033082F04AtanP4_exact : (q11EdgeS003G033082F04AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS003G033082F04AtanP4 := by
  have hBridge1 : q11EdgeS003G033082F04AtanP4 = N3.frac (897927368614601925370491719373289726025141841911432055406178840589275995581207275390625) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_cd2fdb02d9e9f058
  have hBridge2 : q11EdgeS003G033082F04AtanP3 = N3.frac (164032878734099722629502824256817184356456506144291600361572265625) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_7808996f74fc8ecb
  have hBridge3 : q11EdgeS003G033082F04AtanDown = N3.frac (73986954525) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (73986954525 : Int) * (73986954525 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (5474069439884417975625 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G033082F04AtanDown * q11EdgeS003G033082F04AtanDown) = N3.frac (5474069439884417975625) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G033082F04AtanDown ^ 2) = (q11EdgeS003G033082F04AtanDown * q11EdgeS003G033082F04AtanDown) := pow_two q11EdgeS003G033082F04AtanDown
  have hBridge10 : (q11EdgeS003G033082F04AtanDown ^ 2) = N3.frac (5474069439884417975625) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (164032878734099722629502824256817184356456506144291600361572265625 : Int) * (5474069439884417975625 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (897927368614601925370491719373289726025141841911432055406178840589275995581207275390625 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G033082F04AtanP3 * (q11EdgeS003G033082F04AtanDown ^ 2)) = N3.frac (897927368614601925370491719373289726025141841911432055406178840589275995581207275390625) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (897927368614601925370491719373289726025141841911432055406178840589275995581207275390625 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (897927368614601925370491719373289726025141841911432055406178840589275995581207275390625 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G033082F04AtanP3 * (q11EdgeS003G033082F04AtanDown ^ 2)) = q11EdgeS003G033082F04AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G033082F04AtanDown ^ 2) 3 q11EdgeS003G033082F04AtanP3 q11EdgeS003G033082F04AtanP4 q11EdgeS003G033082F04AtanP3_exact hBridge19
private theorem root158SharedFracBridge_1e3bd7b714d59f7e : q11EdgeS003G033082F04AtanP5 = N3.frac (4915316767769023274429576869075287136685862395635306384900710842025274005858062847036614883403873443603515625) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS003G033082F04AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G033082F04AtanP5_exact : (q11EdgeS003G033082F04AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS003G033082F04AtanP5 := by
  have hBridge1 : q11EdgeS003G033082F04AtanP5 = N3.frac (4915316767769023274429576869075287136685862395635306384900710842025274005858062847036614883403873443603515625) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_1e3bd7b714d59f7e
  have hBridge2 : q11EdgeS003G033082F04AtanP4 = N3.frac (897927368614601925370491719373289726025141841911432055406178840589275995581207275390625) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_cd2fdb02d9e9f058
  have hBridge3 : q11EdgeS003G033082F04AtanDown = N3.frac (73986954525) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (73986954525 : Int) * (73986954525 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (5474069439884417975625 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G033082F04AtanDown * q11EdgeS003G033082F04AtanDown) = N3.frac (5474069439884417975625) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G033082F04AtanDown ^ 2) = (q11EdgeS003G033082F04AtanDown * q11EdgeS003G033082F04AtanDown) := pow_two q11EdgeS003G033082F04AtanDown
  have hBridge10 : (q11EdgeS003G033082F04AtanDown ^ 2) = N3.frac (5474069439884417975625) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (897927368614601925370491719373289726025141841911432055406178840589275995581207275390625 : Int) * (5474069439884417975625 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (4915316767769023274429576869075287136685862395635306384900710842025274005858062847036614883403873443603515625 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G033082F04AtanP4 * (q11EdgeS003G033082F04AtanDown ^ 2)) = N3.frac (4915316767769023274429576869075287136685862395635306384900710842025274005858062847036614883403873443603515625) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (4915316767769023274429576869075287136685862395635306384900710842025274005858062847036614883403873443603515625 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (4915316767769023274429576869075287136685862395635306384900710842025274005858062847036614883403873443603515625 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G033082F04AtanP4 * (q11EdgeS003G033082F04AtanDown ^ 2)) = q11EdgeS003G033082F04AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G033082F04AtanDown ^ 2) 4 q11EdgeS003G033082F04AtanP4 q11EdgeS003G033082F04AtanP5 q11EdgeS003G033082F04AtanP4_exact hBridge19
private theorem root158SharedFracBridge_eabb12344406be45 : q11EdgeS003G033082F04AtanP6 = N3.frac (26906785305795865022740554708660848706254786198449870762491642778417033050596210814051387581513838877286494076047003269195556640625) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS003G033082F04AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G033082F04AtanP6_exact : (q11EdgeS003G033082F04AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS003G033082F04AtanP6 := by
  have hBridge1 : q11EdgeS003G033082F04AtanP6 = N3.frac (26906785305795865022740554708660848706254786198449870762491642778417033050596210814051387581513838877286494076047003269195556640625) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_eabb12344406be45
  have hBridge2 : q11EdgeS003G033082F04AtanP5 = N3.frac (4915316767769023274429576869075287136685862395635306384900710842025274005858062847036614883403873443603515625) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_1e3bd7b714d59f7e
  have hBridge3 : q11EdgeS003G033082F04AtanDown = N3.frac (73986954525) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (73986954525 : Int) * (73986954525 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (5474069439884417975625 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G033082F04AtanDown * q11EdgeS003G033082F04AtanDown) = N3.frac (5474069439884417975625) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G033082F04AtanDown ^ 2) = (q11EdgeS003G033082F04AtanDown * q11EdgeS003G033082F04AtanDown) := pow_two q11EdgeS003G033082F04AtanDown
  have hBridge10 : (q11EdgeS003G033082F04AtanDown ^ 2) = N3.frac (5474069439884417975625) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (4915316767769023274429576869075287136685862395635306384900710842025274005858062847036614883403873443603515625 : Int) * (5474069439884417975625 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (26906785305795865022740554708660848706254786198449870762491642778417033050596210814051387581513838877286494076047003269195556640625 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G033082F04AtanP5 * (q11EdgeS003G033082F04AtanDown ^ 2)) = N3.frac (26906785305795865022740554708660848706254786198449870762491642778417033050596210814051387581513838877286494076047003269195556640625) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (26906785305795865022740554708660848706254786198449870762491642778417033050596210814051387581513838877286494076047003269195556640625 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (26906785305795865022740554708660848706254786198449870762491642778417033050596210814051387581513838877286494076047003269195556640625 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G033082F04AtanP5 * (q11EdgeS003G033082F04AtanDown ^ 2)) = q11EdgeS003G033082F04AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G033082F04AtanDown ^ 2) 5 q11EdgeS003G033082F04AtanP5 q11EdgeS003G033082F04AtanP6 q11EdgeS003G033082F04AtanP5_exact hBridge19
def q11EdgeS003G033082F04AtanSeries : QI := ⟨((20986510999177769374057576763460049969838672047253791965875616414489996530344538670712473038222284792315464358457771115033353211694541009777126943712062375525 : Rat) / (91 * 2 ^ 520)), ((20986510999461876362651743730512156505359019622584630682949422185533170166017946648944532908027463559159658220431102773385897630779343742535697205445930875291 : Rat) / (91 * 2 ^ 520))⟩
def q11EdgeS003G033082F04AtanShifted : QI := ⟨((20986510999177769374057576763460049969838672047253791965875616414489996530344538670712473038222284792315464358457771115033353211694541009777126943712062375525 : Rat) / (91 * 2 ^ 520)), ((20986510999461876362651743730512156505359019622584630682949422185533170166017946648944532908027463559159658220431102773385897630779343742535697205445930875291 : Rat) / (91 * 2 ^ 520))⟩
def q11EdgeS003G033082F04AtanPositive : QI := ⟨((44789222828621972496133041838968134996352466373219238827556538519790291606726770422122391231166950636765625611866238563309676386334826780411849808233770823899267838589937493 : Rat) / (8678436279296875 * 2 ^ 520)), ((44789222828649067050095359156428368708136708050228998317951378979788019536443896163622937776579791052596435794458994126054759177656234539883935333174624327720961315403847851 : Rat) / (8678436279296875 * 2 ^ 520))⟩
def q11EdgeS003G033082F04AtanValue : QI := ⟨((1653233241301 : Rat) / 1099511627776), ((1653233241303 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_35e8d6807bbf73d2 : q11EdgeS003G033082F04AtanSeries.lo = N3.frac (20986510999177769374057576763460049969838672047253791965875616414489996530344538670712473038222284792315464358457771115033353211694541009777126943712062375525) (((91 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G033082F04AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_92e395990d325bb2 : q11EdgeS003G033082F04AtanSeries.hi = N3.frac (20986510999461876362651743730512156505359019622584630682949422185533170166017946648944532908027463559159658220431102773385897630779343742535697205445930875291) (((91 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G033082F04AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G033082F04AtanSeries_exact : atser q11EdgeS003G033082F04AtanRatio = q11EdgeS003G033082F04AtanSeries := by
  refine q11Atser082_exact q11EdgeS003G033082F04AtanRatio q11EdgeS003G033082F04AtanDown q11EdgeS003G033082F04AtanUp q11EdgeS003G033082F04AtanH0 q11EdgeS003G033082F04AtanP6 q11EdgeS003G033082F04AtanSeries
    q11EdgeS003G033082F04AtanDown_exact q11EdgeS003G033082F04AtanUp_exact q11EdgeS003G033082F04AtanH0_exact q11EdgeS003G033082F04AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G033082F04AtanDown = N3.frac (73986954525) (1099511627776) := rfl
  have hBridge5 : q11EdgeS003G033082F04AtanUp = N3.frac (36993477263) (549755813888) := rfl
  have hBridge6 : q11EdgeS003G033082F04AtanH0 = N3.frac (18048540433295061533002508810893181737499729320827378308481559114117328966863494751755389291928102507703670419544086885507) (((7 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_22bdef54e4155978
  have hBridge7 : q11EdgeS003G033082F04AtanP6 = N3.frac (26906785305795865022740554708660848706254786198449870762491642778417033050596210814051387581513838877286494076047003269195556640625) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_eabb12344406be45
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt10 : (0 : Int) * 1099511627776 ≤ (73986954525 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 73986954525 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS003G033082F04AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((7 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 7 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6)
  have hInt14 : (((7 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 7 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6)
  have hInt15 : (73986954525 : Int) * (18048540433295061533002508810893181737499729320827378308481559114117328966863494751755389291928102507703670419544086885507 : Int) * (((7 * 2 ^ 440 : Nat) : Int) : Int) = (1335356540280825513549333406102465661844952960459864374284596535977298103785794618080702151465556469807009925506396027630655290569175 : Int) * 1099511627776 * ((7 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS003G033082F04AtanDown * q11EdgeS003G033082F04AtanH0) = N3.frac (1335356540280825513549333406102465661844952960459864374284596535977298103785794618080702151465556469807009925506396027630655290569175) (((7 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (73986954525 : Int) * (26906785305795865022740554708660848706254786198449870762491642778417033050596210814051387581513838877286494076047003269195556640625 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (1990751100833856884370543512102964836877577949528308213596596249939285675799883873636533244006614127671972892601171522640497982501983642578125 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS003G033082F04AtanDown * q11EdgeS003G033082F04AtanP6) = N3.frac (1990751100833856884370543512102964836877577949528308213596596249939285675799883873636533244006614127671972892601171522640497982501983642578125) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1990751100833856884370543512102964836877577949528308213596596249939285675799883873636533244006614127671972892601171522640497982501983642578125 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (1990751100833856884370543512102964836877577949528308213596596249939285675799883873636533244006614127671972892601171522640497982501983642578125 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS003G033082F04AtanDown * q11EdgeS003G033082F04AtanP6) / (13 : Rat)) = N3.frac (1990751100833856884370543512102964836877577949528308213596596249939285675799883873636533244006614127671972892601171522640497982501983642578125) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((7 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 7 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6)
  have hInt30 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((91 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 91 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 90)
  have hInt32 : ((1335356540280825513549333406102465661844952960459864374284596535977298103785794618080702151465556469807009925506396027630655290569175 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (1990751100833856884370543512102964836877577949528308213596596249939285675799883873636533244006614127671972892601171522640497982501983642578125 : Int) * ((7 * 2 ^ 440 : Nat) : Int)) * (((91 * 2 ^ 520 : Nat) : Int) : Int) = (20986510999177769374057576763460049969838672047253791965875616414489996530344538670712473038222284792315464358457771115033353211694541009777126943712062375525 : Int) * ((7 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS003G033082F04AtanDown * q11EdgeS003G033082F04AtanH0) - ((q11EdgeS003G033082F04AtanDown * q11EdgeS003G033082F04AtanP6) / (13 : Rat))) = N3.frac (20986510999177769374057576763460049969838672047253791965875616414489996530344538670712473038222284792315464358457771115033353211694541009777126943712062375525) (((91 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((7 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 7 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6)
  have hInt35 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((91 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 91 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 90)
  have hInt37 : ((1335356540280825513549333406102465661844952960459864374284596535977298103785794618080702151465556469807009925506396027630655290569175 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (1990751100833856884370543512102964836877577949528308213596596249939285675799883873636533244006614127671972892601171522640497982501983642578125 : Int) * ((7 * 2 ^ 440 : Nat) : Int)) * (((91 * 2 ^ 520 : Nat) : Int) : Int) = (20986510999177797244572988437456431157447841488761508251966909810804986882692037820711934236596515703780880451055558522653849628095857976748881971483058469275 : Int) * ((7 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS003G033082F04AtanDown * q11EdgeS003G033082F04AtanH0) + ((q11EdgeS003G033082F04AtanDown * q11EdgeS003G033082F04AtanP6) / (13 : Rat))) = N3.frac (20986510999177797244572988437456431157447841488761508251966909810804986882692037820711934236596515703780880451055558522653849628095857976748881971483058469275) (((91 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((36993477263 : Int) * 1099511627776 - (73986954525 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := rfl
  have hBridge43 : (q11EdgeS003G033082F04AtanUp - q11EdgeS003G033082F04AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((91 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 91 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 90)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((91 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 91 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 90)
  have hInt47 : ((20986510999177797244572988437456431157447841488761508251966909810804986882692037820711934236596515703780880451055558522653849628095857976748881971483058469275 : Int) * 1099511627776 + (1 : Int) * ((91 * 2 ^ 520 : Nat) : Int)) * (((91 * 2 ^ 520 : Nat) : Int) : Int) = (20986510999461876362651743730512156505359019622584630682949422185533170166017946648944532908027463559159658220431102773385897630779343742535697205445930875291 : Int) * ((91 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS003G033082F04AtanDown * q11EdgeS003G033082F04AtanH0) + ((q11EdgeS003G033082F04AtanDown * q11EdgeS003G033082F04AtanP6) / (13 : Rat))) + (q11EdgeS003G033082F04AtanUp - q11EdgeS003G033082F04AtanDown)) = N3.frac (20986510999461876362651743730512156505359019622584630682949422185533170166017946648944532908027463559159658220431102773385897630779343742535697205445930875291) (((91 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS003G033082F04AtanSeries.lo = N3.frac (20986510999177769374057576763460049969838672047253791965875616414489996530344538670712473038222284792315464358457771115033353211694541009777126943712062375525) (((91 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_35e8d6807bbf73d2
  have hBridge52 : q11EdgeS003G033082F04AtanSeries.hi = N3.frac (20986510999461876362651743730512156505359019622584630682949422185533170166017946648944532908027463559159658220431102773385897630779343742535697205445930875291) (((91 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_92e395990d325bb2
  have hInt53 : (((91 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 91 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 90)
  have hInt54 : (((91 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 91 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 90)
  have hInt55 : (20986510999177769374057576763460049969838672047253791965875616414489996530344538670712473038222284792315464358457771115033353211694541009777126943712062375525 : Int) * ((91 * 2 ^ 520 : Nat) : Int) = (20986510999177769374057576763460049969838672047253791965875616414489996530344538670712473038222284792315464358457771115033353211694541009777126943712062375525 : Int) * ((91 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS003G033082F04AtanDown * q11EdgeS003G033082F04AtanH0) - ((q11EdgeS003G033082F04AtanDown * q11EdgeS003G033082F04AtanP6) / (13 : Rat))) = q11EdgeS003G033082F04AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((91 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 91 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 90)
  have hInt58 : (((91 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 91 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 90)
  have hInt59 : (20986510999461876362651743730512156505359019622584630682949422185533170166017946648944532908027463559159658220431102773385897630779343742535697205445930875291 : Int) * ((91 * 2 ^ 520 : Nat) : Int) = (20986510999461876362651743730512156505359019622584630682949422185533170166017946648944532908027463559159658220431102773385897630779343742535697205445930875291 : Int) * ((91 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS003G033082F04AtanDown * q11EdgeS003G033082F04AtanH0) + ((q11EdgeS003G033082F04AtanDown * q11EdgeS003G033082F04AtanP6) / (13 : Rat))) + (q11EdgeS003G033082F04AtanUp - q11EdgeS003G033082F04AtanDown)) = q11EdgeS003G033082F04AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_0b42ba4787821800 : q11EdgeS003G033082F04AtanShifted.lo = N3.frac (20986510999177769374057576763460049969838672047253791965875616414489996530344538670712473038222284792315464358457771115033353211694541009777126943712062375525) (((91 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G033082F04AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_d3e28e76377226b4 : q11EdgeS003G033082F04AtanShifted.hi = N3.frac (20986510999461876362651743730512156505359019622584630682949422185533170166017946648944532908027463559159658220431102773385897630779343742535697205445930875291) (((91 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G033082F04AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G033082F04AtanShifted_exact : atanS q11EdgeS003G033082F04AtanReduced = q11EdgeS003G033082F04AtanShifted := by
  refine q11AtanS082_exact q11EdgeS003G033082F04AtanReduced q11EdgeS003G033082F04AtanRatio q11EdgeS003G033082F04AtanIndex q11EdgeS003G033082F04AtanSeries q11EdgeS003G033082F04AtanShifted
    q11EdgeS003G033082F04AtanIndex_exact q11EdgeS003G033082F04AtanRatio_exact q11EdgeS003G033082F04AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G033082F04AtanSeries.lo = N3.frac (20986510999177769374057576763460049969838672047253791965875616414489996530344538670712473038222284792315464358457771115033353211694541009777126943712062375525) (((91 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_35e8d6807bbf73d2
  have hBridge5 : q11EdgeS003G033082F04AtanSeries.hi = N3.frac (20986510999461876362651743730512156505359019622584630682949422185533170166017946648944532908027463559159658220431102773385897630779343742535697205445930875291) (((91 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_92e395990d325bb2
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((91 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 91 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 90)
  have hInt8 : (((91 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 91 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 90)
  have hInt9 : ((0 : Int) * ((91 * 2 ^ 520 : Nat) : Int) + (20986510999177769374057576763460049969838672047253791965875616414489996530344538670712473038222284792315464358457771115033353211694541009777126943712062375525 : Int) * 1) * (((91 * 2 ^ 520 : Nat) : Int) : Int) = (20986510999177769374057576763460049969838672047253791965875616414489996530344538670712473038222284792315464358457771115033353211694541009777126943712062375525 : Int) * 1 * ((91 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS003G033082F04AtanSeries.lo) = N3.frac (20986510999177769374057576763460049969838672047253791965875616414489996530344538670712473038222284792315464358457771115033353211694541009777126943712062375525) (((91 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((91 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 91 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 90)
  have hInt13 : (((91 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 91 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 90)
  have hInt14 : ((0 : Int) * ((91 * 2 ^ 520 : Nat) : Int) + (20986510999461876362651743730512156505359019622584630682949422185533170166017946648944532908027463559159658220431102773385897630779343742535697205445930875291 : Int) * 1) * (((91 * 2 ^ 520 : Nat) : Int) : Int) = (20986510999461876362651743730512156505359019622584630682949422185533170166017946648944532908027463559159658220431102773385897630779343742535697205445930875291 : Int) * 1 * ((91 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS003G033082F04AtanSeries.hi) = N3.frac (20986510999461876362651743730512156505359019622584630682949422185533170166017946648944532908027463559159658220431102773385897630779343742535697205445930875291) (((91 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS003G033082F04AtanShifted.lo = N3.frac (20986510999177769374057576763460049969838672047253791965875616414489996530344538670712473038222284792315464358457771115033353211694541009777126943712062375525) (((91 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_0b42ba4787821800
  have hBridge17 : q11EdgeS003G033082F04AtanShifted.hi = N3.frac (20986510999461876362651743730512156505359019622584630682949422185533170166017946648944532908027463559159658220431102773385897630779343742535697205445930875291) (((91 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_d3e28e76377226b4
  have hInt18 : (((91 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 91 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 90)
  have hInt19 : (((91 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 91 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 90)
  have hInt20 : (20986510999177769374057576763460049969838672047253791965875616414489996530344538670712473038222284792315464358457771115033353211694541009777126943712062375525 : Int) * ((91 * 2 ^ 520 : Nat) : Int) = (20986510999177769374057576763460049969838672047253791965875616414489996530344538670712473038222284792315464358457771115033353211694541009777126943712062375525 : Int) * ((91 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS003G033082F04AtanSeries.lo) = q11EdgeS003G033082F04AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((91 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 91 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 90)
  have hInt23 : (((91 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 91 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 90)
  have hInt24 : (20986510999461876362651743730512156505359019622584630682949422185533170166017946648944532908027463559159658220431102773385897630779343742535697205445930875291 : Int) * ((91 * 2 ^ 520 : Nat) : Int) = (20986510999461876362651743730512156505359019622584630682949422185533170166017946648944532908027463559159658220431102773385897630779343742535697205445930875291 : Int) * ((91 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS003G033082F04AtanSeries.hi) = q11EdgeS003G033082F04AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS003G033082F04AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_1687ee11508594de : q11EdgeS003G033082F04AtanPositive.lo = N3.frac (44789222828621972496133041838968134996352466373219238827556538519790291606726770422122391231166950636765625611866238563309676386334826780411849808233770823899267838589937493) (((8678436279296875 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G033082F04AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_c0c0d2c3a61fd571 : q11EdgeS003G033082F04AtanPositive.hi = N3.frac (44789222828649067050095359156428368708136708050228998317951378979788019536443896163622937776579791052596435794458994126054759177656234539883935333174624327720961315403847851) (((8678436279296875 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G033082F04AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G033082F04AtanPositive_exact : atanP q11EdgeS003G033082F04AtanMagnitude = q11EdgeS003G033082F04AtanPositive := by
  refine q11AtanP082_exact q11EdgeS003G033082F04AtanMagnitude q11EdgeS003G033082F04AtanReduced q11EdgeS003G033082F04AtanShifted q11EdgeS003G033082F04AtanPositive
    q11EdgeS003G033082F04AtanReduced_exact q11EdgeS003G033082F04AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G033082F04AtanMagnitude = N3.frac (8869365487218937956061) (596826194825000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (596826194825000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 596826194824999999999 rfl
  have hInt7 : (1 : Int) * 596826194825000000000 < (8869365487218937956061 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 8272539292393937956060 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS003G033082F04AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS003G033082F04AtanShifted.lo = N3.frac (20986510999177769374057576763460049969838672047253791965875616414489996530344538670712473038222284792315464358457771115033353211694541009777126943712062375525) (((91 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_0b42ba4787821800
  have hBridge24 : q11EdgeS003G033082F04AtanShifted.hi = N3.frac (20986510999461876362651743730512156505359019622584630682949422185533170166017946648944532908027463559159658220431102773385897630779343742535697205445930875291) (((91 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_d3e28e76377226b4
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((91 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 91 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 90)
  have hInt32 : (((8678436279296875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 8678436279296875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8678436279296874)
  have hInt33 : ((157079632679489661923 : Int) * ((91 * 2 ^ 520 : Nat) : Int) - (20986510999461876362651743730512156505359019622584630682949422185533170166017946648944532908027463559159658220431102773385897630779343742535697205445930875291 : Int) * 100000000000000000000) * (((8678436279296875 * 2 ^ 520 : Nat) : Int) : Int) = (44789222828621972496133041838968134996352466373219238827556538519790291606726770422122391231166950636765625611866238563309676386334826780411849808233770823899267838589937493 : Int) * 100000000000000000000 * ((91 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS003G033082F04AtanShifted.hi) = N3.frac (44789222828621972496133041838968134996352466373219238827556538519790291606726770422122391231166950636765625611866238563309676386334826780411849808233770823899267838589937493) (((8678436279296875 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((91 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 91 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 90)
  have hInt42 : (((8678436279296875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 8678436279296875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8678436279296874)
  have hInt43 : ((314159265358979323847 : Int) * ((91 * 2 ^ 520 : Nat) : Int) - (20986510999177769374057576763460049969838672047253791965875616414489996530344538670712473038222284792315464358457771115033353211694541009777126943712062375525 : Int) * 200000000000000000000) * (((8678436279296875 * 2 ^ 520 : Nat) : Int) : Int) = (44789222828649067050095359156428368708136708050228998317951378979788019536443896163622937776579791052596435794458994126054759177656234539883935333174624327720961315403847851 : Int) * 200000000000000000000 * ((91 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS003G033082F04AtanShifted.lo) = N3.frac (44789222828649067050095359156428368708136708050228998317951378979788019536443896163622937776579791052596435794458994126054759177656234539883935333174624327720961315403847851) (((8678436279296875 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS003G033082F04AtanPositive.lo = N3.frac (44789222828621972496133041838968134996352466373219238827556538519790291606726770422122391231166950636765625611866238563309676386334826780411849808233770823899267838589937493) (((8678436279296875 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_1687ee11508594de
  have hBridge46 : q11EdgeS003G033082F04AtanPositive.hi = N3.frac (44789222828649067050095359156428368708136708050228998317951378979788019536443896163622937776579791052596435794458994126054759177656234539883935333174624327720961315403847851) (((8678436279296875 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_c0c0d2c3a61fd571
  have hInt47 : (((8678436279296875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 8678436279296875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8678436279296874)
  have hInt48 : (((8678436279296875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 8678436279296875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8678436279296874)
  have hInt49 : (44789222828621972496133041838968134996352466373219238827556538519790291606726770422122391231166950636765625611866238563309676386334826780411849808233770823899267838589937493 : Int) * ((8678436279296875 * 2 ^ 520 : Nat) : Int) = (44789222828621972496133041838968134996352466373219238827556538519790291606726770422122391231166950636765625611866238563309676386334826780411849808233770823899267838589937493 : Int) * ((8678436279296875 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS003G033082F04AtanShifted.hi) = q11EdgeS003G033082F04AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((8678436279296875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 8678436279296875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8678436279296874)
  have hInt52 : (((8678436279296875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 8678436279296875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8678436279296874)
  have hInt53 : (44789222828649067050095359156428368708136708050228998317951378979788019536443896163622937776579791052596435794458994126054759177656234539883935333174624327720961315403847851 : Int) * ((8678436279296875 * 2 ^ 520 : Nat) : Int) = (44789222828649067050095359156428368708136708050228998317951378979788019536443896163622937776579791052596435794458994126054759177656234539883935333174624327720961315403847851 : Int) * ((8678436279296875 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS003G033082F04AtanShifted.lo) = q11EdgeS003G033082F04AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS003G033082F04AtanValue_exact : atanI q11EdgeS003G033082F04AtanArgument = q11EdgeS003G033082F04AtanValue := by
  refine q11AtanI082_exact q11EdgeS003G033082F04AtanArgument q11EdgeS003G033082F04AtanMagnitude q11EdgeS003G033082F04AtanPositive q11EdgeS003G033082F04AtanValue
    q11EdgeS003G033082F04AtanMagnitude_exact q11EdgeS003G033082F04AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G033082F04AtanArgument = N3.frac (8869365487218937956061) (596826194825000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (596826194825000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 596826194824999999999 rfl
  have hInt7 : (0 : Int) * 596826194825000000000 ≤ (8869365487218937956061 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 8869365487218937956061 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS003G033082F04AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS003G033082F04AtanPositive.lo = N3.frac (44789222828621972496133041838968134996352466373219238827556538519790291606726770422122391231166950636765625611866238563309676386334826780411849808233770823899267838589937493) (((8678436279296875 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_1687ee11508594de
  have hBridge10 : q11EdgeS003G033082F04AtanPositive.hi = N3.frac (44789222828649067050095359156428368708136708050228998317951378979788019536443896163622937776579791052596435794458994126054759177656234539883935333174624327720961315403847851) (((8678436279296875 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_c0c0d2c3a61fd571
  have hInt11 : 0 < ((8678436279296875 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 8678436279296875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8678436279296874)
  have hInt12 : (1653233241301 : Int) * ((8678436279296875 * 2 ^ 520 : Nat) : Int) ≤ (44789222828621972496133041838968134996352466373219238827556538519790291606726770422122391231166950636765625611866238563309676386334826780411849808233770823899267838589937493 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 18980630159693033038736280975394965172494418126787682886438718544159912900097928126771291118931810156110745516664811205856428978565425928462421206655223062627401502522605568 rfl
  have hInt13 : (44789222828621972496133041838968134996352466373219238827556538519790291606726770422122391231166950636765625611866238563309676386334826780411849808233770823899267838589937493 : Int) * 1099511627776 < ((1653233241301 : Int)+1) * ((8678436279296875 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 10807224372161857978383745265736187112677024492204206697859232905514904647184610322666466721233917673962323308895985440327448056002131148322868394408098537372598497477394431 rfl
  have hBridge14 : (rdn q11EdgeS003G033082F04AtanPositive.lo) = N3.frac (1653233241301) 1099511627776 := root129_rdn_cert (1653233241301 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((8678436279296875 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 8678436279296875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8678436279296874)
  have hInt16 : ((1653233241303 : Int)-1) * ((8678436279296875 * 2 ^ 520 : Nat) : Int) < (44789222828649067050095359156428368708136708050228998317951378979788019536443896163622937776579791052596435794458994126054759177656234539883935333174624327720961315403847851 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 18983552758810326307351569327545812482103669030091064426067216359340542614152318617859204820620905601474125590228897385359323556987706812882413715335133015210893466849509375 rfl
  have hInt17 : (44789222828649067050095359156428368708136708050228998317951378979788019536443896163622937776579791052596435794458994126054759177656234539883935333174624327720961315403847851 : Int) * 1099511627776 ≤ (1653233241303 : Int) * ((8678436279296875 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 10804301773044564709768456913585339803067773588900825158230735090334274933130219831578553019544822228598943235331899260824553477579850263902875885728188584789106533150490624 rfl
  have hBridge18 : (rup q11EdgeS003G033082F04AtanPositive.hi) = N3.frac (1653233241303) 1099511627776 := root129_rup_cert (1653233241303 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS003G033082F04AtanValue.lo = N3.frac (1653233241301) (1099511627776) := rfl
  have hBridge20 : q11EdgeS003G033082F04AtanValue.hi = N3.frac (1653233241303) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1653233241301 : Int) * 1099511627776 = (1653233241301 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS003G033082F04AtanPositive.lo) = q11EdgeS003G033082F04AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1653233241303 : Int) * 1099511627776 = (1653233241303 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS003G033082F04AtanPositive.hi) = q11EdgeS003G033082F04AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS003G033082F04 : EV := ⟨⟨((7628664372529 : Rat) / 1099511627776), ((3814332186585 : Rat) / 549755813888)⟩, ⟨((1055072375575 : Rat) / 549755813888), ((527536187811 : Rat) / 274877906944)⟩, ⟨((1653233241301 : Rat) / 1099511627776), ((1653233241303 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS003G033082F04AtU_exact : edge q11EdgeS003G033082F04U q11EdgeS003G033082Y = q11EdgeS003G033082F04 := by
  refine q11Edge082_exact q11EdgeS003G033082F04U q11EdgeS003G033082Y q11EdgeS003G033082F04LogArgument q11EdgeS003G033082F04AtanArgument q11EdgeS003G033082F04LogValue q11EdgeS003G033082F04AtanValue q11EdgeS003G033082F04
    q11EdgeS003G033082F04LogArgument_exact q11EdgeS003G033082F04AtanArgument_exact q11EdgeS003G033082F04LogValue_exact q11EdgeS003G033082F04AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G033082F04U = N3.frac (8869365487218937956061) (1304339391976398445000) := rfl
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
  have hInt18 : (0 : Int) * 1304339391976398445000 ≤ (8869365487218937956061 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 8869365487218937956061 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS003G033082F04U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (260867878395279689 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 260867878395279688 rfl
  have hInt22 : (0 : Int) * 260867878395279689 ≤ (119365238965000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 119365238965000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS003G033082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS003G033082F04LogValue.lo = N3.frac (1055072375575) (274877906944) := rfl
  have hBridge25 : q11EdgeS003G033082F04LogValue.hi = N3.frac (527536187811) (137438953472) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (1055072375575 : Int) * (549755813888 : Int) = (1055072375575 : Int) * 2 * 274877906944 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G033082F04LogValue.lo) = N3.frac (1055072375575) (549755813888) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (527536187811 : Int) * (274877906944 : Int) = (527536187811 : Int) * 2 * 137438953472 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G033082F04LogValue.hi) = N3.frac (527536187811) (274877906944) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS003G033082F04AtanValue.lo = N3.frac (1653233241301) (1099511627776) := rfl
  have hBridge37 : q11EdgeS003G033082F04AtanValue.hi = N3.frac (1653233241303) (1099511627776) := rfl
  have hInt38 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((1055072375575 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (505316561687 : Int) * 549755813888 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G033082F04LogValue.lo) - (1 : Rat)) = N3.frac (505316561687) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (1304339391976398445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (717068164022163984017952604160000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (8869365487218937956061 : Int) * (505316561687 : Int) * (717068164022163984017952604160000 : Int) = (4481837272346817271748524002034907 : Int) * 1304339391976398445000 * 549755813888 := rfl
  have hBridge47 : (q11EdgeS003G033082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G033082F04LogValue.lo) - (1 : Rat))) = N3.frac (4481837272346817271748524002034907) (717068164022163984017952604160000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (260867878395279689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (4481676025138524900112203776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (119365238965000000 : Int) * (1653233241301 : Int) * (4481676025138524900112203776 : Int) = (3083415326762115195210390625 : Int) * 260867878395279689 * 1099511627776 := rfl
  have hBridge52 : (q11EdgeS003G033082Y * q11EdgeS003G033082F04AtanValue.lo) = N3.frac (3083415326762115195210390625) (4481676025138524900112203776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (717068164022163984017952604160000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (4481676025138524900112203776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (717068164022163984017952604160000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((4481837272346817271748524002034907 : Int) * 4481676025138524900112203776 + (3083415326762115195210390625 : Int) * 717068164022163984017952604160000) * (717068164022163984017952604160000 : Int) = (4975183724628755702982186502034907 : Int) * 717068164022163984017952604160000 * 4481676025138524900112203776 := rfl
  have hBridge57 : ((q11EdgeS003G033082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G033082F04LogValue.lo) - (1 : Rat))) + (q11EdgeS003G033082Y * q11EdgeS003G033082F04AtanValue.lo)) = N3.frac (4975183724628755702982186502034907) (717068164022163984017952604160000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((527536187811 : Int) * 1 - (1 : Int) * 274877906944) * (274877906944 : Int) = (252658280867 : Int) * 274877906944 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G033082F04LogValue.hi) - (1 : Rat)) = N3.frac (252658280867) (274877906944) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (1304339391976398445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (358534082011081992008976302080000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (8869365487218937956061 : Int) * (252658280867 : Int) * (358534082011081992008976302080000 : Int) = (2240918636381838724823907042984887 : Int) * 1304339391976398445000 * 274877906944 := rfl
  have hBridge67 : (q11EdgeS003G033082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G033082F04LogValue.hi) - (1 : Rat))) = N3.frac (2240918636381838724823907042984887) (358534082011081992008976302080000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (260867878395279689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (4481676025138524900112203776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (119365238965000000 : Int) * (1653233241303 : Int) * (4481676025138524900112203776 : Int) = (3083415326765845358928046875 : Int) * 260867878395279689 * 1099511627776 := rfl
  have hBridge72 : (q11EdgeS003G033082Y * q11EdgeS003G033082F04AtanValue.hi) = N3.frac (3083415326765845358928046875) (4481676025138524900112203776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (358534082011081992008976302080000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (4481676025138524900112203776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (358534082011081992008976302080000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((2240918636381838724823907042984887 : Int) * 4481676025138524900112203776 + (3083415326765845358928046875 : Int) * 358534082011081992008976302080000) * (358534082011081992008976302080000 : Int) = (2487591862523106353538150792984887 : Int) * 358534082011081992008976302080000 * 4481676025138524900112203776 := rfl
  have hBridge77 : ((q11EdgeS003G033082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G033082F04LogValue.hi) - (1 : Rat))) + (q11EdgeS003G033082Y * q11EdgeS003G033082F04AtanValue.hi)) = N3.frac (2487591862523106353538150792984887) (358534082011081992008976302080000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (717068164022163984017952604160000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (7628664372529 : Int) * 717068164022163984017952604160000 ≤ (4975183724628755702982186502034907 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 562062296329871098508216822136832 rfl
  have hInt80 : (4975183724628755702982186502034907 : Int) * 1099511627776 < ((7628664372529 : Int)+1) * 717068164022163984017952604160000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 155005867692292885509735782023167 rfl
  have hBridge81 : (rdn ((q11EdgeS003G033082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G033082F04LogValue.lo) - (1 : Rat))) + (q11EdgeS003G033082Y * q11EdgeS003G033082F04AtanValue.lo))) = N3.frac (7628664372529) 1099511627776 := root129_rdn_cert (7628664372529 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (358534082011081992008976302080000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((7628664373170 : Int)-1) * 358534082011081992008976302080000 < (2487591862523106353538150792984887 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 318633710078846783259516245901311 rfl
  have hInt84 : (2487591862523106353538150792984887 : Int) * 1099511627776 ≤ (7628664373170 : Int) * 358534082011081992008976302080000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 39900371932235208749460056178688 rfl
  have hBridge85 : (rup ((q11EdgeS003G033082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G033082F04LogValue.hi) - (1 : Rat))) + (q11EdgeS003G033082Y * q11EdgeS003G033082F04AtanValue.hi))) = N3.frac (7628664373170) 1099511627776 := root129_rup_cert (7628664373170 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS003G033082F04.g.lo = N3.frac (7628664372529) (1099511627776) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (7628664372529 : Int) * 1099511627776 = (7628664372529 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS003G033082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G033082F04LogValue.lo) - (1 : Rat))) + (q11EdgeS003G033082Y * q11EdgeS003G033082F04AtanValue.lo))) = q11EdgeS003G033082F04.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS003G033082F04.g.hi = N3.frac (3814332186585) (549755813888) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (7628664373170 : Int) * 549755813888 = (3814332186585 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS003G033082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G033082F04LogValue.hi) - (1 : Rat))) + (q11EdgeS003G033082Y * q11EdgeS003G033082F04AtanValue.hi))) = q11EdgeS003G033082F04.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS003G033082F04.l.lo = N3.frac (1055072375575) (549755813888) := rfl
  have hInt97 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (1055072375575 : Int) * 549755813888 = (1055072375575 : Int) * 549755813888 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G033082F04LogValue.lo) = q11EdgeS003G033082F04.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS003G033082F04.l.hi = N3.frac (527536187811) (274877906944) := rfl
  have hInt102 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (527536187811 : Int) * 274877906944 = (527536187811 : Int) * 274877906944 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G033082F04LogValue.hi) = q11EdgeS003G033082F04.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS003G033082F04.a.lo = N3.frac (1653233241301) (1099511627776) := rfl
  have hInt107 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (1653233241301 : Int) * 1099511627776 = (1653233241301 : Int) * 1099511627776 := rfl
  have hBridge110 : q11EdgeS003G033082F04AtanValue.lo = q11EdgeS003G033082F04.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS003G033082F04.a.hi = N3.frac (1653233241303) (1099511627776) := rfl
  have hInt112 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (1653233241303 : Int) * 1099511627776 = (1653233241303 : Int) * 1099511627776 := rfl
  have hBridge115 : q11EdgeS003G033082F04AtanValue.hi = q11EdgeS003G033082F04.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS003G033082F04_exact : edge (q11EdgeS003G033082X + frequencyEdge 4) q11EdgeS003G033082Y = q11EdgeS003G033082F04 := by
  rw [q11EdgeS003G033082F04U_exact]
  exact q11EdgeS003G033082F04AtU_exact

end Li2Lean.P0.Q11Data
end
