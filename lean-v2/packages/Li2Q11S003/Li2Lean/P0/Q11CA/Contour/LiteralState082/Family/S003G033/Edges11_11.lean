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
def q11EdgeS003G033082F02U : Rat := ((6260686703266141066061 : Rat) / 1304339391976398445000)
def q11EdgeS003G033082F02LogArgument : Rat := ((39552399503282750732672150640810085566055721 : Rat) / 1701301249461360788202647913398418025000000)
def q11EdgeS003G033082F02AtanArgument : Rat := ((6260686703266141066061 : Rat) / 596826194825000000000)
theorem q11EdgeS003G033082F02U_exact : q11EdgeS003G033082X + frequencyEdge 2 = q11EdgeS003G033082F02U := by
  have hBridge1 : q11EdgeS003G033082X = N3.frac (2999838223325144953561) (1304339391976398445000) := rfl
  have hBridge2 : frequencyEdge 2 = N3.frac (5) (2) := by simp only [frequencyEdge, frequencyEdge2Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (1304339391976398445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1304339391976398445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((2999838223325144953561 : Int) * 2 + (5 : Int) * 1304339391976398445000) * (1304339391976398445000 : Int) = (6260686703266141066061 : Int) * 1304339391976398445000 * 2 := rfl
  have hBridge7 : (q11EdgeS003G033082X + frequencyEdge 2) = N3.frac (6260686703266141066061) (1304339391976398445000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge2).trans (N3.add hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS003G033082F02U = N3.frac (6260686703266141066061) (1304339391976398445000) := rfl
  have hInt9 : (1304339391976398445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1304339391976398445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (6260686703266141066061 : Int) * 1304339391976398445000 = (6260686703266141066061 : Int) * 1304339391976398445000 := rfl
  have hBridge12 : (q11EdgeS003G033082X + frequencyEdge 2) = q11EdgeS003G033082F02U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS003G033082F02LogArgument_exact : q11EdgeS003G033082F02U ^ 2 + q11EdgeS003G033082Y ^ 2 = q11EdgeS003G033082F02LogArgument := by
  have hBridge1 : q11EdgeS003G033082F02U = N3.frac (6260686703266141066061) (1304339391976398445000) := rfl
  have hInt2 : (1304339391976398445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1304339391976398445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1701301249461360788202647913398418025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (6260686703266141066061 : Int) * (6260686703266141066061 : Int) * (1701301249461360788202647913398418025000000 : Int) = (39196197996453461875891525640810085566055721 : Int) * 1304339391976398445000 * 1304339391976398445000 := rfl
  have hBridge6 : (q11EdgeS003G033082F02U * q11EdgeS003G033082F02U) = N3.frac (39196197996453461875891525640810085566055721) (1701301249461360788202647913398418025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G033082F02U ^ 2) = (q11EdgeS003G033082F02U * q11EdgeS003G033082F02U) := pow_two q11EdgeS003G033082F02U
  have hBridge8 : (q11EdgeS003G033082F02U ^ 2) = N3.frac (39196197996453461875891525640810085566055721) (1701301249461360788202647913398418025000000) := hBridge7.trans hBridge6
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
  have hInt20 : ((39196197996453461875891525640810085566055721 : Int) * 68052049978454431528105916535936721 + (14248060273171554271225000000000000 : Int) * 1701301249461360788202647913398418025000000) * (1701301249461360788202647913398418025000000 : Int) = (39552399503282750732672150640810085566055721 : Int) * 1701301249461360788202647913398418025000000 * 68052049978454431528105916535936721 := rfl
  have hBridge21 : ((q11EdgeS003G033082F02U ^ 2) + (q11EdgeS003G033082Y ^ 2)) = N3.frac (39552399503282750732672150640810085566055721) (1701301249461360788202647913398418025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS003G033082F02LogArgument = N3.frac (39552399503282750732672150640810085566055721) (1701301249461360788202647913398418025000000) := rfl
  have hInt23 : (1701301249461360788202647913398418025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1701301249461360788202647913398418025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (39552399503282750732672150640810085566055721 : Int) * 1701301249461360788202647913398418025000000 = (39552399503282750732672150640810085566055721 : Int) * 1701301249461360788202647913398418025000000 := rfl
  have hBridge26 : ((q11EdgeS003G033082F02U ^ 2) + (q11EdgeS003G033082Y ^ 2)) = q11EdgeS003G033082F02LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS003G033082F02AtanArgument_exact : q11EdgeS003G033082F02U / q11EdgeS003G033082Y = q11EdgeS003G033082F02AtanArgument := by
  have hBridge1 : q11EdgeS003G033082F02U = N3.frac (6260686703266141066061) (1304339391976398445000) := rfl
  have hBridge2 : q11EdgeS003G033082Y = N3.frac (119365238965000000) (260867878395279689) := rfl
  have hInt3 : (1304339391976398445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (260867878395279689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (596826194825000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (119365238965000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (6260686703266141066061 : Int) * 260867878395279689 * (596826194825000000000 : Int) = (6260686703266141066061 : Int) * 1304339391976398445000 * (119365238965000000 : Int) := rfl
  have hBridge8 : (q11EdgeS003G033082F02U / q11EdgeS003G033082Y) = N3.frac (6260686703266141066061) (596826194825000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS003G033082F02AtanArgument = N3.frac (6260686703266141066061) (596826194825000000000) := rfl
  have hInt10 : (596826194825000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (596826194825000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (6260686703266141066061 : Int) * 596826194825000000000 = (6260686703266141066061 : Int) * 596826194825000000000 := rfl
  have hBridge13 : (q11EdgeS003G033082F02U / q11EdgeS003G033082Y) = q11EdgeS003G033082F02AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS003G033082F02LogK : Int := 5
def q11EdgeS003G033082F02LogDown : Rat := ((798806266197 : Rat) / 1099511627776)
def q11EdgeS003G033082F02LogUp : Rat := ((399403133099 : Rat) / 549755813888)
def q11EdgeS003G033082F02LogY : Rat := ((-300705361579 : Rat) / 1898317893973)
theorem q11EdgeS003G033082F02LogK_exact : logRed q11EdgeS003G033082F02LogArgument = q11EdgeS003G033082F02LogK := by
  have hBridge1 : q11EdgeS003G033082F02LogArgument = N3.frac (39552399503282750732672150640810085566055721) (1701301249461360788202647913398418025000000) := rfl
  have hInt2 : (1701301249461360788202647913398418025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (270575304376256273130531174566179528774681 : Int) * 39552399503282750732672150640810085566055721 + (-6290421839048366989198351836147843588453652 : Int) * 1701301249461360788202647913398418025000000 = 1 := rfl
  have hBridge4 : q11EdgeS003G033082F02LogArgument.num = (39552399503282750732672150640810085566055721 : Int) ∧ q11EdgeS003G033082F02LogArgument.den = (1701301249461360788202647913398418025000000 : Nat) := N3.canonical hInt2 (270575304376256273130531174566179528774681) (-6290421839048366989198351836147843588453652) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 144 ≤ 39552399503282750732672150640810085566055721 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (39552399503282750732672150640810085566055721 : Nat) < 2 ^ (144 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 39552399503282750732672150640810085566055721 = 144 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 140 ≤ 1701301249461360788202647913398418025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (1701301249461360788202647913398418025000000 : Nat) < 2 ^ (140 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 1701301249461360788202647913398418025000000 = 140 := N3.log2 hInt8 hInt9
  have hBridge11 : (16 : Rat) = N3.frac (16) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (16 : Int)
  have hInt12 : 0 ≤ (4 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4 rfl
  have hInt13 : ((2 : Int) ^ 4) = 16 := rfl
  have hBridge14 : pow2z (4 : Int) = (16 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (4 : Int) = (16 : Rat) := hBridge14
  have hBridge16 : pow2z (4 : Int) = N3.frac (16) (1) := hBridge15.trans hBridge11
  have hInt17 : (1701301249461360788202647913398418025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (27220819991381772611242366614374688400000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (16 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (39552399503282750732672150640810085566055721 : Int) * 1 * (27220819991381772611242366614374688400000000 : Int) = (39552399503282750732672150640810085566055721 : Int) * 1701301249461360788202647913398418025000000 * (16 : Int) := rfl
  have hBridge22 : (q11EdgeS003G033082F02LogArgument / pow2z (4 : Int)) = N3.frac (39552399503282750732672150640810085566055721) (27220819991381772611242366614374688400000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt40 : 0 < (27220819991381772611242366614374688400000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 27220819991381772611242366614374688399999999 rfl
  have hInt41 : (4 : Int) * 27220819991381772611242366614374688400000000 < (39552399503282750732672150640810085566055721 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 9773918544321161753046985464931503098167162 rfl
  have hBridge42 : ((4 : Rat) / (3 : Rat)) < (q11EdgeS003G033082F02LogArgument / pow2z (4 : Int)) := by simpa only [hBridge30, hBridge22] using N3.lt hInt39 hInt40 hInt41
  have hInt43 : (144 : Int) - 140 = 4 := rfl
  have he : (Nat.log2 q11EdgeS003G033082F02LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS003G033082F02LogArgument.den : Int) = 4 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 39552399503282750732672150640810085566055721 : Int) - (Nat.log2 1701301249461360788202647913398418025000000 : Int)) = 4
    rw [hBridge7, hBridge10]
    exact hInt43
  exact root129_logRed_upper q11EdgeS003G033082F02LogArgument (4) he hBridge42
theorem q11EdgeS003G033082F02LogDown_exact : rdn (q11EdgeS003G033082F02LogArgument / pow2z q11EdgeS003G033082F02LogK) = q11EdgeS003G033082F02LogDown := by
  have hBridge1 : (32 : Rat) = N3.frac (32) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (32 : Int)
  have hInt2 : 0 ≤ (5 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5 rfl
  have hInt3 : ((2 : Int) ^ 5) = 32 := rfl
  have hBridge4 : pow2z (5 : Int) = (32 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (5 : Int) = (32 : Rat) := hBridge4
  have hBridge6 : pow2z (5 : Int) = N3.frac (32) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS003G033082F02LogK = pow2z (5 : Int) := by simp only [q11EdgeS003G033082F02LogK]
  have hBridge8 : pow2z q11EdgeS003G033082F02LogK = N3.frac (32) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G033082F02LogArgument = N3.frac (39552399503282750732672150640810085566055721) (1701301249461360788202647913398418025000000) := rfl
  have hInt10 : (1701301249461360788202647913398418025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (54441639982763545222484733228749376800000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (39552399503282750732672150640810085566055721 : Int) * 1 * (54441639982763545222484733228749376800000000 : Int) = (39552399503282750732672150640810085566055721 : Int) * 1701301249461360788202647913398418025000000 * (32 : Int) := rfl
  have hBridge15 : (q11EdgeS003G033082F02LogArgument / pow2z q11EdgeS003G033082F02LogK) = N3.frac (39552399503282750732672150640810085566055721) (54441639982763545222484733228749376800000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (54441639982763545222484733228749376800000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (798806266197 : Int) * 54441639982763545222484733228749376800000000 ≤ (39552399503282750732672150640810085566055721 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 28416116963625575926872698513112139027306496 rfl
  have hInt18 : (39552399503282750732672150640810085566055721 : Int) * 1099511627776 < ((798806266197 : Int)+1) * 54441639982763545222484733228749376800000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 26025523019137969295612034715637237772693503 rfl
  have hBridge19 : (rdn (q11EdgeS003G033082F02LogArgument / pow2z q11EdgeS003G033082F02LogK)) = N3.frac (798806266197) 1099511627776 := root129_rdn_cert (798806266197 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS003G033082F02LogDown = N3.frac (798806266197) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (798806266197 : Int) * 1099511627776 = (798806266197 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS003G033082F02LogArgument / pow2z q11EdgeS003G033082F02LogK)) = q11EdgeS003G033082F02LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS003G033082F02LogUp_exact : rup (q11EdgeS003G033082F02LogArgument / pow2z q11EdgeS003G033082F02LogK) = q11EdgeS003G033082F02LogUp := by
  have hBridge1 : (32 : Rat) = N3.frac (32) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (32 : Int)
  have hInt2 : 0 ≤ (5 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5 rfl
  have hInt3 : ((2 : Int) ^ 5) = 32 := rfl
  have hBridge4 : pow2z (5 : Int) = (32 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (5 : Int) = (32 : Rat) := hBridge4
  have hBridge6 : pow2z (5 : Int) = N3.frac (32) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS003G033082F02LogK = pow2z (5 : Int) := by simp only [q11EdgeS003G033082F02LogK]
  have hBridge8 : pow2z q11EdgeS003G033082F02LogK = N3.frac (32) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G033082F02LogArgument = N3.frac (39552399503282750732672150640810085566055721) (1701301249461360788202647913398418025000000) := rfl
  have hInt10 : (1701301249461360788202647913398418025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (54441639982763545222484733228749376800000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (39552399503282750732672150640810085566055721 : Int) * 1 * (54441639982763545222484733228749376800000000 : Int) = (39552399503282750732672150640810085566055721 : Int) * 1701301249461360788202647913398418025000000 * (32 : Int) := rfl
  have hBridge15 : (q11EdgeS003G033082F02LogArgument / pow2z q11EdgeS003G033082F02LogK) = N3.frac (39552399503282750732672150640810085566055721) (54441639982763545222484733228749376800000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (54441639982763545222484733228749376800000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((798806266198 : Int)-1) * 54441639982763545222484733228749376800000000 < (39552399503282750732672150640810085566055721 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 28416116963625575926872698513112139027306495 rfl
  have hInt18 : (39552399503282750732672150640810085566055721 : Int) * 1099511627776 ≤ (798806266198 : Int) * 54441639982763545222484733228749376800000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 26025523019137969295612034715637237772693504 rfl
  have hBridge19 : (rup (q11EdgeS003G033082F02LogArgument / pow2z q11EdgeS003G033082F02LogK)) = N3.frac (798806266198) 1099511627776 := root129_rup_cert (798806266198 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS003G033082F02LogUp = N3.frac (399403133099) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (798806266198 : Int) * 549755813888 = (399403133099 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS003G033082F02LogArgument / pow2z q11EdgeS003G033082F02LogK)) = q11EdgeS003G033082F02LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS003G033082F02LogY_exact : logCoordinate q11EdgeS003G033082F02LogDown = q11EdgeS003G033082F02LogY := by
  have hBridge1 : q11EdgeS003G033082F02LogDown = N3.frac (798806266197) (1099511627776) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((798806266197 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-300705361579 : Int) * 1099511627776 * 1 := rfl
  have hBridge7 : (q11EdgeS003G033082F02LogDown - (1 : Rat)) = N3.frac (-300705361579) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((798806266197 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (1898317893973 : Int) * 1099511627776 * 1 := rfl
  have hBridge13 : (q11EdgeS003G033082F02LogDown + (1 : Rat)) = N3.frac (1898317893973) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1898317893973 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1898317893973 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-300705361579 : Int) * 1099511627776 * (1898317893973 : Int) = (-300705361579 : Int) * 1099511627776 * (1898317893973 : Int) := rfl
  have hBridge19 : ((q11EdgeS003G033082F02LogDown - (1 : Rat)) / (q11EdgeS003G033082F02LogDown + (1 : Rat))) = N3.frac (-300705361579) (1898317893973) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS003G033082F02LogDown = ((q11EdgeS003G033082F02LogDown - (1 : Rat)) / (q11EdgeS003G033082F02LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS003G033082F02LogDown = N3.frac (-300705361579) (1898317893973) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS003G033082F02LogY = N3.frac (-300705361579) (1898317893973) := rfl
  have hInt23 : (1898317893973 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1898317893973 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-300705361579 : Int) * 1898317893973 = (-300705361579 : Int) * 1898317893973 := rfl
  have hBridge26 : logCoordinate q11EdgeS003G033082F02LogDown = q11EdgeS003G033082F02LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS003G033082F02LogH0 : Rat := ((303366238228790986989844864865310586446211978991398380675828442558007532511958599211121020606036528485830225240702433988201236 : Rat) / 300811623845317379243386115211004941771773103882755049553040031677471847534624301902287842268226799438320276689086540265751255)
def q11EdgeS003G033082F02LogH1 : Rat := ((28251597471944674708707539074854440204524895392471754211216438471418173612148289057704260726357103141 : Rat) / 83475058301720622833344165586957775916654136989331840209647782090440126257988808519391663588711838095)
def q11EdgeS003G033082F02LogH2 : Rat := ((4717546060563918613943428966721778169643679592450759406329657933890727743136 : Rat) / 23164282248809537223355969897372392117642685951117296919380991894528754882055)
def q11EdgeS003G033082F02LogH3 : Rat := ((1311220798676096588525866883321372816959729229802815 : Rat) / 8999305615675542123338265598620969921575603047544613)
def q11EdgeS003G033082F02LogH4 : Rat := ((40453532522700160931331188 : Rat) / 356757471831230520902748171)
def q11EdgeS003G033082F02LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS003G033082F02LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS003G033082F02LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS003G033082F02LogP1 : Rat := ((90423714482357129373241 : Rat) / 3603610826578086069724729)
def q11EdgeS003G033082F02LogP2 : Rat := ((8176448140786842457282287131341555509486844081 : Rat) / 12986010989430796714773832032642092238925834123441)
def q11EdgeS003G033082F02LogP3 : Rat := ((739344812162309230979465558015720280531019441082196728098182620636521 : Rat) / 46796529795574822673446403833075539631601385759832923069456549281876272489)
def q11EdgeS003G033082F02LogP4 : Rat := ((66854304198976612693256693192589222349589145792218993702557123195800460859016201617204734561 : Rat) / 168636481417617419865341748660520759427584115129963313554844004223111366177755168726043764825680481)
def q11EdgeS003G033082F02LogP5 : Rat := ((6045214514804910578527583944226920847876659729405562344808013082787970205545613711956146985429878429858147701282201 : Rat) / 607700250192560362107850737800009983377319401783343534450585922580751207140655155358157257107528887754182377149669778314649)
def q11EdgeS003G033082F02LogP6 : Rat := ((546630751271320319755099364164361109733044210266317456844405443241440482453310023361787911682723935454447455544736434001630999335198983441 : Rat) / 2189915200908122154754882805726151464730206275932713819200661358897338976374916908070338709568577831951386076887004867468418037593393914292978255121)
theorem q11EdgeS003G033082F02LogH6_exact : hsum (q11EdgeS003G033082F02LogY ^ 2) 6 0 = q11EdgeS003G033082F02LogH6 := by
  have hBridge1 : q11EdgeS003G033082F02LogY = N3.frac (-300705361579) (1898317893973) := rfl
  have hInt2 : (1898317893973 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1898317893973 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3603610826578086069724729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-300705361579 : Int) * (-300705361579 : Int) * (3603610826578086069724729 : Int) = (90423714482357129373241 : Int) * 1898317893973 * 1898317893973 := rfl
  have hBridge6 : (q11EdgeS003G033082F02LogY * q11EdgeS003G033082F02LogY) = N3.frac (90423714482357129373241) (3603610826578086069724729) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G033082F02LogY ^ 2) = (q11EdgeS003G033082F02LogY * q11EdgeS003G033082F02LogY) := pow_two q11EdgeS003G033082F02LogY
  have hBridge8 : (q11EdgeS003G033082F02LogY ^ 2) = N3.frac (90423714482357129373241) (3603610826578086069724729) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G033082F02LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS003G033082F02LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS003G033082F02LogH5_exact : hsum (q11EdgeS003G033082F02LogY ^ 2) 5 1 = q11EdgeS003G033082F02LogH5 := by
  have hBridge1 : q11EdgeS003G033082F02LogY = N3.frac (-300705361579) (1898317893973) := rfl
  have hInt2 : (1898317893973 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1898317893973 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3603610826578086069724729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-300705361579 : Int) * (-300705361579 : Int) * (3603610826578086069724729 : Int) = (90423714482357129373241 : Int) * 1898317893973 * 1898317893973 := rfl
  have hBridge6 : (q11EdgeS003G033082F02LogY * q11EdgeS003G033082F02LogY) = N3.frac (90423714482357129373241) (3603610826578086069724729) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G033082F02LogY ^ 2) = (q11EdgeS003G033082F02LogY * q11EdgeS003G033082F02LogY) := pow_two q11EdgeS003G033082F02LogY
  have hBridge8 : (q11EdgeS003G033082F02LogY ^ 2) = N3.frac (90423714482357129373241) (3603610826578086069724729) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G033082F02LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G033082F02LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (3603610826578086069724729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (90423714482357129373241 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 3603610826578086069724729 * 1 := rfl
  have hBridge23 : ((q11EdgeS003G033082F02LogY ^ 2) * q11EdgeS003G033082F02LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS003G033082F02LogY ^ 2) * q11EdgeS003G033082F02LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS003G033082F02LogY ^ 2) * q11EdgeS003G033082F02LogH6)) = q11EdgeS003G033082F02LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G033082F02LogY ^ 2) 5 0 q11EdgeS003G033082F02LogH6 q11EdgeS003G033082F02LogH5 q11EdgeS003G033082F02LogH6_exact hBridge32
theorem q11EdgeS003G033082F02LogH4_exact : hsum (q11EdgeS003G033082F02LogY ^ 2) 4 2 = q11EdgeS003G033082F02LogH4 := by
  have hBridge1 : q11EdgeS003G033082F02LogY = N3.frac (-300705361579) (1898317893973) := rfl
  have hInt2 : (1898317893973 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1898317893973 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3603610826578086069724729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-300705361579 : Int) * (-300705361579 : Int) * (3603610826578086069724729 : Int) = (90423714482357129373241 : Int) * 1898317893973 * 1898317893973 := rfl
  have hBridge6 : (q11EdgeS003G033082F02LogY * q11EdgeS003G033082F02LogY) = N3.frac (90423714482357129373241) (3603610826578086069724729) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G033082F02LogY ^ 2) = (q11EdgeS003G033082F02LogY * q11EdgeS003G033082F02LogY) := pow_two q11EdgeS003G033082F02LogY
  have hBridge8 : (q11EdgeS003G033082F02LogY ^ 2) = N3.frac (90423714482357129373241) (3603610826578086069724729) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G033082F02LogH4 = N3.frac (40453532522700160931331188) (356757471831230520902748171) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G033082F02LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (3603610826578086069724729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (39639719092358946766972019 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (90423714482357129373241 : Int) * (1 : Int) * (39639719092358946766972019 : Int) = (90423714482357129373241 : Int) * 3603610826578086069724729 * 11 := rfl
  have hBridge23 : ((q11EdgeS003G033082F02LogY ^ 2) * q11EdgeS003G033082F02LogH5) = N3.frac (90423714482357129373241) (39639719092358946766972019) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (39639719092358946766972019 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (356757471831230520902748171 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 39639719092358946766972019 + (90423714482357129373241 : Int) * 9) * (356757471831230520902748171 : Int) = (40453532522700160931331188 : Int) * 9 * 39639719092358946766972019 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS003G033082F02LogY ^ 2) * q11EdgeS003G033082F02LogH5)) = N3.frac (40453532522700160931331188) (356757471831230520902748171) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (356757471831230520902748171 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (356757471831230520902748171 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (40453532522700160931331188 : Int) * 356757471831230520902748171 = (40453532522700160931331188 : Int) * 356757471831230520902748171 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS003G033082F02LogY ^ 2) * q11EdgeS003G033082F02LogH5)) = q11EdgeS003G033082F02LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G033082F02LogY ^ 2) 4 1 q11EdgeS003G033082F02LogH5 q11EdgeS003G033082F02LogH4 q11EdgeS003G033082F02LogH5_exact hBridge32
theorem q11EdgeS003G033082F02LogH3_exact : hsum (q11EdgeS003G033082F02LogY ^ 2) 3 3 = q11EdgeS003G033082F02LogH3 := by
  have hBridge1 : q11EdgeS003G033082F02LogY = N3.frac (-300705361579) (1898317893973) := rfl
  have hInt2 : (1898317893973 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1898317893973 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3603610826578086069724729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-300705361579 : Int) * (-300705361579 : Int) * (3603610826578086069724729 : Int) = (90423714482357129373241 : Int) * 1898317893973 * 1898317893973 := rfl
  have hBridge6 : (q11EdgeS003G033082F02LogY * q11EdgeS003G033082F02LogY) = N3.frac (90423714482357129373241) (3603610826578086069724729) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G033082F02LogY ^ 2) = (q11EdgeS003G033082F02LogY * q11EdgeS003G033082F02LogY) := pow_two q11EdgeS003G033082F02LogY
  have hBridge8 : (q11EdgeS003G033082F02LogY ^ 2) = N3.frac (90423714482357129373241) (3603610826578086069724729) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G033082F02LogH3 = N3.frac (1311220798676096588525866883321372816959729229802815) (8999305615675542123338265598620969921575603047544613) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G033082F02LogH4 = N3.frac (40453532522700160931331188) (356757471831230520902748171) := rfl
  have hInt19 : (3603610826578086069724729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (356757471831230520902748171 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1285615087953648874762609371231567131653657578220659 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (90423714482357129373241 : Int) * (40453532522700160931331188 : Int) * (1285615087953648874762609371231567131653657578220659 : Int) = (3657958674635387680465358869972240758010235940308 : Int) * 3603610826578086069724729 * 356757471831230520902748171 := rfl
  have hBridge23 : ((q11EdgeS003G033082F02LogY ^ 2) * q11EdgeS003G033082F02LogH4) = N3.frac (3657958674635387680465358869972240758010235940308) (1285615087953648874762609371231567131653657578220659) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1285615087953648874762609371231567131653657578220659 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (8999305615675542123338265598620969921575603047544613 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1285615087953648874762609371231567131653657578220659 + (3657958674635387680465358869972240758010235940308 : Int) * 7) * (8999305615675542123338265598620969921575603047544613 : Int) = (1311220798676096588525866883321372816959729229802815 : Int) * 7 * 1285615087953648874762609371231567131653657578220659 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS003G033082F02LogY ^ 2) * q11EdgeS003G033082F02LogH4)) = N3.frac (1311220798676096588525866883321372816959729229802815) (8999305615675542123338265598620969921575603047544613) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (8999305615675542123338265598620969921575603047544613 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (8999305615675542123338265598620969921575603047544613 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1311220798676096588525866883321372816959729229802815 : Int) * 8999305615675542123338265598620969921575603047544613 = (1311220798676096588525866883321372816959729229802815 : Int) * 8999305615675542123338265598620969921575603047544613 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS003G033082F02LogY ^ 2) * q11EdgeS003G033082F02LogH4)) = q11EdgeS003G033082F02LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G033082F02LogY ^ 2) 3 2 q11EdgeS003G033082F02LogH4 q11EdgeS003G033082F02LogH3 q11EdgeS003G033082F02LogH4_exact hBridge32
theorem q11EdgeS003G033082F02LogH2_exact : hsum (q11EdgeS003G033082F02LogY ^ 2) 2 4 = q11EdgeS003G033082F02LogH2 := by
  have hBridge1 : q11EdgeS003G033082F02LogY = N3.frac (-300705361579) (1898317893973) := rfl
  have hInt2 : (1898317893973 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1898317893973 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3603610826578086069724729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-300705361579 : Int) * (-300705361579 : Int) * (3603610826578086069724729 : Int) = (90423714482357129373241 : Int) * 1898317893973 * 1898317893973 := rfl
  have hBridge6 : (q11EdgeS003G033082F02LogY * q11EdgeS003G033082F02LogY) = N3.frac (90423714482357129373241) (3603610826578086069724729) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G033082F02LogY ^ 2) = (q11EdgeS003G033082F02LogY * q11EdgeS003G033082F02LogY) := pow_two q11EdgeS003G033082F02LogY
  have hBridge8 : (q11EdgeS003G033082F02LogY ^ 2) = N3.frac (90423714482357129373241) (3603610826578086069724729) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G033082F02LogH2 = N3.frac (4717546060563918613943428966721778169643679592450759406329657933890727743136) (23164282248809537223355969897372392117642685951117296919380991894528754882055) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G033082F02LogH3 = N3.frac (1311220798676096588525866883321372816959729229802815) (8999305615675542123338265598620969921575603047544613) := rfl
  have hInt19 : (3603610826578086069724729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (8999305615675542123338265598620969921575603047544613 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (4632856449761907444671193979474478423528537190223459383876198378905750976411 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (90423714482357129373241 : Int) * (1311220798676096588525866883321372816959729229802815 : Int) * (4632856449761907444671193979474478423528537190223459383876198378905750976411 : Int) = (16937922160402233854446997449459949223028480445460004490691910996995353345 : Int) * 3603610826578086069724729 * 8999305615675542123338265598620969921575603047544613 := rfl
  have hBridge23 : ((q11EdgeS003G033082F02LogY ^ 2) * q11EdgeS003G033082F02LogH3) = N3.frac (16937922160402233854446997449459949223028480445460004490691910996995353345) (4632856449761907444671193979474478423528537190223459383876198378905750976411) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (4632856449761907444671193979474478423528537190223459383876198378905750976411 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (23164282248809537223355969897372392117642685951117296919380991894528754882055 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 4632856449761907444671193979474478423528537190223459383876198378905750976411 + (16937922160402233854446997449459949223028480445460004490691910996995353345 : Int) * 5) * (23164282248809537223355969897372392117642685951117296919380991894528754882055 : Int) = (4717546060563918613943428966721778169643679592450759406329657933890727743136 : Int) * 5 * 4632856449761907444671193979474478423528537190223459383876198378905750976411 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS003G033082F02LogY ^ 2) * q11EdgeS003G033082F02LogH3)) = N3.frac (4717546060563918613943428966721778169643679592450759406329657933890727743136) (23164282248809537223355969897372392117642685951117296919380991894528754882055) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (23164282248809537223355969897372392117642685951117296919380991894528754882055 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (23164282248809537223355969897372392117642685951117296919380991894528754882055 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (4717546060563918613943428966721778169643679592450759406329657933890727743136 : Int) * 23164282248809537223355969897372392117642685951117296919380991894528754882055 = (4717546060563918613943428966721778169643679592450759406329657933890727743136 : Int) * 23164282248809537223355969897372392117642685951117296919380991894528754882055 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS003G033082F02LogY ^ 2) * q11EdgeS003G033082F02LogH3)) = q11EdgeS003G033082F02LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G033082F02LogY ^ 2) 2 3 q11EdgeS003G033082F02LogH3 q11EdgeS003G033082F02LogH2 q11EdgeS003G033082F02LogH3_exact hBridge32
theorem q11EdgeS003G033082F02LogH1_exact : hsum (q11EdgeS003G033082F02LogY ^ 2) 1 5 = q11EdgeS003G033082F02LogH1 := by
  have hBridge1 : q11EdgeS003G033082F02LogY = N3.frac (-300705361579) (1898317893973) := rfl
  have hInt2 : (1898317893973 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1898317893973 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3603610826578086069724729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-300705361579 : Int) * (-300705361579 : Int) * (3603610826578086069724729 : Int) = (90423714482357129373241 : Int) * 1898317893973 * 1898317893973 := rfl
  have hBridge6 : (q11EdgeS003G033082F02LogY * q11EdgeS003G033082F02LogY) = N3.frac (90423714482357129373241) (3603610826578086069724729) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G033082F02LogY ^ 2) = (q11EdgeS003G033082F02LogY * q11EdgeS003G033082F02LogY) := pow_two q11EdgeS003G033082F02LogY
  have hBridge8 : (q11EdgeS003G033082F02LogY ^ 2) = N3.frac (90423714482357129373241) (3603610826578086069724729) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G033082F02LogH1 = N3.frac (28251597471944674708707539074854440204524895392471754211216438471418173612148289057704260726357103141) (83475058301720622833344165586957775916654136989331840209647782090440126257988808519391663588711838095) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G033082F02LogH2 = N3.frac (4717546060563918613943428966721778169643679592450759406329657933890727743136) (23164282248809537223355969897372392117642685951117296919380991894528754882055) := rfl
  have hInt19 : (3603610826578086069724729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (23164282248809537223355969897372392117642685951117296919380991894528754882055 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (83475058301720622833344165586957775916654136989331840209647782090440126257988808519391663588711838095 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (90423714482357129373241 : Int) * (4717546060563918613943428966721778169643679592450759406329657933890727743136 : Int) * (83475058301720622833344165586957775916654136989331840209647782090440126257988808519391663588711838095 : Int) = (426578038037800430926150545868514898973516396027807474667177774604798192818686217907039530119823776 : Int) * 3603610826578086069724729 * 23164282248809537223355969897372392117642685951117296919380991894528754882055 := rfl
  have hBridge23 : ((q11EdgeS003G033082F02LogY ^ 2) * q11EdgeS003G033082F02LogH2) = N3.frac (426578038037800430926150545868514898973516396027807474667177774604798192818686217907039530119823776) (83475058301720622833344165586957775916654136989331840209647782090440126257988808519391663588711838095) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (83475058301720622833344165586957775916654136989331840209647782090440126257988808519391663588711838095 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (83475058301720622833344165586957775916654136989331840209647782090440126257988808519391663588711838095 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 83475058301720622833344165586957775916654136989331840209647782090440126257988808519391663588711838095 + (426578038037800430926150545868514898973516396027807474667177774604798192818686217907039530119823776 : Int) * 3) * (83475058301720622833344165586957775916654136989331840209647782090440126257988808519391663588711838095 : Int) = (28251597471944674708707539074854440204524895392471754211216438471418173612148289057704260726357103141 : Int) * 3 * 83475058301720622833344165586957775916654136989331840209647782090440126257988808519391663588711838095 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS003G033082F02LogY ^ 2) * q11EdgeS003G033082F02LogH2)) = N3.frac (28251597471944674708707539074854440204524895392471754211216438471418173612148289057704260726357103141) (83475058301720622833344165586957775916654136989331840209647782090440126257988808519391663588711838095) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (83475058301720622833344165586957775916654136989331840209647782090440126257988808519391663588711838095 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (83475058301720622833344165586957775916654136989331840209647782090440126257988808519391663588711838095 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (28251597471944674708707539074854440204524895392471754211216438471418173612148289057704260726357103141 : Int) * 83475058301720622833344165586957775916654136989331840209647782090440126257988808519391663588711838095 = (28251597471944674708707539074854440204524895392471754211216438471418173612148289057704260726357103141 : Int) * 83475058301720622833344165586957775916654136989331840209647782090440126257988808519391663588711838095 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS003G033082F02LogY ^ 2) * q11EdgeS003G033082F02LogH2)) = q11EdgeS003G033082F02LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G033082F02LogY ^ 2) 1 4 q11EdgeS003G033082F02LogH2 q11EdgeS003G033082F02LogH1 q11EdgeS003G033082F02LogH2_exact hBridge32
theorem q11EdgeS003G033082F02LogH0_exact : hsum (q11EdgeS003G033082F02LogY ^ 2) 0 6 = q11EdgeS003G033082F02LogH0 := by
  have hBridge1 : q11EdgeS003G033082F02LogY = N3.frac (-300705361579) (1898317893973) := rfl
  have hInt2 : (1898317893973 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1898317893973 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3603610826578086069724729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-300705361579 : Int) * (-300705361579 : Int) * (3603610826578086069724729 : Int) = (90423714482357129373241 : Int) * 1898317893973 * 1898317893973 := rfl
  have hBridge6 : (q11EdgeS003G033082F02LogY * q11EdgeS003G033082F02LogY) = N3.frac (90423714482357129373241) (3603610826578086069724729) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G033082F02LogY ^ 2) = (q11EdgeS003G033082F02LogY * q11EdgeS003G033082F02LogY) := pow_two q11EdgeS003G033082F02LogY
  have hBridge8 : (q11EdgeS003G033082F02LogY ^ 2) = N3.frac (90423714482357129373241) (3603610826578086069724729) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G033082F02LogH0 = N3.frac (303366238228790986989844864865310586446211978991398380675828442558007532511958599211121020606036528485830225240702433988201236) (300811623845317379243386115211004941771773103882755049553040031677471847534624301902287842268226799438320276689086540265751255) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G033082F02LogH1 = N3.frac (28251597471944674708707539074854440204524895392471754211216438471418173612148289057704260726357103141) (83475058301720622833344165586957775916654136989331840209647782090440126257988808519391663588711838095) := rfl
  have hInt19 : (3603610826578086069724729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (83475058301720622833344165586957775916654136989331840209647782090440126257988808519391663588711838095 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (300811623845317379243386115211004941771773103882755049553040031677471847534624301902287842268226799438320276689086540265751255 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (90423714482357129373241 : Int) * (28251597471944674708707539074854440204524895392471754211216438471418173612148289057704260726357103141 : Int) * (300811623845317379243386115211004941771773103882755049553040031677471847534624301902287842268226799438320276689086540265751255 : Int) = (2554614383473607746458749654305644674438875108643331122788410880535684977334297308833178337809729047509948551615893722449981 : Int) * 3603610826578086069724729 * 83475058301720622833344165586957775916654136989331840209647782090440126257988808519391663588711838095 := rfl
  have hBridge23 : ((q11EdgeS003G033082F02LogY ^ 2) * q11EdgeS003G033082F02LogH1) = N3.frac (2554614383473607746458749654305644674438875108643331122788410880535684977334297308833178337809729047509948551615893722449981) (300811623845317379243386115211004941771773103882755049553040031677471847534624301902287842268226799438320276689086540265751255) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (300811623845317379243386115211004941771773103882755049553040031677471847534624301902287842268226799438320276689086540265751255 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (300811623845317379243386115211004941771773103882755049553040031677471847534624301902287842268226799438320276689086540265751255 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 300811623845317379243386115211004941771773103882755049553040031677471847534624301902287842268226799438320276689086540265751255 + (2554614383473607746458749654305644674438875108643331122788410880535684977334297308833178337809729047509948551615893722449981 : Int) * 1) * (300811623845317379243386115211004941771773103882755049553040031677471847534624301902287842268226799438320276689086540265751255 : Int) = (303366238228790986989844864865310586446211978991398380675828442558007532511958599211121020606036528485830225240702433988201236 : Int) * 1 * 300811623845317379243386115211004941771773103882755049553040031677471847534624301902287842268226799438320276689086540265751255 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS003G033082F02LogY ^ 2) * q11EdgeS003G033082F02LogH1)) = N3.frac (303366238228790986989844864865310586446211978991398380675828442558007532511958599211121020606036528485830225240702433988201236) (300811623845317379243386115211004941771773103882755049553040031677471847534624301902287842268226799438320276689086540265751255) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (300811623845317379243386115211004941771773103882755049553040031677471847534624301902287842268226799438320276689086540265751255 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (300811623845317379243386115211004941771773103882755049553040031677471847534624301902287842268226799438320276689086540265751255 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (303366238228790986989844864865310586446211978991398380675828442558007532511958599211121020606036528485830225240702433988201236 : Int) * 300811623845317379243386115211004941771773103882755049553040031677471847534624301902287842268226799438320276689086540265751255 = (303366238228790986989844864865310586446211978991398380675828442558007532511958599211121020606036528485830225240702433988201236 : Int) * 300811623845317379243386115211004941771773103882755049553040031677471847534624301902287842268226799438320276689086540265751255 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS003G033082F02LogY ^ 2) * q11EdgeS003G033082F02LogH1)) = q11EdgeS003G033082F02LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G033082F02LogY ^ 2) 0 5 q11EdgeS003G033082F02LogH1 q11EdgeS003G033082F02LogH0 q11EdgeS003G033082F02LogH1_exact hBridge32
theorem q11EdgeS003G033082F02LogP0_exact : (q11EdgeS003G033082F02LogY ^ 2) ^ (0 : Nat) = q11EdgeS003G033082F02LogP0 := by
  have hBridge1 : q11EdgeS003G033082F02LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS003G033082F02LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS003G033082F02LogP1_exact : (q11EdgeS003G033082F02LogY ^ 2) ^ (1 : Nat) = q11EdgeS003G033082F02LogP1 := by
  have hBridge1 : q11EdgeS003G033082F02LogP1 = N3.frac (90423714482357129373241) (3603610826578086069724729) := rfl
  have hBridge2 : q11EdgeS003G033082F02LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS003G033082F02LogY = N3.frac (-300705361579) (1898317893973) := rfl
  have hInt4 : (1898317893973 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1898317893973 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3603610826578086069724729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-300705361579 : Int) * (-300705361579 : Int) * (3603610826578086069724729 : Int) = (90423714482357129373241 : Int) * 1898317893973 * 1898317893973 := rfl
  have hBridge8 : (q11EdgeS003G033082F02LogY * q11EdgeS003G033082F02LogY) = N3.frac (90423714482357129373241) (3603610826578086069724729) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G033082F02LogY ^ 2) = (q11EdgeS003G033082F02LogY * q11EdgeS003G033082F02LogY) := pow_two q11EdgeS003G033082F02LogY
  have hBridge10 : (q11EdgeS003G033082F02LogY ^ 2) = N3.frac (90423714482357129373241) (3603610826578086069724729) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3603610826578086069724729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (3603610826578086069724729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (90423714482357129373241 : Int) * (3603610826578086069724729 : Int) = (90423714482357129373241 : Int) * 1 * 3603610826578086069724729 := rfl
  have hBridge15 : (q11EdgeS003G033082F02LogP0 * (q11EdgeS003G033082F02LogY ^ 2)) = N3.frac (90423714482357129373241) (3603610826578086069724729) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (3603610826578086069724729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (3603610826578086069724729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (90423714482357129373241 : Int) * 3603610826578086069724729 = (90423714482357129373241 : Int) * 3603610826578086069724729 := rfl
  have hBridge19 : (q11EdgeS003G033082F02LogP0 * (q11EdgeS003G033082F02LogY ^ 2)) = q11EdgeS003G033082F02LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G033082F02LogY ^ 2) 0 q11EdgeS003G033082F02LogP0 q11EdgeS003G033082F02LogP1 q11EdgeS003G033082F02LogP0_exact hBridge19
theorem q11EdgeS003G033082F02LogP2_exact : (q11EdgeS003G033082F02LogY ^ 2) ^ (2 : Nat) = q11EdgeS003G033082F02LogP2 := by
  have hBridge1 : q11EdgeS003G033082F02LogP2 = N3.frac (8176448140786842457282287131341555509486844081) (12986010989430796714773832032642092238925834123441) := rfl
  have hBridge2 : q11EdgeS003G033082F02LogP1 = N3.frac (90423714482357129373241) (3603610826578086069724729) := rfl
  have hBridge3 : q11EdgeS003G033082F02LogY = N3.frac (-300705361579) (1898317893973) := rfl
  have hInt4 : (1898317893973 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1898317893973 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3603610826578086069724729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-300705361579 : Int) * (-300705361579 : Int) * (3603610826578086069724729 : Int) = (90423714482357129373241 : Int) * 1898317893973 * 1898317893973 := rfl
  have hBridge8 : (q11EdgeS003G033082F02LogY * q11EdgeS003G033082F02LogY) = N3.frac (90423714482357129373241) (3603610826578086069724729) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G033082F02LogY ^ 2) = (q11EdgeS003G033082F02LogY * q11EdgeS003G033082F02LogY) := pow_two q11EdgeS003G033082F02LogY
  have hBridge10 : (q11EdgeS003G033082F02LogY ^ 2) = N3.frac (90423714482357129373241) (3603610826578086069724729) := hBridge9.trans hBridge8
  have hInt11 : (3603610826578086069724729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3603610826578086069724729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (12986010989430796714773832032642092238925834123441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (90423714482357129373241 : Int) * (90423714482357129373241 : Int) * (12986010989430796714773832032642092238925834123441 : Int) = (8176448140786842457282287131341555509486844081 : Int) * 3603610826578086069724729 * 3603610826578086069724729 := rfl
  have hBridge15 : (q11EdgeS003G033082F02LogP1 * (q11EdgeS003G033082F02LogY ^ 2)) = N3.frac (8176448140786842457282287131341555509486844081) (12986010989430796714773832032642092238925834123441) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (12986010989430796714773832032642092238925834123441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (12986010989430796714773832032642092238925834123441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (8176448140786842457282287131341555509486844081 : Int) * 12986010989430796714773832032642092238925834123441 = (8176448140786842457282287131341555509486844081 : Int) * 12986010989430796714773832032642092238925834123441 := rfl
  have hBridge19 : (q11EdgeS003G033082F02LogP1 * (q11EdgeS003G033082F02LogY ^ 2)) = q11EdgeS003G033082F02LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G033082F02LogY ^ 2) 1 q11EdgeS003G033082F02LogP1 q11EdgeS003G033082F02LogP2 q11EdgeS003G033082F02LogP1_exact hBridge19
theorem q11EdgeS003G033082F02LogP3_exact : (q11EdgeS003G033082F02LogY ^ 2) ^ (3 : Nat) = q11EdgeS003G033082F02LogP3 := by
  have hBridge1 : q11EdgeS003G033082F02LogP3 = N3.frac (739344812162309230979465558015720280531019441082196728098182620636521) (46796529795574822673446403833075539631601385759832923069456549281876272489) := rfl
  have hBridge2 : q11EdgeS003G033082F02LogP2 = N3.frac (8176448140786842457282287131341555509486844081) (12986010989430796714773832032642092238925834123441) := rfl
  have hBridge3 : q11EdgeS003G033082F02LogY = N3.frac (-300705361579) (1898317893973) := rfl
  have hInt4 : (1898317893973 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1898317893973 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3603610826578086069724729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-300705361579 : Int) * (-300705361579 : Int) * (3603610826578086069724729 : Int) = (90423714482357129373241 : Int) * 1898317893973 * 1898317893973 := rfl
  have hBridge8 : (q11EdgeS003G033082F02LogY * q11EdgeS003G033082F02LogY) = N3.frac (90423714482357129373241) (3603610826578086069724729) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G033082F02LogY ^ 2) = (q11EdgeS003G033082F02LogY * q11EdgeS003G033082F02LogY) := pow_two q11EdgeS003G033082F02LogY
  have hBridge10 : (q11EdgeS003G033082F02LogY ^ 2) = N3.frac (90423714482357129373241) (3603610826578086069724729) := hBridge9.trans hBridge8
  have hInt11 : (12986010989430796714773832032642092238925834123441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3603610826578086069724729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (46796529795574822673446403833075539631601385759832923069456549281876272489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (8176448140786842457282287131341555509486844081 : Int) * (90423714482357129373241 : Int) * (46796529795574822673446403833075539631601385759832923069456549281876272489 : Int) = (739344812162309230979465558015720280531019441082196728098182620636521 : Int) * 12986010989430796714773832032642092238925834123441 * 3603610826578086069724729 := rfl
  have hBridge15 : (q11EdgeS003G033082F02LogP2 * (q11EdgeS003G033082F02LogY ^ 2)) = N3.frac (739344812162309230979465558015720280531019441082196728098182620636521) (46796529795574822673446403833075539631601385759832923069456549281876272489) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (46796529795574822673446403833075539631601385759832923069456549281876272489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (46796529795574822673446403833075539631601385759832923069456549281876272489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (739344812162309230979465558015720280531019441082196728098182620636521 : Int) * 46796529795574822673446403833075539631601385759832923069456549281876272489 = (739344812162309230979465558015720280531019441082196728098182620636521 : Int) * 46796529795574822673446403833075539631601385759832923069456549281876272489 := rfl
  have hBridge19 : (q11EdgeS003G033082F02LogP2 * (q11EdgeS003G033082F02LogY ^ 2)) = q11EdgeS003G033082F02LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G033082F02LogY ^ 2) 2 q11EdgeS003G033082F02LogP2 q11EdgeS003G033082F02LogP3 q11EdgeS003G033082F02LogP2_exact hBridge19
theorem q11EdgeS003G033082F02LogP4_exact : (q11EdgeS003G033082F02LogY ^ 2) ^ (4 : Nat) = q11EdgeS003G033082F02LogP4 := by
  have hBridge1 : q11EdgeS003G033082F02LogP4 = N3.frac (66854304198976612693256693192589222349589145792218993702557123195800460859016201617204734561) (168636481417617419865341748660520759427584115129963313554844004223111366177755168726043764825680481) := rfl
  have hBridge2 : q11EdgeS003G033082F02LogP3 = N3.frac (739344812162309230979465558015720280531019441082196728098182620636521) (46796529795574822673446403833075539631601385759832923069456549281876272489) := rfl
  have hBridge3 : q11EdgeS003G033082F02LogY = N3.frac (-300705361579) (1898317893973) := rfl
  have hInt4 : (1898317893973 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1898317893973 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3603610826578086069724729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-300705361579 : Int) * (-300705361579 : Int) * (3603610826578086069724729 : Int) = (90423714482357129373241 : Int) * 1898317893973 * 1898317893973 := rfl
  have hBridge8 : (q11EdgeS003G033082F02LogY * q11EdgeS003G033082F02LogY) = N3.frac (90423714482357129373241) (3603610826578086069724729) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G033082F02LogY ^ 2) = (q11EdgeS003G033082F02LogY * q11EdgeS003G033082F02LogY) := pow_two q11EdgeS003G033082F02LogY
  have hBridge10 : (q11EdgeS003G033082F02LogY ^ 2) = N3.frac (90423714482357129373241) (3603610826578086069724729) := hBridge9.trans hBridge8
  have hInt11 : (46796529795574822673446403833075539631601385759832923069456549281876272489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3603610826578086069724729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (168636481417617419865341748660520759427584115129963313554844004223111366177755168726043764825680481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (739344812162309230979465558015720280531019441082196728098182620636521 : Int) * (90423714482357129373241 : Int) * (168636481417617419865341748660520759427584115129963313554844004223111366177755168726043764825680481 : Int) = (66854304198976612693256693192589222349589145792218993702557123195800460859016201617204734561 : Int) * 46796529795574822673446403833075539631601385759832923069456549281876272489 * 3603610826578086069724729 := rfl
  have hBridge15 : (q11EdgeS003G033082F02LogP3 * (q11EdgeS003G033082F02LogY ^ 2)) = N3.frac (66854304198976612693256693192589222349589145792218993702557123195800460859016201617204734561) (168636481417617419865341748660520759427584115129963313554844004223111366177755168726043764825680481) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (168636481417617419865341748660520759427584115129963313554844004223111366177755168726043764825680481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (168636481417617419865341748660520759427584115129963313554844004223111366177755168726043764825680481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (66854304198976612693256693192589222349589145792218993702557123195800460859016201617204734561 : Int) * 168636481417617419865341748660520759427584115129963313554844004223111366177755168726043764825680481 = (66854304198976612693256693192589222349589145792218993702557123195800460859016201617204734561 : Int) * 168636481417617419865341748660520759427584115129963313554844004223111366177755168726043764825680481 := rfl
  have hBridge19 : (q11EdgeS003G033082F02LogP3 * (q11EdgeS003G033082F02LogY ^ 2)) = q11EdgeS003G033082F02LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G033082F02LogY ^ 2) 3 q11EdgeS003G033082F02LogP3 q11EdgeS003G033082F02LogP4 q11EdgeS003G033082F02LogP3_exact hBridge19
theorem q11EdgeS003G033082F02LogP5_exact : (q11EdgeS003G033082F02LogY ^ 2) ^ (5 : Nat) = q11EdgeS003G033082F02LogP5 := by
  have hBridge1 : q11EdgeS003G033082F02LogP5 = N3.frac (6045214514804910578527583944226920847876659729405562344808013082787970205545613711956146985429878429858147701282201) (607700250192560362107850737800009983377319401783343534450585922580751207140655155358157257107528887754182377149669778314649) := rfl
  have hBridge2 : q11EdgeS003G033082F02LogP4 = N3.frac (66854304198976612693256693192589222349589145792218993702557123195800460859016201617204734561) (168636481417617419865341748660520759427584115129963313554844004223111366177755168726043764825680481) := rfl
  have hBridge3 : q11EdgeS003G033082F02LogY = N3.frac (-300705361579) (1898317893973) := rfl
  have hInt4 : (1898317893973 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1898317893973 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3603610826578086069724729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-300705361579 : Int) * (-300705361579 : Int) * (3603610826578086069724729 : Int) = (90423714482357129373241 : Int) * 1898317893973 * 1898317893973 := rfl
  have hBridge8 : (q11EdgeS003G033082F02LogY * q11EdgeS003G033082F02LogY) = N3.frac (90423714482357129373241) (3603610826578086069724729) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G033082F02LogY ^ 2) = (q11EdgeS003G033082F02LogY * q11EdgeS003G033082F02LogY) := pow_two q11EdgeS003G033082F02LogY
  have hBridge10 : (q11EdgeS003G033082F02LogY ^ 2) = N3.frac (90423714482357129373241) (3603610826578086069724729) := hBridge9.trans hBridge8
  have hInt11 : (168636481417617419865341748660520759427584115129963313554844004223111366177755168726043764825680481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3603610826578086069724729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (607700250192560362107850737800009983377319401783343534450585922580751207140655155358157257107528887754182377149669778314649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (66854304198976612693256693192589222349589145792218993702557123195800460859016201617204734561 : Int) * (90423714482357129373241 : Int) * (607700250192560362107850737800009983377319401783343534450585922580751207140655155358157257107528887754182377149669778314649 : Int) = (6045214514804910578527583944226920847876659729405562344808013082787970205545613711956146985429878429858147701282201 : Int) * 168636481417617419865341748660520759427584115129963313554844004223111366177755168726043764825680481 * 3603610826578086069724729 := rfl
  have hBridge15 : (q11EdgeS003G033082F02LogP4 * (q11EdgeS003G033082F02LogY ^ 2)) = N3.frac (6045214514804910578527583944226920847876659729405562344808013082787970205545613711956146985429878429858147701282201) (607700250192560362107850737800009983377319401783343534450585922580751207140655155358157257107528887754182377149669778314649) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (607700250192560362107850737800009983377319401783343534450585922580751207140655155358157257107528887754182377149669778314649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (607700250192560362107850737800009983377319401783343534450585922580751207140655155358157257107528887754182377149669778314649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (6045214514804910578527583944226920847876659729405562344808013082787970205545613711956146985429878429858147701282201 : Int) * 607700250192560362107850737800009983377319401783343534450585922580751207140655155358157257107528887754182377149669778314649 = (6045214514804910578527583944226920847876659729405562344808013082787970205545613711956146985429878429858147701282201 : Int) * 607700250192560362107850737800009983377319401783343534450585922580751207140655155358157257107528887754182377149669778314649 := rfl
  have hBridge19 : (q11EdgeS003G033082F02LogP4 * (q11EdgeS003G033082F02LogY ^ 2)) = q11EdgeS003G033082F02LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G033082F02LogY ^ 2) 4 q11EdgeS003G033082F02LogP4 q11EdgeS003G033082F02LogP5 q11EdgeS003G033082F02LogP4_exact hBridge19
theorem q11EdgeS003G033082F02LogP6_exact : (q11EdgeS003G033082F02LogY ^ 2) ^ (6 : Nat) = q11EdgeS003G033082F02LogP6 := by
  have hBridge1 : q11EdgeS003G033082F02LogP6 = N3.frac (546630751271320319755099364164361109733044210266317456844405443241440482453310023361787911682723935454447455544736434001630999335198983441) (2189915200908122154754882805726151464730206275932713819200661358897338976374916908070338709568577831951386076887004867468418037593393914292978255121) := rfl
  have hBridge2 : q11EdgeS003G033082F02LogP5 = N3.frac (6045214514804910578527583944226920847876659729405562344808013082787970205545613711956146985429878429858147701282201) (607700250192560362107850737800009983377319401783343534450585922580751207140655155358157257107528887754182377149669778314649) := rfl
  have hBridge3 : q11EdgeS003G033082F02LogY = N3.frac (-300705361579) (1898317893973) := rfl
  have hInt4 : (1898317893973 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1898317893973 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3603610826578086069724729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-300705361579 : Int) * (-300705361579 : Int) * (3603610826578086069724729 : Int) = (90423714482357129373241 : Int) * 1898317893973 * 1898317893973 := rfl
  have hBridge8 : (q11EdgeS003G033082F02LogY * q11EdgeS003G033082F02LogY) = N3.frac (90423714482357129373241) (3603610826578086069724729) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G033082F02LogY ^ 2) = (q11EdgeS003G033082F02LogY * q11EdgeS003G033082F02LogY) := pow_two q11EdgeS003G033082F02LogY
  have hBridge10 : (q11EdgeS003G033082F02LogY ^ 2) = N3.frac (90423714482357129373241) (3603610826578086069724729) := hBridge9.trans hBridge8
  have hInt11 : (607700250192560362107850737800009983377319401783343534450585922580751207140655155358157257107528887754182377149669778314649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3603610826578086069724729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2189915200908122154754882805726151464730206275932713819200661358897338976374916908070338709568577831951386076887004867468418037593393914292978255121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (6045214514804910578527583944226920847876659729405562344808013082787970205545613711956146985429878429858147701282201 : Int) * (90423714482357129373241 : Int) * (2189915200908122154754882805726151464730206275932713819200661358897338976374916908070338709568577831951386076887004867468418037593393914292978255121 : Int) = (546630751271320319755099364164361109733044210266317456844405443241440482453310023361787911682723935454447455544736434001630999335198983441 : Int) * 607700250192560362107850737800009983377319401783343534450585922580751207140655155358157257107528887754182377149669778314649 * 3603610826578086069724729 := rfl
  have hBridge15 : (q11EdgeS003G033082F02LogP5 * (q11EdgeS003G033082F02LogY ^ 2)) = N3.frac (546630751271320319755099364164361109733044210266317456844405443241440482453310023361787911682723935454447455544736434001630999335198983441) (2189915200908122154754882805726151464730206275932713819200661358897338976374916908070338709568577831951386076887004867468418037593393914292978255121) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (2189915200908122154754882805726151464730206275932713819200661358897338976374916908070338709568577831951386076887004867468418037593393914292978255121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2189915200908122154754882805726151464730206275932713819200661358897338976374916908070338709568577831951386076887004867468418037593393914292978255121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (546630751271320319755099364164361109733044210266317456844405443241440482453310023361787911682723935454447455544736434001630999335198983441 : Int) * 2189915200908122154754882805726151464730206275932713819200661358897338976374916908070338709568577831951386076887004867468418037593393914292978255121 = (546630751271320319755099364164361109733044210266317456844405443241440482453310023361787911682723935454447455544736434001630999335198983441 : Int) * 2189915200908122154754882805726151464730206275932713819200661358897338976374916908070338709568577831951386076887004867468418037593393914292978255121 := rfl
  have hBridge19 : (q11EdgeS003G033082F02LogP5 * (q11EdgeS003G033082F02LogY ^ 2)) = q11EdgeS003G033082F02LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G033082F02LogY ^ 2) 5 q11EdgeS003G033082F02LogP5 q11EdgeS003G033082F02LogP6 q11EdgeS003G033082F02LogP5_exact hBridge19
def q11EdgeS003G033082F02LogPositive : QI := ⟨((3459319726837 : Rat) / 1099511627776), ((1729659863509 : Rat) / 549755813888)⟩
theorem q11EdgeS003G033082F02LogPositive_exact : logPos q11EdgeS003G033082F02LogArgument q11EdgeS003G033082F02LogK = q11EdgeS003G033082F02LogPositive := by
  refine q11LogPos082_exact q11EdgeS003G033082F02LogArgument q11EdgeS003G033082F02LogK q11EdgeS003G033082F02LogDown q11EdgeS003G033082F02LogUp q11EdgeS003G033082F02LogY q11EdgeS003G033082F02LogH0 q11EdgeS003G033082F02LogP6 q11EdgeS003G033082F02LogPositive
    q11EdgeS003G033082F02LogDown_exact q11EdgeS003G033082F02LogUp_exact q11EdgeS003G033082F02LogY_exact q11EdgeS003G033082F02LogH0_exact q11EdgeS003G033082F02LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G033082F02LogDown = N3.frac (798806266197) (1099511627776) := rfl
  have hBridge5 : q11EdgeS003G033082F02LogUp = N3.frac (399403133099) (549755813888) := rfl
  have hBridge6 : q11EdgeS003G033082F02LogY = N3.frac (-300705361579) (1898317893973) := rfl
  have hBridge7 : q11EdgeS003G033082F02LogH0 = N3.frac (303366238228790986989844864865310586446211978991398380675828442558007532511958599211121020606036528485830225240702433988201236) (300811623845317379243386115211004941771773103882755049553040031677471847534624301902287842268226799438320276689086540265751255) := rfl
  have hBridge8 : q11EdgeS003G033082F02LogP6 = N3.frac (546630751271320319755099364164361109733044210266317456844405443241440482453310023361787911682723935454447455544736434001630999335198983441) (2189915200908122154754882805726151464730206275932713819200661358897338976374916908070338709568577831951386076887004867468418037593393914292978255121) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt11 : (0 : Int) * 1099511627776 < (798806266197 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 798806266196 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS003G033082F02LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1898317893973 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1898317893972 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-300705361579 : Int) * 1 < (0 : Int) * 1898317893973 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 300705361578 rfl
  have hBridge16 : q11EdgeS003G033082F02LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS003G033082F02LogY) = N3.frac (300705361579) (1898317893973) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-300705361579) (1898317893973))
  have hInt18 : (1898317893973 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (300811623845317379243386115211004941771773103882755049553040031677471847534624301902287842268226799438320276689086540265751255 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (571036088260641155283080474416624841577087813780716914780558207893739564000925356984936394365062709282870406957089406430421786132281686115 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-300705361579 : Int) * (303366238228790986989844864865310586446211978991398380675828442558007532511958599211121020606036528485830225240702433988201236 : Int) * (571036088260641155283080474416624841577087813780716914780558207893739564000925356984936394365062709282870406957089406430421786132281686115 : Int) = (-91223854357449646270797584890439613031444709777489601791960078204778086745814108717258490659265724008413511259012437720367431691194711644 : Int) * 1898317893973 * 300811623845317379243386115211004941771773103882755049553040031677471847534624301902287842268226799438320276689086540265751255 := rfl
  have hBridge22 : (q11EdgeS003G033082F02LogY * q11EdgeS003G033082F02LogH0) = N3.frac (-91223854357449646270797584890439613031444709777489601791960078204778086745814108717258490659265724008413511259012437720367431691194711644) (571036088260641155283080474416624841577087813780716914780558207893739564000925356984936394365062709282870406957089406430421786132281686115) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (571036088260641155283080474416624841577087813780716914780558207893739564000925356984936394365062709282870406957089406430421786132281686115 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (571036088260641155283080474416624841577087813780716914780558207893739564000925356984936394365062709282870406957089406430421786132281686115 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-91223854357449646270797584890439613031444709777489601791960078204778086745814108717258490659265724008413511259012437720367431691194711644 : Int) * (571036088260641155283080474416624841577087813780716914780558207893739564000925356984936394365062709282870406957089406430421786132281686115 : Int) = (-182447708714899292541595169780879226062889419554979203583920156409556173491628217434516981318531448016827022518024875440734863382389423288 : Int) * 1 * 571036088260641155283080474416624841577087813780716914780558207893739564000925356984936394365062709282870406957089406430421786132281686115 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS003G033082F02LogY * q11EdgeS003G033082F02LogH0)) = N3.frac (-182447708714899292541595169780879226062889419554979203583920156409556173491628217434516981318531448016827022518024875440734863382389423288) (571036088260641155283080474416624841577087813780716914780558207893739564000925356984936394365062709282870406957089406430421786132281686115) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (1898317893973 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (2189915200908122154754882805726151464730206275932713819200661358897338976374916908070338709568577831951386076887004867468418037593393914292978255121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (4157155212167365625884511915804497153497054366366456613519512961110756831145919866990954226497001173366689526394373731904447309214257076678041344563181022285733 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (300705361579 : Int) * (546630751271320319755099364164361109733044210266317456844405443241440482453310023361787911682723935454447455544736434001630999335198983441 : Int) * (4157155212167365625884511915804497153497054366366456613519512961110756831145919866990954226497001173366689526394373731904447309214257076678041344563181022285733 : Int) = (164374797711242790684687051030117202687800755412525494745196667153193122072930795560391371114464819338467479803236497796715519530826118937539138613339 : Int) * 1898317893973 * 2189915200908122154754882805726151464730206275932713819200661358897338976374916908070338709568577831951386076887004867468418037593393914292978255121 := rfl
  have hBridge32 : ((-q11EdgeS003G033082F02LogY) * q11EdgeS003G033082F02LogP6) = N3.frac (164374797711242790684687051030117202687800755412525494745196667153193122072930795560391371114464819338467479803236497796715519530826118937539138613339) (4157155212167365625884511915804497153497054366366456613519512961110756831145919866990954226497001173366689526394373731904447309214257076678041344563181022285733) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (1898317893973 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1898317893973 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (3603610826578086069724729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-300705361579 : Int) * (-300705361579 : Int) * (3603610826578086069724729 : Int) = (90423714482357129373241 : Int) * 1898317893973 * 1898317893973 := rfl
  have hBridge37 : (q11EdgeS003G033082F02LogY * q11EdgeS003G033082F02LogY) = N3.frac (90423714482357129373241) (3603610826578086069724729) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS003G033082F02LogY ^ 2) = (q11EdgeS003G033082F02LogY * q11EdgeS003G033082F02LogY) := pow_two q11EdgeS003G033082F02LogY
  have hBridge39 : (q11EdgeS003G033082F02LogY ^ 2) = N3.frac (90423714482357129373241) (3603610826578086069724729) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (3603610826578086069724729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (3603610826578086069724729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 3603610826578086069724729 - (90423714482357129373241 : Int) * 1) * (3603610826578086069724729 : Int) = (3513187112095728940351488 : Int) * 1 * 3603610826578086069724729 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS003G033082F02LogY ^ 2)) = N3.frac (3513187112095728940351488) (3603610826578086069724729) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (4157155212167365625884511915804497153497054366366456613519512961110756831145919866990954226497001173366689526394373731904447309214257076678041344563181022285733 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (3603610826578086069724729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (4052841668320896329755472704011137462841225588121745123522933875394489491969507645873743826541281903434937021542638677735103215610705554423461551994474936139776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (3513187112095728940351488 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (164374797711242790684687051030117202687800755412525494745196667153193122072930795560391371114464819338467479803236497796715519530826118937539138613339 : Int) * 3603610826578086069724729 * (4052841668320896329755472704011137462841225588121745123522933875394489491969507645873743826541281903434937021542638677735103215610705554423461551994474936139776 : Int) = (164374797711242790684687051030117202687800755412525494745196667153193122072930795560391371114464819338467479803236497796715519530826118937539138613339 : Int) * 4157155212167365625884511915804497153497054366366456613519512961110756831145919866990954226497001173366689526394373731904447309214257076678041344563181022285733 * (3513187112095728940351488 : Int) := rfl
  have hBridge50 : (((-q11EdgeS003G033082F02LogY) * q11EdgeS003G033082F02LogP6) / ((1 : Rat) - (q11EdgeS003G033082F02LogY ^ 2))) = N3.frac (164374797711242790684687051030117202687800755412525494745196667153193122072930795560391371114464819338467479803236497796715519530826118937539138613339) (4052841668320896329755472704011137462841225588121745123522933875394489491969507645873743826541281903434937021542638677735103215610705554423461551994474936139776) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (4052841668320896329755472704011137462841225588121745123522933875394489491969507645873743826541281903434937021542638677735103215610705554423461551994474936139776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (2026420834160448164877736352005568731420612794060872561761466937697244745984753822936871913270640951717468510771319338867551607805352777211730775997237468069888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (164374797711242790684687051030117202687800755412525494745196667153193122072930795560391371114464819338467479803236497796715519530826118937539138613339 : Int) * (2026420834160448164877736352005568731420612794060872561761466937697244745984753822936871913270640951717468510771319338867551607805352777211730775997237468069888 : Int) = (164374797711242790684687051030117202687800755412525494745196667153193122072930795560391371114464819338467479803236497796715519530826118937539138613339 : Int) * 1 * 4052841668320896329755472704011137462841225588121745123522933875394489491969507645873743826541281903434937021542638677735103215610705554423461551994474936139776 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS003G033082F02LogY) * q11EdgeS003G033082F02LogP6) / ((1 : Rat) - (q11EdgeS003G033082F02LogY ^ 2)))) = N3.frac (164374797711242790684687051030117202687800755412525494745196667153193122072930795560391371114464819338467479803236497796715519530826118937539138613339) (2026420834160448164877736352005568731420612794060872561761466937697244745984753822936871913270640951717468510771319338867551607805352777211730775997237468069888) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hBridge61 : (q11EdgeS003G033082F02LogK : Rat) = (5 : Rat) := by simp only [q11EdgeS003G033082F02LogK, Int.cast_ofNat]
  have hBridge62 : (q11EdgeS003G033082F02LogK : Rat) = N3.frac (5) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (5 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS003G033082F02LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((399403133099 : Int) * 1099511627776 - (798806266197 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := rfl
  have hBridge71 : (q11EdgeS003G033082F02LogUp - q11EdgeS003G033082F02LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (798806266197 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (798806266197 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 1099511627776 * (798806266197 : Int) = (1 : Int) * 1099511627776 * (798806266197 : Int) := rfl
  have hBridge77 : ((q11EdgeS003G033082F02LogUp - q11EdgeS003G033082F02LogDown) / q11EdgeS003G033082F02LogDown) = N3.frac (1) (798806266197) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (571036088260641155283080474416624841577087813780716914780558207893739564000925356984936394365062709282870406957089406430421786132281686115 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (2026420834160448164877736352005568731420612794060872561761466937697244745984753822936871913270640951717468510771319338867551607805352777211730775997237468069888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (334359437636473947204826498080918840684401111020043972690642044720045383087484380784583865689655757033382304277267690913146015287883208239935578039544182231531520 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-182447708714899292541595169780879226062889419554979203583920156409556173491628217434516981318531448016827022518024875440734863382389423288 : Int) * 2026420834160448164877736352005568731420612794060872561761466937697244745984753822936871913270640951717468510771319338867551607805352777211730775997237468069888 - (164374797711242790684687051030117202687800755412525494745196667153193122072930795560391371114464819338467479803236497796715519530826118937539138613339 : Int) * 571036088260641155283080474416624841577087813780716914780558207893739564000925356984936394365062709282870406957089406430421786132281686115) * (334359437636473947204826498080918840684401111020043972690642044720045383087484380784583865689655757033382304277267690913146015287883208239935578039544182231531520 : Int) = (-106828823175218475415669081482669379266932907422933152699843175152415841793251905088928666459253026044330191398957586621424053895538120451264348637214099259976359 : Int) * 571036088260641155283080474416624841577087813780716914780558207893739564000925356984936394365062709282870406957089406430421786132281686115 * 2026420834160448164877736352005568731420612794060872561761466937697244745984753822936871913270640951717468510771319338867551607805352777211730775997237468069888 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS003G033082F02LogY * q11EdgeS003G033082F02LogH0)) - ((2 : Rat) * (((-q11EdgeS003G033082F02LogY) * q11EdgeS003G033082F02LogP6) / ((1 : Rat) - (q11EdgeS003G033082F02LogY ^ 2))))) = N3.frac (-106828823175218475415669081482669379266932907422933152699843175152415841793251905088928666459253026044330191398957586621424053895538120451264348637214099259976359) (334359437636473947204826498080918840684401111020043972690642044720045383087484380784583865689655757033382304277267690913146015287883208239935578039544182231531520) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (5 : Int) * (693147180559945309417 : Int) * (200000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS003G033082F02LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (334359437636473947204826498080918840684401111020043972690642044720045383087484380784583865689655757033382304277267690913146015287883208239935578039544182231531520 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (6377400162438849395844011270159127057731649608994368985951271910096080457448661437694241822999110356013914189858774011862678819425262608336173592368014950400000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-106828823175218475415669081482669379266932907422933152699843175152415841793251905088928666459253026044330191398957586621424053895538120451264348637214099259976359 : Int) * 200000000000000000000 + (693147180559945309417 : Int) * 334359437636473947204826498080918840684401111020043972690642044720045383087484380784583865689655757033382304277267690913146015287883208239935578039544182231531520) * (6377400162438849395844011270159127057731649608994368985951271910096080457448661437694241822999110356013914189858774011862678819425262608336173592368014950400000000000000000000 : Int) = (20064786611202915699883467938422806369742963367320602489662552016626132598077247046689844232846403107334931827561488066087825240480821101559220785256054856176016402281832742709 : Int) * 334359437636473947204826498080918840684401111020043972690642044720045383087484380784583865689655757033382304277267690913146015287883208239935578039544182231531520 * 200000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS003G033082F02LogY * q11EdgeS003G033082F02LogH0)) - ((2 : Rat) * (((-q11EdgeS003G033082F02LogY) * q11EdgeS003G033082F02LogP6) / ((1 : Rat) - (q11EdgeS003G033082F02LogY ^ 2))))) + ((q11EdgeS003G033082F02LogK : Rat) * L2.lo)) = N3.frac (20064786611202915699883467938422806369742963367320602489662552016626132598077247046689844232846403107334931827561488066087825240480821101559220785256054856176016402281832742709) (6377400162438849395844011270159127057731649608994368985951271910096080457448661437694241822999110356013914189858774011862678819425262608336173592368014950400000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (571036088260641155283080474416624841577087813780716914780558207893739564000925356984936394365062709282870406957089406430421786132281686115 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (2026420834160448164877736352005568731420612794060872561761466937697244745984753822936871913270640951717468510771319338867551607805352777211730775997237468069888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (334359437636473947204826498080918840684401111020043972690642044720045383087484380784583865689655757033382304277267690913146015287883208239935578039544182231531520 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-182447708714899292541595169780879226062889419554979203583920156409556173491628217434516981318531448016827022518024875440734863382389423288 : Int) * 2026420834160448164877736352005568731420612794060872561761466937697244745984753822936871913270640951717468510771319338867551607805352777211730775997237468069888 + (164374797711242790684687051030117202687800755412525494745196667153193122072930795560391371114464819338467479803236497796715519530826118937539138613339 : Int) * 571036088260641155283080474416624841577087813780716914780558207893739564000925356984936394365062709282870406957089406430421786132281686115) * (334359437636473947204826498080918840684401111020043972690642044720045383087484380784583865689655757033382304277267690913146015287883208239935578039544182231531520 : Int) = (-106828823120974792170958960556722652426994230535958903413709761886500941632698174804861503924323873576556801017263318286356009622621999006091729387826183517574489 : Int) * 571036088260641155283080474416624841577087813780716914780558207893739564000925356984936394365062709282870406957089406430421786132281686115 * 2026420834160448164877736352005568731420612794060872561761466937697244745984753822936871913270640951717468510771319338867551607805352777211730775997237468069888 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS003G033082F02LogY * q11EdgeS003G033082F02LogH0)) + ((2 : Rat) * (((-q11EdgeS003G033082F02LogY) * q11EdgeS003G033082F02LogP6) / ((1 : Rat) - (q11EdgeS003G033082F02LogY ^ 2))))) = N3.frac (-106828823120974792170958960556722652426994230535958903413709761886500941632698174804861503924323873576556801017263318286356009622621999006091729387826183517574489) (334359437636473947204826498080918840684401111020043972690642044720045383087484380784583865689655757033382304277267690913146015287883208239935578039544182231531520) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (334359437636473947204826498080918840684401111020043972690642044720045383087484380784583865689655757033382304277267690913146015287883208239935578039544182231531520 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (798806266197 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (334359437636473947204826498080918840684401111020043972690642044720045383087484380784583865689655757033382304277267690913146015287883208239935578039544182231531520 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-106828823120974792170958960556722652426994230535958903413709761886500941632698174804861503924323873576556801017263318286356009622621999006091729387826183517574489 : Int) * 798806266197 + (1 : Int) * 334359437636473947204826498080918840684401111020043972690642044720045383087484380784583865689655757033382304277267690913146015287883208239935578039544182231531520) * (334359437636473947204826498080918840684401111020043972690642044720045383087484380784583865689655757033382304277267690913146015287883208239935578039544182231531520 : Int) = (-106828823120556218291677429115923507763995946866920008783632609073373856146698732804558523944038019372236698101618034615164643670457013206254023801185345152554329 : Int) * 334359437636473947204826498080918840684401111020043972690642044720045383087484380784583865689655757033382304277267690913146015287883208239935578039544182231531520 * 798806266197 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS003G033082F02LogY * q11EdgeS003G033082F02LogH0)) + ((2 : Rat) * (((-q11EdgeS003G033082F02LogY) * q11EdgeS003G033082F02LogP6) / ((1 : Rat) - (q11EdgeS003G033082F02LogY ^ 2))))) + ((q11EdgeS003G033082F02LogUp - q11EdgeS003G033082F02LogDown) / q11EdgeS003G033082F02LogDown)) = N3.frac (-106828823120556218291677429115923507763995946866920008783632609073373856146698732804558523944038019372236698101618034615164643670457013206254023801185345152554329) (334359437636473947204826498080918840684401111020043972690642044720045383087484380784583865689655757033382304277267690913146015287883208239935578039544182231531520) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (5 : Int) * (693147180559945309418 : Int) * (100000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS003G033082F02LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (334359437636473947204826498080918840684401111020043972690642044720045383087484380784583865689655757033382304277267690913146015287883208239935578039544182231531520 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (6377400162438849395844011270159127057731649608994368985951271910096080457448661437694241822999110356013914189858774011862678819425262608336173592368014950400000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-106828823120556218291677429115923507763995946866920008783632609073373856146698732804558523944038019372236698101618034615164643670457013206254023801185345152554329 : Int) * 100000000000000000000 + (346573590279972654709 : Int) * 334359437636473947204826498080918840684401111020043972690642044720045383087484380784583865689655757033382304277267690913146015287883208239935578039544182231531520) * (6377400162438849395844011270159127057731649608994368985951271910096080457448661437694241822999110356013914189858774011862678819425262608336173592368014950400000000000000000000 : Int) = (20064786612245515513834263103578755795229739586620257223694850517338378644334387826337106223024557644078408936055060888495096086780325299625475494737640743104988797038106411211 : Int) * 334359437636473947204826498080918840684401111020043972690642044720045383087484380784583865689655757033382304277267690913146015287883208239935578039544182231531520 * 100000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS003G033082F02LogY * q11EdgeS003G033082F02LogH0)) + ((2 : Rat) * (((-q11EdgeS003G033082F02LogY) * q11EdgeS003G033082F02LogP6) / ((1 : Rat) - (q11EdgeS003G033082F02LogY ^ 2))))) + ((q11EdgeS003G033082F02LogUp - q11EdgeS003G033082F02LogDown) / q11EdgeS003G033082F02LogDown)) + ((q11EdgeS003G033082F02LogK : Rat) * L2.hi)) = N3.frac (20064786612245515513834263103578755795229739586620257223694850517338378644334387826337106223024557644078408936055060888495096086780325299625475494737640743104988797038106411211) (6377400162438849395844011270159127057731649608994368985951271910096080457448661437694241822999110356013914189858774011862678819425262608336173592368014950400000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (6377400162438849395844011270159127057731649608994368985951271910096080457448661437694241822999110356013914189858774011862678819425262608336173592368014950400000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (3459319726837 : Int) * 6377400162438849395844011270159127057731649608994368985951271910096080457448661437694241822999110356013914189858774011862678819425262608336173592368014950400000000000000000000 ≤ (20064786611202915699883467938422806369742963367320602489662552016626132598077247046689844232846403107334931827561488066087825240480821101559220785256054856176016402281832742709 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3608758868490576337945942843521312488815468317772146124586198045852381499098986799731305472423883514710013948506303167621162677946106642723349680381257359373159648547185885184 rfl
  have hInt115 : (20064786611202915699883467938422806369742963367320602489662552016626132598077247046689844232846403107334931827561488066087825240480821101559220785256054856176016402281832742709 : Int) * 1099511627776 < ((3459319726837 : Int)+1) * 6377400162438849395844011270159127057731649608994368985951271910096080457448661437694241822999110356013914189858774011862678819425262608336173592368014950400000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2768641293948273057898068426637814568916181291222222861365073864243698958349674637962936350575226841303900241352470844241516141479155965612823911986757591026840351452814114815 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS003G033082F02LogY * q11EdgeS003G033082F02LogH0)) - ((2 : Rat) * (((-q11EdgeS003G033082F02LogY) * q11EdgeS003G033082F02LogP6) / ((1 : Rat) - (q11EdgeS003G033082F02LogY ^ 2))))) + ((q11EdgeS003G033082F02LogK : Rat) * L2.lo))) = N3.frac (3459319726837) 1099511627776 := root129_rdn_cert (3459319726837 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (6377400162438849395844011270159127057731649608994368985951271910096080457448661437694241822999110356013914189858774011862678819425262608336173592368014950400000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((3459319727018 : Int)-1) * 6377400162438849395844011270159127057731649608994368985951271910096080457448661437694241822999110356013914189858774011862678819425262608336173592368014950400000000000000000000 < (20064786612245515513834263103578755795229739586620257223694850517338378644334387826337106223024557644078408936055060888495096086780325299625475494737640743104988797038106411211 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2027348185491230696192623922575784141929062029422597330203199925766950051890689937083796263083737142167468972939916064815942018972064260136582689361685740812467691308225396735 rfl
  have hInt119 : (20064786612245515513834263103578755795229739586620257223694850517338378644334387826337106223024557644078408936055060888495096086780325299625475494737640743104988797038106411211 : Int) * 1099511627776 ≤ (3459319727018 : Int) * 6377400162438849395844011270159127057731649608994368985951271910096080457448661437694241822999110356013914189858774011862678819425262608336173592368014950400000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4350051976947618699651387347583342915802587579571771655748071984329130405557971500610445559915373213846445216918857947046736800453198348199590903006329209587532308691774603264 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS003G033082F02LogY * q11EdgeS003G033082F02LogH0)) + ((2 : Rat) * (((-q11EdgeS003G033082F02LogY) * q11EdgeS003G033082F02LogP6) / ((1 : Rat) - (q11EdgeS003G033082F02LogY ^ 2))))) + ((q11EdgeS003G033082F02LogUp - q11EdgeS003G033082F02LogDown) / q11EdgeS003G033082F02LogDown)) + ((q11EdgeS003G033082F02LogK : Rat) * L2.hi))) = N3.frac (3459319727018) 1099511627776 := root129_rup_cert (3459319727018 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS003G033082F02LogPositive.lo = N3.frac (3459319726837) (1099511627776) := rfl
  have hBridge122 : q11EdgeS003G033082F02LogPositive.hi = N3.frac (1729659863509) (549755813888) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (3459319726837 : Int) * 1099511627776 = (3459319726837 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS003G033082F02LogY * q11EdgeS003G033082F02LogH0)) - ((2 : Rat) * (((-q11EdgeS003G033082F02LogY) * q11EdgeS003G033082F02LogP6) / ((1 : Rat) - (q11EdgeS003G033082F02LogY ^ 2))))) + ((q11EdgeS003G033082F02LogK : Rat) * L2.lo))) = q11EdgeS003G033082F02LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (3459319727018 : Int) * 549755813888 = (1729659863509 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS003G033082F02LogY * q11EdgeS003G033082F02LogH0)) + ((2 : Rat) * (((-q11EdgeS003G033082F02LogY) * q11EdgeS003G033082F02LogP6) / ((1 : Rat) - (q11EdgeS003G033082F02LogY ^ 2))))) + ((q11EdgeS003G033082F02LogUp - q11EdgeS003G033082F02LogDown) / q11EdgeS003G033082F02LogDown)) + ((q11EdgeS003G033082F02LogK : Rat) * L2.hi))) = q11EdgeS003G033082F02LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS003G033082F02LogValue : QI := ⟨((3459319726837 : Rat) / 1099511627776), ((1729659863509 : Rat) / 549755813888)⟩
theorem q11EdgeS003G033082F02LogValue_exact : logI q11EdgeS003G033082F02LogArgument = q11EdgeS003G033082F02LogValue := by
  refine q11LogI082_exact q11EdgeS003G033082F02LogArgument q11EdgeS003G033082F02LogK q11EdgeS003G033082F02LogPositive q11EdgeS003G033082F02LogValue q11EdgeS003G033082F02LogK_exact q11EdgeS003G033082F02LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G033082F02LogArgument = N3.frac (39552399503282750732672150640810085566055721) (1701301249461360788202647913398418025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (1701301249461360788202647913398418025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1701301249461360788202647913398418024999999 rfl
  have hInt7 : (0 : Int) * 1701301249461360788202647913398418025000000 < (39552399503282750732672150640810085566055721 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 39552399503282750732672150640810085566055720 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS003G033082F02LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS003G033082F02LogPositive.lo = N3.frac (3459319726837) (1099511627776) := rfl
  have hBridge10 : q11EdgeS003G033082F02LogPositive.hi = N3.frac (1729659863509) (549755813888) := rfl
  have hBridge11 : q11EdgeS003G033082F02LogValue.lo = N3.frac (3459319726837) (1099511627776) := rfl
  have hBridge12 : q11EdgeS003G033082F02LogValue.hi = N3.frac (1729659863509) (549755813888) := rfl
  have hInt13 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3459319726837 : Int) * 1099511627776 = (3459319726837 : Int) * 1099511627776 := rfl
  have hBridge16 : q11EdgeS003G033082F02LogPositive.lo = q11EdgeS003G033082F02LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1729659863509 : Int) * 549755813888 = (1729659863509 : Int) * 549755813888 := rfl
  have hBridge20 : q11EdgeS003G033082F02LogPositive.hi = q11EdgeS003G033082F02LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS003G033082F02AtanMagnitude : Rat := ((6260686703266141066061 : Rat) / 596826194825000000000)
def q11EdgeS003G033082F02AtanReduced : Rat := ((596826194825000000000 : Rat) / 6260686703266141066061)
def q11EdgeS003G033082F02AtanRatio : Rat := ((596826194825000000000 : Rat) / 6260686703266141066061)
def q11EdgeS003G033082F02AtanDown : Rat := ((13101944165 : Rat) / 137438953472)
def q11EdgeS003G033082F02AtanUp : Rat := ((104815553321 : Rat) / 1099511627776)
def q11EdgeS003G033082F02AtanIndex : Nat := 0
theorem q11EdgeS003G033082F02AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS003G033082F02AtanArgument = q11EdgeS003G033082F02AtanMagnitude := by
  have hBridge1 : q11EdgeS003G033082F02AtanArgument = N3.frac (6260686703266141066061) (596826194825000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (596826194825000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 596826194824999999999 rfl
  have hInt5 : (0 : Int) * 596826194825000000000 ≤ (6260686703266141066061 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6260686703266141066061 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS003G033082F02AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS003G033082F02AtanMagnitude = N3.frac (6260686703266141066061) (596826194825000000000) := rfl
  have hInt8 : (596826194825000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (596826194825000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (6260686703266141066061 : Int) * 596826194825000000000 = (6260686703266141066061 : Int) * 596826194825000000000 := rfl
  have hBridge11 : q11EdgeS003G033082F02AtanArgument = q11EdgeS003G033082F02AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS003G033082F02AtanReduced_exact : q11AtanPArg082 q11EdgeS003G033082F02AtanMagnitude = q11EdgeS003G033082F02AtanReduced := by
  have hBridge1 : q11EdgeS003G033082F02AtanMagnitude = N3.frac (6260686703266141066061) (596826194825000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (596826194825000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 596826194824999999999 rfl
  have hInt5 : (1 : Int) * 596826194825000000000 < (6260686703266141066061 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5663860508441141066060 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS003G033082F02AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (596826194825000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (6260686703266141066061 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (6260686703266141066061 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 596826194825000000000 * (6260686703266141066061 : Int) = (596826194825000000000 : Int) * 1 * (6260686703266141066061 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS003G033082F02AtanMagnitude) = N3.frac (596826194825000000000) (6260686703266141066061) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS003G033082F02AtanReduced = N3.frac (596826194825000000000) (6260686703266141066061) := rfl
  have hInt14 : (6260686703266141066061 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (6260686703266141066061 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (596826194825000000000 : Int) * 6260686703266141066061 = (596826194825000000000 : Int) * 6260686703266141066061 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS003G033082F02AtanMagnitude) = q11EdgeS003G033082F02AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS003G033082F02AtanIndex_exact : atIdx q11EdgeS003G033082F02AtanReduced = q11EdgeS003G033082F02AtanIndex := by
  have hBridge1 : q11EdgeS003G033082F02AtanReduced = N3.frac (596826194825000000000) (6260686703266141066061) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (6260686703266141066061 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6260686703266141066060 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (596826194825000000000 : Int) * 8 < (1 : Int) * 6260686703266141066061 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1486077144666141066060 rfl
  have hBridge13 : q11EdgeS003G033082F02AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS003G033082F02AtanIndex]
theorem q11EdgeS003G033082F02AtanRatio_exact : (q11EdgeS003G033082F02AtanReduced - (q11EdgeS003G033082F02AtanIndex : Rat) / 4) / (1 + q11EdgeS003G033082F02AtanReduced * ((q11EdgeS003G033082F02AtanIndex : Rat) / 4)) = q11EdgeS003G033082F02AtanRatio := by
  have hBridge1 : q11EdgeS003G033082F02AtanReduced = N3.frac (596826194825000000000) (6260686703266141066061) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS003G033082F02AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS003G033082F02AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS003G033082F02AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS003G033082F02AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (6260686703266141066061 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (6260686703266141066061 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((596826194825000000000 : Int) * 1 - (0 : Int) * 6260686703266141066061) * (6260686703266141066061 : Int) = (596826194825000000000 : Int) * 6260686703266141066061 * 1 := rfl
  have hBridge16 : (q11EdgeS003G033082F02AtanReduced - ((q11EdgeS003G033082F02AtanIndex : Rat) / (4 : Rat))) = N3.frac (596826194825000000000) (6260686703266141066061) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (6260686703266141066061 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (596826194825000000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 6260686703266141066061 * 1 := rfl
  have hBridge22 : (q11EdgeS003G033082F02AtanReduced * ((q11EdgeS003G033082F02AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS003G033082F02AtanReduced * ((q11EdgeS003G033082F02AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (6260686703266141066061 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (6260686703266141066061 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (596826194825000000000 : Int) * 1 * (6260686703266141066061 : Int) = (596826194825000000000 : Int) * 6260686703266141066061 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS003G033082F02AtanReduced - ((q11EdgeS003G033082F02AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS003G033082F02AtanReduced * ((q11EdgeS003G033082F02AtanIndex : Rat) / (4 : Rat))))) = N3.frac (596826194825000000000) (6260686703266141066061) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS003G033082F02AtanRatio = N3.frac (596826194825000000000) (6260686703266141066061) := rfl
  have hInt35 : (6260686703266141066061 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (6260686703266141066061 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (596826194825000000000 : Int) * 6260686703266141066061 = (596826194825000000000 : Int) * 6260686703266141066061 := rfl
  have hBridge38 : ((q11EdgeS003G033082F02AtanReduced - ((q11EdgeS003G033082F02AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS003G033082F02AtanReduced * ((q11EdgeS003G033082F02AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS003G033082F02AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS003G033082F02AtanDown_exact : rdn q11EdgeS003G033082F02AtanRatio = q11EdgeS003G033082F02AtanDown := by
  have hBridge1 : q11EdgeS003G033082F02AtanRatio = N3.frac (596826194825000000000) (6260686703266141066061) := rfl
  have hInt2 : 0 < (6260686703266141066061 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (104815553320 : Int) * 6260686703266141066061 ≤ (596826194825000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5384630398841612127480 rfl
  have hInt4 : (596826194825000000000 : Int) * 1099511627776 < ((104815553320 : Int)+1) * 6260686703266141066061 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 876056304424528938580 rfl
  have hBridge5 : (rdn q11EdgeS003G033082F02AtanRatio) = N3.frac (104815553320) 1099511627776 := root129_rdn_cert (104815553320 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS003G033082F02AtanDown = N3.frac (13101944165) (137438953472) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (104815553320 : Int) * 137438953472 = (13101944165 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS003G033082F02AtanRatio) = q11EdgeS003G033082F02AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS003G033082F02AtanUp_exact : rup q11EdgeS003G033082F02AtanRatio = q11EdgeS003G033082F02AtanUp := by
  have hBridge1 : q11EdgeS003G033082F02AtanRatio = N3.frac (596826194825000000000) (6260686703266141066061) := rfl
  have hInt2 : 0 < (6260686703266141066061 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((104815553321 : Int)-1) * 6260686703266141066061 < (596826194825000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5384630398841612127479 rfl
  have hInt4 : (596826194825000000000 : Int) * 1099511627776 ≤ (104815553321 : Int) * 6260686703266141066061 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 876056304424528938581 rfl
  have hBridge5 : (rup q11EdgeS003G033082F02AtanRatio) = N3.frac (104815553321) 1099511627776 := root129_rup_cert (104815553321 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS003G033082F02AtanUp = N3.frac (104815553321) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (104815553321 : Int) * 1099511627776 = (104815553321 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS003G033082F02AtanRatio) = q11EdgeS003G033082F02AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS003G033082F02AtanH0 : Rat := ((1661579822110864653010627143025803172431024039980806910247852640930529623287324794615111323698861345019658703252857 : Rat) / (693 * 2 ^ 370))
def q11EdgeS003G033082F02AtanH1 : Rat := ((29250381372079056613341340242127478878737851302585117145397796502241075923224826796977881951 : Rat) / (693 * 2 ^ 296))
def q11EdgeS003G033082F02AtanH2 : Rat := ((4640704385405949445130836376737919667743593799145797556554471613002797 : Rat) / (3465 * 2 ^ 222))
def q11EdgeS003G033082F02AtanH3 : Rat := ((35076557916515259313373766306032478369208189519 : Rat) / (693 * 2 ^ 148))
def q11EdgeS003G033082F02AtanH4 : Rat := ((206239176778139391477599 : Rat) / (99 * 2 ^ 74))
def q11EdgeS003G033082F02AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS003G033082F02AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS003G033082F02AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS003G033082F02AtanP1 : Rat := ((171660940902777547225 : Rat) / (1 * 2 ^ 74))
def q11EdgeS003G033082F02AtanP2 : Rat := ((29467478631626885550083082773587105200625 : Rat) / (1 * 2 ^ 148))
def q11EdgeS003G033082F02AtanP3 : Rat := ((5058415107937562984764898115281570011923792935408279037015625 : Rat) / (1 * 2 ^ 222))
def q11EdgeS003G033082F02AtanP4 : Rat := ((868332296905387107263704829303467436713570569269220253123065985182850921500390625 : Rat) / (1 * 2 ^ 296))
def q11EdgeS003G033082F02AtanP5 : Rat := ((149058739103048743073264229465438192510613672381024615114957063501249417239825613099641165316884765625 : Rat) / (1 * 2 ^ 370))
def q11EdgeS003G033082F02AtanP6 : Rat := ((25587563404210986981676567289713507189410767322347899525462865246094765336687189799491112681817717491285156088906494140625 : Rat) / (1 * 2 ^ 444))
theorem q11EdgeS003G033082F02AtanH6_exact : hsum (-q11EdgeS003G033082F02AtanDown ^ 2) 6 0 = q11EdgeS003G033082F02AtanH6 := by
  have hBridge1 : q11EdgeS003G033082F02AtanDown = N3.frac (13101944165) (137438953472) := rfl
  have hInt2 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (13101944165 : Int) * (13101944165 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (171660940902777547225 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS003G033082F02AtanDown * q11EdgeS003G033082F02AtanDown) = N3.frac (171660940902777547225) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G033082F02AtanDown ^ 2) = (q11EdgeS003G033082F02AtanDown * q11EdgeS003G033082F02AtanDown) := pow_two q11EdgeS003G033082F02AtanDown
  have hBridge8 : (q11EdgeS003G033082F02AtanDown ^ 2) = N3.frac (171660940902777547225) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G033082F02AtanDown ^ 2)) = N3.frac (-171660940902777547225) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (171660940902777547225) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G033082F02AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS003G033082F02AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS003G033082F02AtanH5_exact : hsum (-q11EdgeS003G033082F02AtanDown ^ 2) 5 1 = q11EdgeS003G033082F02AtanH5 := by
  have hBridge1 : q11EdgeS003G033082F02AtanDown = N3.frac (13101944165) (137438953472) := rfl
  have hInt2 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (13101944165 : Int) * (13101944165 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (171660940902777547225 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS003G033082F02AtanDown * q11EdgeS003G033082F02AtanDown) = N3.frac (171660940902777547225) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G033082F02AtanDown ^ 2) = (q11EdgeS003G033082F02AtanDown * q11EdgeS003G033082F02AtanDown) := pow_two q11EdgeS003G033082F02AtanDown
  have hBridge8 : (q11EdgeS003G033082F02AtanDown ^ 2) = N3.frac (171660940902777547225) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G033082F02AtanDown ^ 2)) = N3.frac (-171660940902777547225) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (171660940902777547225) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G033082F02AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G033082F02AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-171660940902777547225 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS003G033082F02AtanDown ^ 2)) * q11EdgeS003G033082F02AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS003G033082F02AtanDown ^ 2)) * q11EdgeS003G033082F02AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS003G033082F02AtanDown ^ 2)) * q11EdgeS003G033082F02AtanH6)) = q11EdgeS003G033082F02AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G033082F02AtanDown ^ 2) 5 0 q11EdgeS003G033082F02AtanH6 q11EdgeS003G033082F02AtanH5 q11EdgeS003G033082F02AtanH6_exact hBridge33
private theorem root158SharedFracBridge_60ae4e550ec977a4 : q11EdgeS003G033082F02AtanH4 = N3.frac (206239176778139391477599) (((99 * 2 ^ 74 : Nat) : Int)) := by simp only [q11EdgeS003G033082F02AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G033082F02AtanH4_exact : hsum (-q11EdgeS003G033082F02AtanDown ^ 2) 4 2 = q11EdgeS003G033082F02AtanH4 := by
  have hBridge1 : q11EdgeS003G033082F02AtanDown = N3.frac (13101944165) (137438953472) := rfl
  have hInt2 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (13101944165 : Int) * (13101944165 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (171660940902777547225 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS003G033082F02AtanDown * q11EdgeS003G033082F02AtanDown) = N3.frac (171660940902777547225) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G033082F02AtanDown ^ 2) = (q11EdgeS003G033082F02AtanDown * q11EdgeS003G033082F02AtanDown) := pow_two q11EdgeS003G033082F02AtanDown
  have hBridge8 : (q11EdgeS003G033082F02AtanDown ^ 2) = N3.frac (171660940902777547225) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G033082F02AtanDown ^ 2)) = N3.frac (-171660940902777547225) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (171660940902777547225) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G033082F02AtanH4 = N3.frac (206239176778139391477599) (((99 * 2 ^ 74 : Nat) : Int)) := root158SharedFracBridge_60ae4e550ec977a4
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G033082F02AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-171660940902777547225 : Int) * (1 : Int) * (((11 * 2 ^ 74 : Nat) : Int) : Int) = (-171660940902777547225 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS003G033082F02AtanDown ^ 2)) * q11EdgeS003G033082F02AtanH5) = N3.frac (-171660940902777547225) (((11 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 74 : Nat) : Int) + (-171660940902777547225 : Int) * 9) * (((99 * 2 ^ 74 : Nat) : Int) : Int) = (206239176778139391477599 : Int) * 9 * ((11 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS003G033082F02AtanDown ^ 2)) * q11EdgeS003G033082F02AtanH5)) = N3.frac (206239176778139391477599) (((99 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (206239176778139391477599 : Int) * ((99 * 2 ^ 74 : Nat) : Int) = (206239176778139391477599 : Int) * ((99 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS003G033082F02AtanDown ^ 2)) * q11EdgeS003G033082F02AtanH5)) = q11EdgeS003G033082F02AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G033082F02AtanDown ^ 2) 4 1 q11EdgeS003G033082F02AtanH5 q11EdgeS003G033082F02AtanH4 q11EdgeS003G033082F02AtanH5_exact hBridge33
private theorem root158SharedFracBridge_fb8bf7dbb92892a8 : q11EdgeS003G033082F02AtanH3 = N3.frac (35076557916515259313373766306032478369208189519) (((693 * 2 ^ 148 : Nat) : Int)) := by simp only [q11EdgeS003G033082F02AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G033082F02AtanH3_exact : hsum (-q11EdgeS003G033082F02AtanDown ^ 2) 3 3 = q11EdgeS003G033082F02AtanH3 := by
  have hBridge1 : q11EdgeS003G033082F02AtanDown = N3.frac (13101944165) (137438953472) := rfl
  have hInt2 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (13101944165 : Int) * (13101944165 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (171660940902777547225 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS003G033082F02AtanDown * q11EdgeS003G033082F02AtanDown) = N3.frac (171660940902777547225) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G033082F02AtanDown ^ 2) = (q11EdgeS003G033082F02AtanDown * q11EdgeS003G033082F02AtanDown) := pow_two q11EdgeS003G033082F02AtanDown
  have hBridge8 : (q11EdgeS003G033082F02AtanDown ^ 2) = N3.frac (171660940902777547225) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G033082F02AtanDown ^ 2)) = N3.frac (-171660940902777547225) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (171660940902777547225) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G033082F02AtanH3 = N3.frac (35076557916515259313373766306032478369208189519) (((693 * 2 ^ 148 : Nat) : Int)) := root158SharedFracBridge_fb8bf7dbb92892a8
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G033082F02AtanH4 = N3.frac (206239176778139391477599) (((99 * 2 ^ 74 : Nat) : Int)) := root158SharedFracBridge_60ae4e550ec977a4
  have hInt20 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-171660940902777547225 : Int) * (206239176778139391477599 : Int) * (((99 * 2 ^ 148 : Nat) : Int) : Int) = (-35403211136749677545544491120360893752112775 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * ((99 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G033082F02AtanDown ^ 2)) * q11EdgeS003G033082F02AtanH4) = N3.frac (-35403211136749677545544491120360893752112775) (((99 * 2 ^ 148 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 148 : Nat) : Int) + (-35403211136749677545544491120360893752112775 : Int) * 7) * (((693 * 2 ^ 148 : Nat) : Int) : Int) = (35076557916515259313373766306032478369208189519 : Int) * 7 * ((99 * 2 ^ 148 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS003G033082F02AtanDown ^ 2)) * q11EdgeS003G033082F02AtanH4)) = N3.frac (35076557916515259313373766306032478369208189519) (((693 * 2 ^ 148 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (35076557916515259313373766306032478369208189519 : Int) * ((693 * 2 ^ 148 : Nat) : Int) = (35076557916515259313373766306032478369208189519 : Int) * ((693 * 2 ^ 148 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS003G033082F02AtanDown ^ 2)) * q11EdgeS003G033082F02AtanH4)) = q11EdgeS003G033082F02AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G033082F02AtanDown ^ 2) 3 2 q11EdgeS003G033082F02AtanH4 q11EdgeS003G033082F02AtanH3 q11EdgeS003G033082F02AtanH4_exact hBridge33
private theorem root158SharedFracBridge_fc40fbea4de724fa : q11EdgeS003G033082F02AtanH2 = N3.frac (4640704385405949445130836376737919667743593799145797556554471613002797) (((3465 * 2 ^ 222 : Nat) : Int)) := by simp only [q11EdgeS003G033082F02AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G033082F02AtanH2_exact : hsum (-q11EdgeS003G033082F02AtanDown ^ 2) 2 4 = q11EdgeS003G033082F02AtanH2 := by
  have hBridge1 : q11EdgeS003G033082F02AtanDown = N3.frac (13101944165) (137438953472) := rfl
  have hInt2 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (13101944165 : Int) * (13101944165 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (171660940902777547225 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS003G033082F02AtanDown * q11EdgeS003G033082F02AtanDown) = N3.frac (171660940902777547225) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G033082F02AtanDown ^ 2) = (q11EdgeS003G033082F02AtanDown * q11EdgeS003G033082F02AtanDown) := pow_two q11EdgeS003G033082F02AtanDown
  have hBridge8 : (q11EdgeS003G033082F02AtanDown ^ 2) = N3.frac (171660940902777547225) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G033082F02AtanDown ^ 2)) = N3.frac (-171660940902777547225) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (171660940902777547225) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G033082F02AtanH2 = N3.frac (4640704385405949445130836376737919667743593799145797556554471613002797) (((3465 * 2 ^ 222 : Nat) : Int)) := root158SharedFracBridge_fc40fbea4de724fa
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G033082F02AtanH3 = N3.frac (35076557916515259313373766306032478369208189519) (((693 * 2 ^ 148 : Nat) : Int)) := root158SharedFracBridge_fb8bf7dbb92892a8
  have hInt20 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-171660940902777547225 : Int) * (35076557916515259313373766306032478369208189519 : Int) * (((693 * 2 ^ 222 : Nat) : Int) : Int) = (-6021274935579779859044797417646269292808294411871325159345772534775 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * ((693 * 2 ^ 148 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G033082F02AtanDown ^ 2)) * q11EdgeS003G033082F02AtanH3) = N3.frac (-6021274935579779859044797417646269292808294411871325159345772534775) (((693 * 2 ^ 222 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 222 : Nat) : Int) + (-6021274935579779859044797417646269292808294411871325159345772534775 : Int) * 5) * (((3465 * 2 ^ 222 : Nat) : Int) : Int) = (4640704385405949445130836376737919667743593799145797556554471613002797 : Int) * 5 * ((693 * 2 ^ 222 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS003G033082F02AtanDown ^ 2)) * q11EdgeS003G033082F02AtanH3)) = N3.frac (4640704385405949445130836376737919667743593799145797556554471613002797) (((3465 * 2 ^ 222 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (4640704385405949445130836376737919667743593799145797556554471613002797 : Int) * ((3465 * 2 ^ 222 : Nat) : Int) = (4640704385405949445130836376737919667743593799145797556554471613002797 : Int) * ((3465 * 2 ^ 222 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS003G033082F02AtanDown ^ 2)) * q11EdgeS003G033082F02AtanH3)) = q11EdgeS003G033082F02AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G033082F02AtanDown ^ 2) 2 3 q11EdgeS003G033082F02AtanH3 q11EdgeS003G033082F02AtanH2 q11EdgeS003G033082F02AtanH3_exact hBridge33
private theorem root158SharedFracBridge_f2e86f7a5733cef2 : q11EdgeS003G033082F02AtanH1 = N3.frac (29250381372079056613341340242127478878737851302585117145397796502241075923224826796977881951) (((693 * 2 ^ 296 : Nat) : Int)) := by simp only [q11EdgeS003G033082F02AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G033082F02AtanH1_exact : hsum (-q11EdgeS003G033082F02AtanDown ^ 2) 1 5 = q11EdgeS003G033082F02AtanH1 := by
  have hBridge1 : q11EdgeS003G033082F02AtanDown = N3.frac (13101944165) (137438953472) := rfl
  have hInt2 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (13101944165 : Int) * (13101944165 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (171660940902777547225 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS003G033082F02AtanDown * q11EdgeS003G033082F02AtanDown) = N3.frac (171660940902777547225) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G033082F02AtanDown ^ 2) = (q11EdgeS003G033082F02AtanDown * q11EdgeS003G033082F02AtanDown) := pow_two q11EdgeS003G033082F02AtanDown
  have hBridge8 : (q11EdgeS003G033082F02AtanDown ^ 2) = N3.frac (171660940902777547225) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G033082F02AtanDown ^ 2)) = N3.frac (-171660940902777547225) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (171660940902777547225) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G033082F02AtanH1 = N3.frac (29250381372079056613341340242127478878737851302585117145397796502241075923224826796977881951) (((693 * 2 ^ 296 : Nat) : Int)) := root158SharedFracBridge_f2e86f7a5733cef2
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G033082F02AtanH2 = N3.frac (4640704385405949445130836376737919667743593799145797556554471613002797) (((3465 * 2 ^ 222 : Nat) : Int)) := root158SharedFracBridge_fc40fbea4de724fa
  have hInt20 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((693 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-171660940902777547225 : Int) * (4640704385405949445130836376737919667743593799145797556554471613002797 : Int) * (((693 * 2 ^ 296 : Nat) : Int) : Int) = (-159325536250086257159344384282918321442723630966837473161481235312804092108346898544917665 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * ((3465 * 2 ^ 222 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G033082F02AtanDown ^ 2)) * q11EdgeS003G033082F02AtanH2) = N3.frac (-159325536250086257159344384282918321442723630966837473161481235312804092108346898544917665) (((693 * 2 ^ 296 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((693 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 296 : Nat) : Int) + (-159325536250086257159344384282918321442723630966837473161481235312804092108346898544917665 : Int) * 3) * (((693 * 2 ^ 296 : Nat) : Int) : Int) = (29250381372079056613341340242127478878737851302585117145397796502241075923224826796977881951 : Int) * 3 * ((693 * 2 ^ 296 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS003G033082F02AtanDown ^ 2)) * q11EdgeS003G033082F02AtanH2)) = N3.frac (29250381372079056613341340242127478878737851302585117145397796502241075923224826796977881951) (((693 * 2 ^ 296 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (29250381372079056613341340242127478878737851302585117145397796502241075923224826796977881951 : Int) * ((693 * 2 ^ 296 : Nat) : Int) = (29250381372079056613341340242127478878737851302585117145397796502241075923224826796977881951 : Int) * ((693 * 2 ^ 296 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS003G033082F02AtanDown ^ 2)) * q11EdgeS003G033082F02AtanH2)) = q11EdgeS003G033082F02AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G033082F02AtanDown ^ 2) 1 4 q11EdgeS003G033082F02AtanH2 q11EdgeS003G033082F02AtanH1 q11EdgeS003G033082F02AtanH2_exact hBridge33
private theorem root158SharedFracBridge_68eb6f2d968e744d : q11EdgeS003G033082F02AtanH0 = N3.frac (1661579822110864653010627143025803172431024039980806910247852640930529623287324794615111323698861345019658703252857) (((693 * 2 ^ 370 : Nat) : Int)) := by simp only [q11EdgeS003G033082F02AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G033082F02AtanH0_exact : hsum (-q11EdgeS003G033082F02AtanDown ^ 2) 0 6 = q11EdgeS003G033082F02AtanH0 := by
  have hBridge1 : q11EdgeS003G033082F02AtanDown = N3.frac (13101944165) (137438953472) := rfl
  have hInt2 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (13101944165 : Int) * (13101944165 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (171660940902777547225 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS003G033082F02AtanDown * q11EdgeS003G033082F02AtanDown) = N3.frac (171660940902777547225) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G033082F02AtanDown ^ 2) = (q11EdgeS003G033082F02AtanDown * q11EdgeS003G033082F02AtanDown) := pow_two q11EdgeS003G033082F02AtanDown
  have hBridge8 : (q11EdgeS003G033082F02AtanDown ^ 2) = N3.frac (171660940902777547225) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G033082F02AtanDown ^ 2)) = N3.frac (-171660940902777547225) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (171660940902777547225) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G033082F02AtanH0 = N3.frac (1661579822110864653010627143025803172431024039980806910247852640930529623287324794615111323698861345019658703252857) (((693 * 2 ^ 370 : Nat) : Int)) := root158SharedFracBridge_68eb6f2d968e744d
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G033082F02AtanH1 = N3.frac (29250381372079056613341340242127478878737851302585117145397796502241075923224826796977881951) (((693 * 2 ^ 296 : Nat) : Int)) := root158SharedFracBridge_f2e86f7a5733cef2
  have hInt20 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-171660940902777547225 : Int) * (29250381372079056613341340242127478878737851302585117145397796502241075923224826796977881951 : Int) * (((693 * 2 ^ 370 : Nat) : Int) : Int) = (-5021147988096168163040751835007640979636318566101936241903665779814931622805024336920323922918839250299377635975 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * ((693 * 2 ^ 296 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G033082F02AtanDown ^ 2)) * q11EdgeS003G033082F02AtanH1) = N3.frac (-5021147988096168163040751835007640979636318566101936241903665779814931622805024336920323922918839250299377635975) (((693 * 2 ^ 370 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((693 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 370 : Nat) : Int) + (-5021147988096168163040751835007640979636318566101936241903665779814931622805024336920323922918839250299377635975 : Int) * 1) * (((693 * 2 ^ 370 : Nat) : Int) : Int) = (1661579822110864653010627143025803172431024039980806910247852640930529623287324794615111323698861345019658703252857 : Int) * 1 * ((693 * 2 ^ 370 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS003G033082F02AtanDown ^ 2)) * q11EdgeS003G033082F02AtanH1)) = N3.frac (1661579822110864653010627143025803172431024039980806910247852640930529623287324794615111323698861345019658703252857) (((693 * 2 ^ 370 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (1661579822110864653010627143025803172431024039980806910247852640930529623287324794615111323698861345019658703252857 : Int) * ((693 * 2 ^ 370 : Nat) : Int) = (1661579822110864653010627143025803172431024039980806910247852640930529623287324794615111323698861345019658703252857 : Int) * ((693 * 2 ^ 370 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS003G033082F02AtanDown ^ 2)) * q11EdgeS003G033082F02AtanH1)) = q11EdgeS003G033082F02AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G033082F02AtanDown ^ 2) 0 5 q11EdgeS003G033082F02AtanH1 q11EdgeS003G033082F02AtanH0 q11EdgeS003G033082F02AtanH1_exact hBridge33
theorem q11EdgeS003G033082F02AtanP0_exact : (q11EdgeS003G033082F02AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS003G033082F02AtanP0 := by
  have hBridge1 : q11EdgeS003G033082F02AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS003G033082F02AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_be792e19f7f9e013 : q11EdgeS003G033082F02AtanP1 = N3.frac (171660940902777547225) (((1 * 2 ^ 74 : Nat) : Int)) := by simp only [q11EdgeS003G033082F02AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G033082F02AtanP1_exact : (q11EdgeS003G033082F02AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS003G033082F02AtanP1 := by
  have hBridge1 : q11EdgeS003G033082F02AtanP1 = N3.frac (171660940902777547225) (((1 * 2 ^ 74 : Nat) : Int)) := root158SharedFracBridge_be792e19f7f9e013
  have hBridge2 : q11EdgeS003G033082F02AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS003G033082F02AtanDown = N3.frac (13101944165) (137438953472) := rfl
  have hInt4 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (13101944165 : Int) * (13101944165 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (171660940902777547225 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge8 : (q11EdgeS003G033082F02AtanDown * q11EdgeS003G033082F02AtanDown) = N3.frac (171660940902777547225) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G033082F02AtanDown ^ 2) = (q11EdgeS003G033082F02AtanDown * q11EdgeS003G033082F02AtanDown) := pow_two q11EdgeS003G033082F02AtanDown
  have hBridge10 : (q11EdgeS003G033082F02AtanDown ^ 2) = N3.frac (171660940902777547225) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (171660940902777547225 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (171660940902777547225 : Int) * 1 * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G033082F02AtanP0 * (q11EdgeS003G033082F02AtanDown ^ 2)) = N3.frac (171660940902777547225) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (171660940902777547225 : Int) * ((1 * 2 ^ 74 : Nat) : Int) = (171660940902777547225 : Int) * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G033082F02AtanP0 * (q11EdgeS003G033082F02AtanDown ^ 2)) = q11EdgeS003G033082F02AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G033082F02AtanDown ^ 2) 0 q11EdgeS003G033082F02AtanP0 q11EdgeS003G033082F02AtanP1 q11EdgeS003G033082F02AtanP0_exact hBridge19
private theorem root158SharedFracBridge_5c226452a98b3930 : q11EdgeS003G033082F02AtanP2 = N3.frac (29467478631626885550083082773587105200625) (((1 * 2 ^ 148 : Nat) : Int)) := by simp only [q11EdgeS003G033082F02AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G033082F02AtanP2_exact : (q11EdgeS003G033082F02AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS003G033082F02AtanP2 := by
  have hBridge1 : q11EdgeS003G033082F02AtanP2 = N3.frac (29467478631626885550083082773587105200625) (((1 * 2 ^ 148 : Nat) : Int)) := root158SharedFracBridge_5c226452a98b3930
  have hBridge2 : q11EdgeS003G033082F02AtanP1 = N3.frac (171660940902777547225) (((1 * 2 ^ 74 : Nat) : Int)) := root158SharedFracBridge_be792e19f7f9e013
  have hBridge3 : q11EdgeS003G033082F02AtanDown = N3.frac (13101944165) (137438953472) := rfl
  have hInt4 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (13101944165 : Int) * (13101944165 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (171660940902777547225 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge8 : (q11EdgeS003G033082F02AtanDown * q11EdgeS003G033082F02AtanDown) = N3.frac (171660940902777547225) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G033082F02AtanDown ^ 2) = (q11EdgeS003G033082F02AtanDown * q11EdgeS003G033082F02AtanDown) := pow_two q11EdgeS003G033082F02AtanDown
  have hBridge10 : (q11EdgeS003G033082F02AtanDown ^ 2) = N3.frac (171660940902777547225) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (171660940902777547225 : Int) * (171660940902777547225 : Int) * (((1 * 2 ^ 148 : Nat) : Int) : Int) = (29467478631626885550083082773587105200625 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G033082F02AtanP1 * (q11EdgeS003G033082F02AtanDown ^ 2)) = N3.frac (29467478631626885550083082773587105200625) (((1 * 2 ^ 148 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (29467478631626885550083082773587105200625 : Int) * ((1 * 2 ^ 148 : Nat) : Int) = (29467478631626885550083082773587105200625 : Int) * ((1 * 2 ^ 148 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G033082F02AtanP1 * (q11EdgeS003G033082F02AtanDown ^ 2)) = q11EdgeS003G033082F02AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G033082F02AtanDown ^ 2) 1 q11EdgeS003G033082F02AtanP1 q11EdgeS003G033082F02AtanP2 q11EdgeS003G033082F02AtanP1_exact hBridge19
private theorem root158SharedFracBridge_50eaf4d8bb66763b : q11EdgeS003G033082F02AtanP3 = N3.frac (5058415107937562984764898115281570011923792935408279037015625) (((1 * 2 ^ 222 : Nat) : Int)) := by simp only [q11EdgeS003G033082F02AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G033082F02AtanP3_exact : (q11EdgeS003G033082F02AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS003G033082F02AtanP3 := by
  have hBridge1 : q11EdgeS003G033082F02AtanP3 = N3.frac (5058415107937562984764898115281570011923792935408279037015625) (((1 * 2 ^ 222 : Nat) : Int)) := root158SharedFracBridge_50eaf4d8bb66763b
  have hBridge2 : q11EdgeS003G033082F02AtanP2 = N3.frac (29467478631626885550083082773587105200625) (((1 * 2 ^ 148 : Nat) : Int)) := root158SharedFracBridge_5c226452a98b3930
  have hBridge3 : q11EdgeS003G033082F02AtanDown = N3.frac (13101944165) (137438953472) := rfl
  have hInt4 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (13101944165 : Int) * (13101944165 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (171660940902777547225 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge8 : (q11EdgeS003G033082F02AtanDown * q11EdgeS003G033082F02AtanDown) = N3.frac (171660940902777547225) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G033082F02AtanDown ^ 2) = (q11EdgeS003G033082F02AtanDown * q11EdgeS003G033082F02AtanDown) := pow_two q11EdgeS003G033082F02AtanDown
  have hBridge10 : (q11EdgeS003G033082F02AtanDown ^ 2) = N3.frac (171660940902777547225) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (29467478631626885550083082773587105200625 : Int) * (171660940902777547225 : Int) * (((1 * 2 ^ 222 : Nat) : Int) : Int) = (5058415107937562984764898115281570011923792935408279037015625 : Int) * ((1 * 2 ^ 148 : Nat) : Int) * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G033082F02AtanP2 * (q11EdgeS003G033082F02AtanDown ^ 2)) = N3.frac (5058415107937562984764898115281570011923792935408279037015625) (((1 * 2 ^ 222 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (5058415107937562984764898115281570011923792935408279037015625 : Int) * ((1 * 2 ^ 222 : Nat) : Int) = (5058415107937562984764898115281570011923792935408279037015625 : Int) * ((1 * 2 ^ 222 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G033082F02AtanP2 * (q11EdgeS003G033082F02AtanDown ^ 2)) = q11EdgeS003G033082F02AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G033082F02AtanDown ^ 2) 2 q11EdgeS003G033082F02AtanP2 q11EdgeS003G033082F02AtanP3 q11EdgeS003G033082F02AtanP2_exact hBridge19
private theorem root158SharedFracBridge_9efc204bd5f66977 : q11EdgeS003G033082F02AtanP4 = N3.frac (868332296905387107263704829303467436713570569269220253123065985182850921500390625) (((1 * 2 ^ 296 : Nat) : Int)) := by simp only [q11EdgeS003G033082F02AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G033082F02AtanP4_exact : (q11EdgeS003G033082F02AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS003G033082F02AtanP4 := by
  have hBridge1 : q11EdgeS003G033082F02AtanP4 = N3.frac (868332296905387107263704829303467436713570569269220253123065985182850921500390625) (((1 * 2 ^ 296 : Nat) : Int)) := root158SharedFracBridge_9efc204bd5f66977
  have hBridge2 : q11EdgeS003G033082F02AtanP3 = N3.frac (5058415107937562984764898115281570011923792935408279037015625) (((1 * 2 ^ 222 : Nat) : Int)) := root158SharedFracBridge_50eaf4d8bb66763b
  have hBridge3 : q11EdgeS003G033082F02AtanDown = N3.frac (13101944165) (137438953472) := rfl
  have hInt4 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (13101944165 : Int) * (13101944165 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (171660940902777547225 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge8 : (q11EdgeS003G033082F02AtanDown * q11EdgeS003G033082F02AtanDown) = N3.frac (171660940902777547225) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G033082F02AtanDown ^ 2) = (q11EdgeS003G033082F02AtanDown * q11EdgeS003G033082F02AtanDown) := pow_two q11EdgeS003G033082F02AtanDown
  have hBridge10 : (q11EdgeS003G033082F02AtanDown ^ 2) = N3.frac (171660940902777547225) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (5058415107937562984764898115281570011923792935408279037015625 : Int) * (171660940902777547225 : Int) * (((1 * 2 ^ 296 : Nat) : Int) : Int) = (868332296905387107263704829303467436713570569269220253123065985182850921500390625 : Int) * ((1 * 2 ^ 222 : Nat) : Int) * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G033082F02AtanP3 * (q11EdgeS003G033082F02AtanDown ^ 2)) = N3.frac (868332296905387107263704829303467436713570569269220253123065985182850921500390625) (((1 * 2 ^ 296 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (868332296905387107263704829303467436713570569269220253123065985182850921500390625 : Int) * ((1 * 2 ^ 296 : Nat) : Int) = (868332296905387107263704829303467436713570569269220253123065985182850921500390625 : Int) * ((1 * 2 ^ 296 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G033082F02AtanP3 * (q11EdgeS003G033082F02AtanDown ^ 2)) = q11EdgeS003G033082F02AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G033082F02AtanDown ^ 2) 3 q11EdgeS003G033082F02AtanP3 q11EdgeS003G033082F02AtanP4 q11EdgeS003G033082F02AtanP3_exact hBridge19
private theorem root158SharedFracBridge_5e0ca151e9f02066 : q11EdgeS003G033082F02AtanP5 = N3.frac (149058739103048743073264229465438192510613672381024615114957063501249417239825613099641165316884765625) (((1 * 2 ^ 370 : Nat) : Int)) := by simp only [q11EdgeS003G033082F02AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G033082F02AtanP5_exact : (q11EdgeS003G033082F02AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS003G033082F02AtanP5 := by
  have hBridge1 : q11EdgeS003G033082F02AtanP5 = N3.frac (149058739103048743073264229465438192510613672381024615114957063501249417239825613099641165316884765625) (((1 * 2 ^ 370 : Nat) : Int)) := root158SharedFracBridge_5e0ca151e9f02066
  have hBridge2 : q11EdgeS003G033082F02AtanP4 = N3.frac (868332296905387107263704829303467436713570569269220253123065985182850921500390625) (((1 * 2 ^ 296 : Nat) : Int)) := root158SharedFracBridge_9efc204bd5f66977
  have hBridge3 : q11EdgeS003G033082F02AtanDown = N3.frac (13101944165) (137438953472) := rfl
  have hInt4 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (13101944165 : Int) * (13101944165 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (171660940902777547225 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge8 : (q11EdgeS003G033082F02AtanDown * q11EdgeS003G033082F02AtanDown) = N3.frac (171660940902777547225) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G033082F02AtanDown ^ 2) = (q11EdgeS003G033082F02AtanDown * q11EdgeS003G033082F02AtanDown) := pow_two q11EdgeS003G033082F02AtanDown
  have hBridge10 : (q11EdgeS003G033082F02AtanDown ^ 2) = N3.frac (171660940902777547225) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (868332296905387107263704829303467436713570569269220253123065985182850921500390625 : Int) * (171660940902777547225 : Int) * (((1 * 2 ^ 370 : Nat) : Int) : Int) = (149058739103048743073264229465438192510613672381024615114957063501249417239825613099641165316884765625 : Int) * ((1 * 2 ^ 296 : Nat) : Int) * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G033082F02AtanP4 * (q11EdgeS003G033082F02AtanDown ^ 2)) = N3.frac (149058739103048743073264229465438192510613672381024615114957063501249417239825613099641165316884765625) (((1 * 2 ^ 370 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (149058739103048743073264229465438192510613672381024615114957063501249417239825613099641165316884765625 : Int) * ((1 * 2 ^ 370 : Nat) : Int) = (149058739103048743073264229465438192510613672381024615114957063501249417239825613099641165316884765625 : Int) * ((1 * 2 ^ 370 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G033082F02AtanP4 * (q11EdgeS003G033082F02AtanDown ^ 2)) = q11EdgeS003G033082F02AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G033082F02AtanDown ^ 2) 4 q11EdgeS003G033082F02AtanP4 q11EdgeS003G033082F02AtanP5 q11EdgeS003G033082F02AtanP4_exact hBridge19
private theorem root158SharedFracBridge_8309be6e20dfc6ea : q11EdgeS003G033082F02AtanP6 = N3.frac (25587563404210986981676567289713507189410767322347899525462865246094765336687189799491112681817717491285156088906494140625) (((1 * 2 ^ 444 : Nat) : Int)) := by simp only [q11EdgeS003G033082F02AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G033082F02AtanP6_exact : (q11EdgeS003G033082F02AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS003G033082F02AtanP6 := by
  have hBridge1 : q11EdgeS003G033082F02AtanP6 = N3.frac (25587563404210986981676567289713507189410767322347899525462865246094765336687189799491112681817717491285156088906494140625) (((1 * 2 ^ 444 : Nat) : Int)) := root158SharedFracBridge_8309be6e20dfc6ea
  have hBridge2 : q11EdgeS003G033082F02AtanP5 = N3.frac (149058739103048743073264229465438192510613672381024615114957063501249417239825613099641165316884765625) (((1 * 2 ^ 370 : Nat) : Int)) := root158SharedFracBridge_5e0ca151e9f02066
  have hBridge3 : q11EdgeS003G033082F02AtanDown = N3.frac (13101944165) (137438953472) := rfl
  have hInt4 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (13101944165 : Int) * (13101944165 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (171660940902777547225 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge8 : (q11EdgeS003G033082F02AtanDown * q11EdgeS003G033082F02AtanDown) = N3.frac (171660940902777547225) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G033082F02AtanDown ^ 2) = (q11EdgeS003G033082F02AtanDown * q11EdgeS003G033082F02AtanDown) := pow_two q11EdgeS003G033082F02AtanDown
  have hBridge10 : (q11EdgeS003G033082F02AtanDown ^ 2) = N3.frac (171660940902777547225) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 444 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 444 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (149058739103048743073264229465438192510613672381024615114957063501249417239825613099641165316884765625 : Int) * (171660940902777547225 : Int) * (((1 * 2 ^ 444 : Nat) : Int) : Int) = (25587563404210986981676567289713507189410767322347899525462865246094765336687189799491112681817717491285156088906494140625 : Int) * ((1 * 2 ^ 370 : Nat) : Int) * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G033082F02AtanP5 * (q11EdgeS003G033082F02AtanDown ^ 2)) = N3.frac (25587563404210986981676567289713507189410767322347899525462865246094765336687189799491112681817717491285156088906494140625) (((1 * 2 ^ 444 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 444 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 444 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 444 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 444 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (25587563404210986981676567289713507189410767322347899525462865246094765336687189799491112681817717491285156088906494140625 : Int) * ((1 * 2 ^ 444 : Nat) : Int) = (25587563404210986981676567289713507189410767322347899525462865246094765336687189799491112681817717491285156088906494140625 : Int) * ((1 * 2 ^ 444 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G033082F02AtanP5 * (q11EdgeS003G033082F02AtanDown ^ 2)) = q11EdgeS003G033082F02AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G033082F02AtanDown ^ 2) 5 q11EdgeS003G033082F02AtanP5 q11EdgeS003G033082F02AtanP6 q11EdgeS003G033082F02AtanP5_exact hBridge19
def q11EdgeS003G033082F02AtanSeries : QI := ⟨((5345889595104115057800451696550391356666395984776843012183530205067812969632639041733565401738115791771200920954827288648546950035419542029783640135 : Rat) / (9009 * 2 ^ 481)), ((5345889595155736663552566543274388903250891535682963353295482774540963466758499690482223879953210107316592199374377981480777826711728151972242151353 : Rat) / (9009 * 2 ^ 481))⟩
def q11EdgeS003G033082F02AtanShifted : QI := ⟨((5345889595104115057800451696550391356666395984776843012183530205067812969632639041733565401738115791771200920954827288648546950035419542029783640135 : Rat) / (9009 * 2 ^ 481)), ((5345889595155736663552566543274388903250891535682963353295482774540963466758499690482223879953210107316592199374377981480777826711728151972242151353 : Rat) / (9009 * 2 ^ 481))⟩
def q11EdgeS003G033082F02AtanPositive : QI := ⟨((7916234643354252147416498564396634556860819831200152043530212282429911584460482666962646854122224991848006932008522618282925465920639119117001364594883529987231639 : Rat) / (859165191650390625 * 2 ^ 481)), ((7916234643359175167401063648245775228277070407728528307491703273654757255933676989476351937794306653097361261617872888031042882769874284960880055252208042623725673 : Rat) / (859165191650390625 * 2 ^ 481))⟩
def q11EdgeS003G033082F02AtanValue : QI := ⟨((405652265487 : Rat) / 274877906944), ((811304530975 : Rat) / 549755813888)⟩
private theorem root158SharedFracBridge_55a3c6fe08736fc9 : q11EdgeS003G033082F02AtanSeries.lo = N3.frac (5345889595104115057800451696550391356666395984776843012183530205067812969632639041733565401738115791771200920954827288648546950035419542029783640135) (((9009 * 2 ^ 481 : Nat) : Int)) := by simp only [q11EdgeS003G033082F02AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_611121ad771eb8c6 : q11EdgeS003G033082F02AtanSeries.hi = N3.frac (5345889595155736663552566543274388903250891535682963353295482774540963466758499690482223879953210107316592199374377981480777826711728151972242151353) (((9009 * 2 ^ 481 : Nat) : Int)) := by simp only [q11EdgeS003G033082F02AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G033082F02AtanSeries_exact : atser q11EdgeS003G033082F02AtanRatio = q11EdgeS003G033082F02AtanSeries := by
  refine q11Atser082_exact q11EdgeS003G033082F02AtanRatio q11EdgeS003G033082F02AtanDown q11EdgeS003G033082F02AtanUp q11EdgeS003G033082F02AtanH0 q11EdgeS003G033082F02AtanP6 q11EdgeS003G033082F02AtanSeries
    q11EdgeS003G033082F02AtanDown_exact q11EdgeS003G033082F02AtanUp_exact q11EdgeS003G033082F02AtanH0_exact q11EdgeS003G033082F02AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G033082F02AtanDown = N3.frac (13101944165) (137438953472) := rfl
  have hBridge5 : q11EdgeS003G033082F02AtanUp = N3.frac (104815553321) (1099511627776) := rfl
  have hBridge6 : q11EdgeS003G033082F02AtanH0 = N3.frac (1661579822110864653010627143025803172431024039980806910247852640930529623287324794615111323698861345019658703252857) (((693 * 2 ^ 370 : Nat) : Int)) := root158SharedFracBridge_68eb6f2d968e744d
  have hBridge7 : q11EdgeS003G033082F02AtanP6 = N3.frac (25587563404210986981676567289713507189410767322347899525462865246094765336687189799491112681817717491285156088906494140625) (((1 * 2 ^ 444 : Nat) : Int)) := root158SharedFracBridge_8309be6e20dfc6ea
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (137438953472 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 137438953471 rfl
  have hInt10 : (0 : Int) * 137438953472 ≤ (13101944165 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 13101944165 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS003G033082F02AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((693 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt14 : (((693 * 2 ^ 407 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 407 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt15 : (13101944165 : Int) * (1661579822110864653010627143025803172431024039980806910247852640930529623287324794615111323698861345019658703252857 : Int) * (((693 * 2 ^ 407 : Nat) : Int) : Int) = (21769926054987181123617335979557542319471144285601259809713531612619592768189013211267281228361722616524369157375236290729405 : Int) * 137438953472 * ((693 * 2 ^ 370 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS003G033082F02AtanDown * q11EdgeS003G033082F02AtanH0) = N3.frac (21769926054987181123617335979557542319471144285601259809713531612619592768189013211267281228361722616524369157375236290729405) (((693 * 2 ^ 407 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 444 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 444 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (13101944165 : Int) * (25587563404210986981676567289713507189410767322347899525462865246094765336687189799491112681817717491285156088906494140625 : Int) * (((1 * 2 ^ 481 : Nat) : Int) : Int) = (335246827040369677313468262718691750041985952707208736287644456235252599740052986823690103770899145278561989170162662136368408203125 : Int) * 137438953472 * ((1 * 2 ^ 444 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS003G033082F02AtanDown * q11EdgeS003G033082F02AtanP6) = N3.frac (335246827040369677313468262718691750041985952707208736287644456235252599740052986823690103770899145278561989170162662136368408203125) (((1 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (335246827040369677313468262718691750041985952707208736287644456235252599740052986823690103770899145278561989170162662136368408203125 : Int) * 1 * (((13 * 2 ^ 481 : Nat) : Int) : Int) = (335246827040369677313468262718691750041985952707208736287644456235252599740052986823690103770899145278561989170162662136368408203125 : Int) * ((1 * 2 ^ 481 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS003G033082F02AtanDown * q11EdgeS003G033082F02AtanP6) / (13 : Rat)) = N3.frac (335246827040369677313468262718691750041985952707208736287644456235252599740052986823690103770899145278561989170162662136368408203125) (((13 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((693 * 2 ^ 407 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 407 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt30 : (((13 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((9009 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt32 : ((21769926054987181123617335979557542319471144285601259809713531612619592768189013211267281228361722616524369157375236290729405 : Int) * ((13 * 2 ^ 481 : Nat) : Int) - (335246827040369677313468262718691750041985952707208736287644456235252599740052986823690103770899145278561989170162662136368408203125 : Int) * ((693 * 2 ^ 407 : Nat) : Int)) * (((9009 * 2 ^ 481 : Nat) : Int) : Int) = (5345889595104115057800451696550391356666395984776843012183530205067812969632639041733565401738115791771200920954827288648546950035419542029783640135 : Int) * ((693 * 2 ^ 407 : Nat) : Int) * ((13 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS003G033082F02AtanDown * q11EdgeS003G033082F02AtanH0) - ((q11EdgeS003G033082F02AtanDown * q11EdgeS003G033082F02AtanP6) / (13 : Rat))) = N3.frac (5345889595104115057800451696550391356666395984776843012183530205067812969632639041733565401738115791771200920954827288648546950035419542029783640135) (((9009 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((693 * 2 ^ 407 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 407 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt35 : (((13 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((9009 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt37 : ((21769926054987181123617335979557542319471144285601259809713531612619592768189013211267281228361722616524369157375236290729405 : Int) * ((13 * 2 ^ 481 : Nat) : Int) + (335246827040369677313468262718691750041985952707208736287644456235252599740052986823690103770899145278561989170162662136368408203125 : Int) * ((693 * 2 ^ 407 : Nat) : Int)) * (((9009 * 2 ^ 481 : Nat) : Int) : Int) = (5345889595104579709902729648923147823678524091542401204713982396376307644848981101836805115177853426255027387170183375565536795485140548643553171385 : Int) * ((693 * 2 ^ 407 : Nat) : Int) * ((13 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS003G033082F02AtanDown * q11EdgeS003G033082F02AtanH0) + ((q11EdgeS003G033082F02AtanDown * q11EdgeS003G033082F02AtanP6) / (13 : Rat))) = N3.frac (5345889595104579709902729648923147823678524091542401204713982396376307644848981101836805115177853426255027387170183375565536795485140548643553171385) (((9009 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((104815553321 : Int) * 137438953472 - (13101944165 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 137438953472 := rfl
  have hBridge43 : (q11EdgeS003G033082F02AtanUp - q11EdgeS003G033082F02AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((9009 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((9009 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt47 : ((5345889595104579709902729648923147823678524091542401204713982396376307644848981101836805115177853426255027387170183375565536795485140548643553171385 : Int) * 1099511627776 + (1 : Int) * ((9009 * 2 ^ 481 : Nat) : Int)) * (((9009 * 2 ^ 481 : Nat) : Int) : Int) = (5345889595155736663552566543274388903250891535682963353295482774540963466758499690482223879953210107316592199374377981480777826711728151972242151353 : Int) * ((9009 * 2 ^ 481 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS003G033082F02AtanDown * q11EdgeS003G033082F02AtanH0) + ((q11EdgeS003G033082F02AtanDown * q11EdgeS003G033082F02AtanP6) / (13 : Rat))) + (q11EdgeS003G033082F02AtanUp - q11EdgeS003G033082F02AtanDown)) = N3.frac (5345889595155736663552566543274388903250891535682963353295482774540963466758499690482223879953210107316592199374377981480777826711728151972242151353) (((9009 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS003G033082F02AtanSeries.lo = N3.frac (5345889595104115057800451696550391356666395984776843012183530205067812969632639041733565401738115791771200920954827288648546950035419542029783640135) (((9009 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_55a3c6fe08736fc9
  have hBridge52 : q11EdgeS003G033082F02AtanSeries.hi = N3.frac (5345889595155736663552566543274388903250891535682963353295482774540963466758499690482223879953210107316592199374377981480777826711728151972242151353) (((9009 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_611121ad771eb8c6
  have hInt53 : (((9009 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt54 : (((9009 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt55 : (5345889595104115057800451696550391356666395984776843012183530205067812969632639041733565401738115791771200920954827288648546950035419542029783640135 : Int) * ((9009 * 2 ^ 481 : Nat) : Int) = (5345889595104115057800451696550391356666395984776843012183530205067812969632639041733565401738115791771200920954827288648546950035419542029783640135 : Int) * ((9009 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS003G033082F02AtanDown * q11EdgeS003G033082F02AtanH0) - ((q11EdgeS003G033082F02AtanDown * q11EdgeS003G033082F02AtanP6) / (13 : Rat))) = q11EdgeS003G033082F02AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((9009 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt58 : (((9009 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt59 : (5345889595155736663552566543274388903250891535682963353295482774540963466758499690482223879953210107316592199374377981480777826711728151972242151353 : Int) * ((9009 * 2 ^ 481 : Nat) : Int) = (5345889595155736663552566543274388903250891535682963353295482774540963466758499690482223879953210107316592199374377981480777826711728151972242151353 : Int) * ((9009 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS003G033082F02AtanDown * q11EdgeS003G033082F02AtanH0) + ((q11EdgeS003G033082F02AtanDown * q11EdgeS003G033082F02AtanP6) / (13 : Rat))) + (q11EdgeS003G033082F02AtanUp - q11EdgeS003G033082F02AtanDown)) = q11EdgeS003G033082F02AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_77d05209d20d8458 : q11EdgeS003G033082F02AtanShifted.lo = N3.frac (5345889595104115057800451696550391356666395984776843012183530205067812969632639041733565401738115791771200920954827288648546950035419542029783640135) (((9009 * 2 ^ 481 : Nat) : Int)) := by simp only [q11EdgeS003G033082F02AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_a698d7ffaf9a33b0 : q11EdgeS003G033082F02AtanShifted.hi = N3.frac (5345889595155736663552566543274388903250891535682963353295482774540963466758499690482223879953210107316592199374377981480777826711728151972242151353) (((9009 * 2 ^ 481 : Nat) : Int)) := by simp only [q11EdgeS003G033082F02AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G033082F02AtanShifted_exact : atanS q11EdgeS003G033082F02AtanReduced = q11EdgeS003G033082F02AtanShifted := by
  refine q11AtanS082_exact q11EdgeS003G033082F02AtanReduced q11EdgeS003G033082F02AtanRatio q11EdgeS003G033082F02AtanIndex q11EdgeS003G033082F02AtanSeries q11EdgeS003G033082F02AtanShifted
    q11EdgeS003G033082F02AtanIndex_exact q11EdgeS003G033082F02AtanRatio_exact q11EdgeS003G033082F02AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G033082F02AtanSeries.lo = N3.frac (5345889595104115057800451696550391356666395984776843012183530205067812969632639041733565401738115791771200920954827288648546950035419542029783640135) (((9009 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_55a3c6fe08736fc9
  have hBridge5 : q11EdgeS003G033082F02AtanSeries.hi = N3.frac (5345889595155736663552566543274388903250891535682963353295482774540963466758499690482223879953210107316592199374377981480777826711728151972242151353) (((9009 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_611121ad771eb8c6
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((9009 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt8 : (((9009 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt9 : ((0 : Int) * ((9009 * 2 ^ 481 : Nat) : Int) + (5345889595104115057800451696550391356666395984776843012183530205067812969632639041733565401738115791771200920954827288648546950035419542029783640135 : Int) * 1) * (((9009 * 2 ^ 481 : Nat) : Int) : Int) = (5345889595104115057800451696550391356666395984776843012183530205067812969632639041733565401738115791771200920954827288648546950035419542029783640135 : Int) * 1 * ((9009 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS003G033082F02AtanSeries.lo) = N3.frac (5345889595104115057800451696550391356666395984776843012183530205067812969632639041733565401738115791771200920954827288648546950035419542029783640135) (((9009 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((9009 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt13 : (((9009 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt14 : ((0 : Int) * ((9009 * 2 ^ 481 : Nat) : Int) + (5345889595155736663552566543274388903250891535682963353295482774540963466758499690482223879953210107316592199374377981480777826711728151972242151353 : Int) * 1) * (((9009 * 2 ^ 481 : Nat) : Int) : Int) = (5345889595155736663552566543274388903250891535682963353295482774540963466758499690482223879953210107316592199374377981480777826711728151972242151353 : Int) * 1 * ((9009 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS003G033082F02AtanSeries.hi) = N3.frac (5345889595155736663552566543274388903250891535682963353295482774540963466758499690482223879953210107316592199374377981480777826711728151972242151353) (((9009 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS003G033082F02AtanShifted.lo = N3.frac (5345889595104115057800451696550391356666395984776843012183530205067812969632639041733565401738115791771200920954827288648546950035419542029783640135) (((9009 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_77d05209d20d8458
  have hBridge17 : q11EdgeS003G033082F02AtanShifted.hi = N3.frac (5345889595155736663552566543274388903250891535682963353295482774540963466758499690482223879953210107316592199374377981480777826711728151972242151353) (((9009 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_a698d7ffaf9a33b0
  have hInt18 : (((9009 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt19 : (((9009 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt20 : (5345889595104115057800451696550391356666395984776843012183530205067812969632639041733565401738115791771200920954827288648546950035419542029783640135 : Int) * ((9009 * 2 ^ 481 : Nat) : Int) = (5345889595104115057800451696550391356666395984776843012183530205067812969632639041733565401738115791771200920954827288648546950035419542029783640135 : Int) * ((9009 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS003G033082F02AtanSeries.lo) = q11EdgeS003G033082F02AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((9009 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt23 : (((9009 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt24 : (5345889595155736663552566543274388903250891535682963353295482774540963466758499690482223879953210107316592199374377981480777826711728151972242151353 : Int) * ((9009 * 2 ^ 481 : Nat) : Int) = (5345889595155736663552566543274388903250891535682963353295482774540963466758499690482223879953210107316592199374377981480777826711728151972242151353 : Int) * ((9009 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS003G033082F02AtanSeries.hi) = q11EdgeS003G033082F02AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS003G033082F02AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_b7d7f6368db31cc0 : q11EdgeS003G033082F02AtanPositive.lo = N3.frac (7916234643354252147416498564396634556860819831200152043530212282429911584460482666962646854122224991848006932008522618282925465920639119117001364594883529987231639) (((859165191650390625 * 2 ^ 481 : Nat) : Int)) := by simp only [q11EdgeS003G033082F02AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_9682a9ca416d2508 : q11EdgeS003G033082F02AtanPositive.hi = N3.frac (7916234643359175167401063648245775228277070407728528307491703273654757255933676989476351937794306653097361261617872888031042882769874284960880055252208042623725673) (((859165191650390625 * 2 ^ 481 : Nat) : Int)) := by simp only [q11EdgeS003G033082F02AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G033082F02AtanPositive_exact : atanP q11EdgeS003G033082F02AtanMagnitude = q11EdgeS003G033082F02AtanPositive := by
  refine q11AtanP082_exact q11EdgeS003G033082F02AtanMagnitude q11EdgeS003G033082F02AtanReduced q11EdgeS003G033082F02AtanShifted q11EdgeS003G033082F02AtanPositive
    q11EdgeS003G033082F02AtanReduced_exact q11EdgeS003G033082F02AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G033082F02AtanMagnitude = N3.frac (6260686703266141066061) (596826194825000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (596826194825000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 596826194824999999999 rfl
  have hInt7 : (1 : Int) * 596826194825000000000 < (6260686703266141066061 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5663860508441141066060 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS003G033082F02AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS003G033082F02AtanShifted.lo = N3.frac (5345889595104115057800451696550391356666395984776843012183530205067812969632639041733565401738115791771200920954827288648546950035419542029783640135) (((9009 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_77d05209d20d8458
  have hBridge24 : q11EdgeS003G033082F02AtanShifted.hi = N3.frac (5345889595155736663552566543274388903250891535682963353295482774540963466758499690482223879953210107316592199374377981480777826711728151972242151353) (((9009 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_a698d7ffaf9a33b0
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((9009 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt32 : (((859165191650390625 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt33 : ((157079632679489661923 : Int) * ((9009 * 2 ^ 481 : Nat) : Int) - (5345889595155736663552566543274388903250891535682963353295482774540963466758499690482223879953210107316592199374377981480777826711728151972242151353 : Int) * 100000000000000000000) * (((859165191650390625 * 2 ^ 481 : Nat) : Int) : Int) = (7916234643354252147416498564396634556860819831200152043530212282429911584460482666962646854122224991848006932008522618282925465920639119117001364594883529987231639 : Int) * 100000000000000000000 * ((9009 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS003G033082F02AtanShifted.hi) = N3.frac (7916234643354252147416498564396634556860819831200152043530212282429911584460482666962646854122224991848006932008522618282925465920639119117001364594883529987231639) (((859165191650390625 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((9009 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt42 : (((859165191650390625 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt43 : ((314159265358979323847 : Int) * ((9009 * 2 ^ 481 : Nat) : Int) - (5345889595104115057800451696550391356666395984776843012183530205067812969632639041733565401738115791771200920954827288648546950035419542029783640135 : Int) * 200000000000000000000) * (((859165191650390625 * 2 ^ 481 : Nat) : Int) : Int) = (7916234643359175167401063648245775228277070407728528307491703273654757255933676989476351937794306653097361261617872888031042882769874284960880055252208042623725673 : Int) * 200000000000000000000 * ((9009 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS003G033082F02AtanShifted.lo) = N3.frac (7916234643359175167401063648245775228277070407728528307491703273654757255933676989476351937794306653097361261617872888031042882769874284960880055252208042623725673) (((859165191650390625 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS003G033082F02AtanPositive.lo = N3.frac (7916234643354252147416498564396634556860819831200152043530212282429911584460482666962646854122224991848006932008522618282925465920639119117001364594883529987231639) (((859165191650390625 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_b7d7f6368db31cc0
  have hBridge46 : q11EdgeS003G033082F02AtanPositive.hi = N3.frac (7916234643359175167401063648245775228277070407728528307491703273654757255933676989476351937794306653097361261617872888031042882769874284960880055252208042623725673) (((859165191650390625 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_9682a9ca416d2508
  have hInt47 : (((859165191650390625 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt48 : (((859165191650390625 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt49 : (7916234643354252147416498564396634556860819831200152043530212282429911584460482666962646854122224991848006932008522618282925465920639119117001364594883529987231639 : Int) * ((859165191650390625 * 2 ^ 481 : Nat) : Int) = (7916234643354252147416498564396634556860819831200152043530212282429911584460482666962646854122224991848006932008522618282925465920639119117001364594883529987231639 : Int) * ((859165191650390625 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS003G033082F02AtanShifted.hi) = q11EdgeS003G033082F02AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((859165191650390625 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt52 : (((859165191650390625 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt53 : (7916234643359175167401063648245775228277070407728528307491703273654757255933676989476351937794306653097361261617872888031042882769874284960880055252208042623725673 : Int) * ((859165191650390625 * 2 ^ 481 : Nat) : Int) = (7916234643359175167401063648245775228277070407728528307491703273654757255933676989476351937794306653097361261617872888031042882769874284960880055252208042623725673 : Int) * ((859165191650390625 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS003G033082F02AtanShifted.lo) = q11EdgeS003G033082F02AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS003G033082F02AtanValue_exact : atanI q11EdgeS003G033082F02AtanArgument = q11EdgeS003G033082F02AtanValue := by
  refine q11AtanI082_exact q11EdgeS003G033082F02AtanArgument q11EdgeS003G033082F02AtanMagnitude q11EdgeS003G033082F02AtanPositive q11EdgeS003G033082F02AtanValue
    q11EdgeS003G033082F02AtanMagnitude_exact q11EdgeS003G033082F02AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G033082F02AtanArgument = N3.frac (6260686703266141066061) (596826194825000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (596826194825000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 596826194824999999999 rfl
  have hInt7 : (0 : Int) * 596826194825000000000 ≤ (6260686703266141066061 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6260686703266141066061 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS003G033082F02AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS003G033082F02AtanPositive.lo = N3.frac (7916234643354252147416498564396634556860819831200152043530212282429911584460482666962646854122224991848006932008522618282925465920639119117001364594883529987231639) (((859165191650390625 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_b7d7f6368db31cc0
  have hBridge10 : q11EdgeS003G033082F02AtanPositive.hi = N3.frac (7916234643359175167401063648245775228277070407728528307491703273654757255933676989476351937794306653097361261617872888031042882769874284960880055252208042623725673) (((859165191650390625 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_9682a9ca416d2508
  have hInt11 : 0 < ((859165191650390625 * 2 ^ 481) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt12 : (1622609061948 : Int) * ((859165191650390625 * 2 ^ 481 : Nat) : Int) ≤ (7916234643354252147416498564396634556860819831200152043530212282429911584460482666962646854122224991848006932008522618282925465920639119117001364594883529987231639 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 2005400637947860178508579073642797306382002611333487995793329793062648430133213675951506101860086045150224579861587880570021179644462618424998457393967892858404864 rfl
  have hInt13 : (7916234643354252147416498564396634556860819831200152043530212282429911584460482666962646854122224991848006932008522618282925465920639119117001364594883529987231639 : Int) * 1099511627776 < ((1622609061948 : Int)+1) * ((859165191650390625 * 2 ^ 481 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 3358794745085276954616117551724679204331406939766046057644884518396887930612648993356934618221052407032331729356390075375011095153874967467558342606032107141595135 rfl
  have hBridge14 : (rdn q11EdgeS003G033082F02AtanPositive.lo) = N3.frac (1622609061948) 1099511627776 := root129_rdn_cert (1622609061948 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((859165191650390625 * 2 ^ 481) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt16 : ((1622609061950 : Int)-1) * ((859165191650390625 * 2 ^ 481 : Nat) : Int) < (7916234643359175167401063648245775228277070407728528307491703273654757255933676989476351937794306653097361261617872888031042882769874284960880055252208042623725673 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 2054122971717656783766469695962547453082038102734359883944911737482729566792751623739852148454748370737617551140880436103875282470500882646879963411404597911093247 rfl
  have hInt17 : (7916234643359175167401063648245775228277070407728528307491703273654757255933676989476351937794306653097361261617872888031042882769874284960880055252208042623725673 : Int) * 1099511627776 ≤ (1622609061950 : Int) * ((859165191650390625 * 2 ^ 481 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 3310072411315480349358226929404929057631371448365174169493302573976806793953111045568588571626390081444938758077097519841156992327836703245676836588595402088906752 rfl
  have hBridge18 : (rup q11EdgeS003G033082F02AtanPositive.hi) = N3.frac (1622609061950) 1099511627776 := root129_rup_cert (1622609061950 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS003G033082F02AtanValue.lo = N3.frac (405652265487) (274877906944) := rfl
  have hBridge20 : q11EdgeS003G033082F02AtanValue.hi = N3.frac (811304530975) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1622609061948 : Int) * 274877906944 = (405652265487 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS003G033082F02AtanPositive.lo) = q11EdgeS003G033082F02AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1622609061950 : Int) * 549755813888 = (811304530975 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS003G033082F02AtanPositive.hi) = q11EdgeS003G033082F02AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS003G033082F02 : EV := ⟨⟨((1883549750291 : Rat) / 549755813888), ((1883549750509 : Rat) / 549755813888)⟩, ⟨((3459319726837 : Rat) / 2199023255552), ((1729659863509 : Rat) / 1099511627776)⟩, ⟨((405652265487 : Rat) / 274877906944), ((811304530975 : Rat) / 549755813888)⟩⟩
theorem q11EdgeS003G033082F02AtU_exact : edge q11EdgeS003G033082F02U q11EdgeS003G033082Y = q11EdgeS003G033082F02 := by
  refine q11Edge082_exact q11EdgeS003G033082F02U q11EdgeS003G033082Y q11EdgeS003G033082F02LogArgument q11EdgeS003G033082F02AtanArgument q11EdgeS003G033082F02LogValue q11EdgeS003G033082F02AtanValue q11EdgeS003G033082F02
    q11EdgeS003G033082F02LogArgument_exact q11EdgeS003G033082F02AtanArgument_exact q11EdgeS003G033082F02LogValue_exact q11EdgeS003G033082F02AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G033082F02U = N3.frac (6260686703266141066061) (1304339391976398445000) := rfl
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
  have hInt18 : (0 : Int) * 1304339391976398445000 ≤ (6260686703266141066061 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6260686703266141066061 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS003G033082F02U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (260867878395279689 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 260867878395279688 rfl
  have hInt22 : (0 : Int) * 260867878395279689 ≤ (119365238965000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 119365238965000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS003G033082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS003G033082F02LogValue.lo = N3.frac (3459319726837) (1099511627776) := rfl
  have hBridge25 : q11EdgeS003G033082F02LogValue.hi = N3.frac (1729659863509) (549755813888) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (3459319726837 : Int) * (2199023255552 : Int) = (3459319726837 : Int) * 2 * 1099511627776 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G033082F02LogValue.lo) = N3.frac (3459319726837) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (1729659863509 : Int) * (1099511627776 : Int) = (1729659863509 : Int) * 2 * 549755813888 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G033082F02LogValue.hi) = N3.frac (1729659863509) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS003G033082F02AtanValue.lo = N3.frac (405652265487) (274877906944) := rfl
  have hBridge37 : q11EdgeS003G033082F02AtanValue.hi = N3.frac (811304530975) (549755813888) := rfl
  have hInt38 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((3459319726837 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (1260296471285 : Int) * 2199023255552 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G033082F02LogValue.lo) - (1 : Rat)) = N3.frac (1260296471285) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (1304339391976398445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (573654531217731187214362083328000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (6260686703266141066061 : Int) * (1260296471285 : Int) * (573654531217731187214362083328000 : Int) = (1578064271989447493955141274911677 : Int) * 1304339391976398445000 * 2199023255552 := rfl
  have hBridge47 : (q11EdgeS003G033082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G033082F02LogValue.lo) - (1 : Rat))) = N3.frac (1578064271989447493955141274911677) (573654531217731187214362083328000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (260867878395279689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (1120419006284631225028050944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (119365238965000000 : Int) * (405652265487 : Int) * (1120419006284631225028050944 : Int) = (756574681352334017202421875 : Int) * 260867878395279689 * 274877906944 := rfl
  have hBridge52 : (q11EdgeS003G033082Y * q11EdgeS003G033082F02AtanValue.lo) = N3.frac (756574681352334017202421875) (1120419006284631225028050944) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (573654531217731187214362083328000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (1120419006284631225028050944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (573654531217731187214362083328000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((1578064271989447493955141274911677 : Int) * 1120419006284631225028050944 + (756574681352334017202421875 : Int) * 573654531217731187214362083328000) * (573654531217731187214362083328000 : Int) = (1965430508841842510762781274911677 : Int) * 573654531217731187214362083328000 * 1120419006284631225028050944 := rfl
  have hBridge57 : ((q11EdgeS003G033082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G033082F02LogValue.lo) - (1 : Rat))) + (q11EdgeS003G033082Y * q11EdgeS003G033082F02AtanValue.lo)) = N3.frac (1965430508841842510762781274911677) (573654531217731187214362083328000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((1729659863509 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (630148235733 : Int) * 1099511627776 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G033082F02LogValue.hi) - (1 : Rat)) = N3.frac (630148235733) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (1304339391976398445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (1434136328044327968035905208320000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (6260686703266141066061 : Int) * (630148235733 : Int) * (1434136328044327968035905208320000 : Int) = (3945160680540210881533438953757713 : Int) * 1304339391976398445000 * 1099511627776 := rfl
  have hBridge67 : (q11EdgeS003G033082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G033082F02LogValue.hi) - (1 : Rat))) = N3.frac (3945160680540210881533438953757713) (1434136328044327968035905208320000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (260867878395279689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (2240838012569262450056101888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (119365238965000000 : Int) * (811304530975 : Int) * (2240838012569262450056101888 : Int) = (1513149362706533116263671875 : Int) * 260867878395279689 * 549755813888 := rfl
  have hBridge72 : (q11EdgeS003G033082Y * q11EdgeS003G033082F02AtanValue.hi) = N3.frac (1513149362706533116263671875) (2240838012569262450056101888) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (1434136328044327968035905208320000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (2240838012569262450056101888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (1434136328044327968035905208320000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((3945160680540210881533438953757713 : Int) * 2240838012569262450056101888 + (1513149362706533116263671875 : Int) * 1434136328044327968035905208320000) * (1434136328044327968035905208320000 : Int) = (4913576272672392075942188953757713 : Int) * 1434136328044327968035905208320000 * 2240838012569262450056101888 := rfl
  have hBridge77 : ((q11EdgeS003G033082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G033082F02LogValue.hi) - (1 : Rat))) + (q11EdgeS003G033082Y * q11EdgeS003G033082F02AtanValue.hi)) = N3.frac (4913576272672392075942188953757713) (1434136328044327968035905208320000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (573654531217731187214362083328000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (3767099500582 : Int) * 573654531217731187214362083328000 ≤ (1965430508841842510762781274911677 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 389735889471091092564660403044352 rfl
  have hInt80 : (1965430508841842510762781274911677 : Int) * 1099511627776 < ((3767099500582 : Int)+1) * 573654531217731187214362083328000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 183918641746640094649701680283647 rfl
  have hBridge81 : (rdn ((q11EdgeS003G033082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G033082F02LogValue.lo) - (1 : Rat))) + (q11EdgeS003G033082Y * q11EdgeS003G033082F02AtanValue.lo))) = N3.frac (3767099500582) 1099511627776 := root129_rdn_cert (3767099500582 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (1434136328044327968035905208320000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((3767099501018 : Int)-1) * 1434136328044327968035905208320000 < (4913576272672392075942188953757713 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1412125149723949616525975683596287 rfl
  have hInt84 : (4913576272672392075942188953757713 : Int) * 1099511627776 ≤ (3767099501018 : Int) * 1434136328044327968035905208320000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 22011178320378351509929524723712 rfl
  have hBridge85 : (rup ((q11EdgeS003G033082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G033082F02LogValue.hi) - (1 : Rat))) + (q11EdgeS003G033082Y * q11EdgeS003G033082F02AtanValue.hi))) = N3.frac (3767099501018) 1099511627776 := root129_rup_cert (3767099501018 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS003G033082F02.g.lo = N3.frac (1883549750291) (549755813888) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (3767099500582 : Int) * 549755813888 = (1883549750291 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS003G033082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G033082F02LogValue.lo) - (1 : Rat))) + (q11EdgeS003G033082Y * q11EdgeS003G033082F02AtanValue.lo))) = q11EdgeS003G033082F02.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS003G033082F02.g.hi = N3.frac (1883549750509) (549755813888) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (3767099501018 : Int) * 549755813888 = (1883549750509 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS003G033082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G033082F02LogValue.hi) - (1 : Rat))) + (q11EdgeS003G033082Y * q11EdgeS003G033082F02AtanValue.hi))) = q11EdgeS003G033082F02.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS003G033082F02.l.lo = N3.frac (3459319726837) (2199023255552) := rfl
  have hInt97 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (3459319726837 : Int) * 2199023255552 = (3459319726837 : Int) * 2199023255552 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G033082F02LogValue.lo) = q11EdgeS003G033082F02.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS003G033082F02.l.hi = N3.frac (1729659863509) (1099511627776) := rfl
  have hInt102 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1729659863509 : Int) * 1099511627776 = (1729659863509 : Int) * 1099511627776 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G033082F02LogValue.hi) = q11EdgeS003G033082F02.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS003G033082F02.a.lo = N3.frac (405652265487) (274877906944) := rfl
  have hInt107 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (405652265487 : Int) * 274877906944 = (405652265487 : Int) * 274877906944 := rfl
  have hBridge110 : q11EdgeS003G033082F02AtanValue.lo = q11EdgeS003G033082F02.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS003G033082F02.a.hi = N3.frac (811304530975) (549755813888) := rfl
  have hInt112 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (811304530975 : Int) * 549755813888 = (811304530975 : Int) * 549755813888 := rfl
  have hBridge115 : q11EdgeS003G033082F02AtanValue.hi = q11EdgeS003G033082F02.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS003G033082F02_exact : edge (q11EdgeS003G033082X + frequencyEdge 2) q11EdgeS003G033082Y = q11EdgeS003G033082F02 := by
  rw [q11EdgeS003G033082F02U_exact]
  exact q11EdgeS003G033082F02AtU_exact

end Li2Lean.P0.Q11Data
end
