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
def q11EdgeS003G033082F01U : Rat := ((4956347311289742621061 : Rat) / 1304339391976398445000)
def q11EdgeS003G033082F01LogArgument : Rat := ((24921580176958349699420134420401298240765721 : Rat) / 1701301249461360788202647913398418025000000)
def q11EdgeS003G033082F01AtanArgument : Rat := ((4956347311289742621061 : Rat) / 596826194825000000000)
theorem q11EdgeS003G033082F01U_exact : q11EdgeS003G033082X + frequencyEdge 1 = q11EdgeS003G033082F01U := by
  have hBridge1 : q11EdgeS003G033082X = N3.frac (2999838223325144953561) (1304339391976398445000) := rfl
  have hBridge2 : frequencyEdge 1 = N3.frac (3) (2) := by simp only [frequencyEdge, frequencyEdge2Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (1304339391976398445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1304339391976398445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((2999838223325144953561 : Int) * 2 + (3 : Int) * 1304339391976398445000) * (1304339391976398445000 : Int) = (4956347311289742621061 : Int) * 1304339391976398445000 * 2 := rfl
  have hBridge7 : (q11EdgeS003G033082X + frequencyEdge 1) = N3.frac (4956347311289742621061) (1304339391976398445000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge2).trans (N3.add hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS003G033082F01U = N3.frac (4956347311289742621061) (1304339391976398445000) := rfl
  have hInt9 : (1304339391976398445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1304339391976398445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (4956347311289742621061 : Int) * 1304339391976398445000 = (4956347311289742621061 : Int) * 1304339391976398445000 := rfl
  have hBridge12 : (q11EdgeS003G033082X + frequencyEdge 1) = q11EdgeS003G033082F01U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS003G033082F01LogArgument_exact : q11EdgeS003G033082F01U ^ 2 + q11EdgeS003G033082Y ^ 2 = q11EdgeS003G033082F01LogArgument := by
  have hBridge1 : q11EdgeS003G033082F01U = N3.frac (4956347311289742621061) (1304339391976398445000) := rfl
  have hInt2 : (1304339391976398445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1304339391976398445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1701301249461360788202647913398418025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (4956347311289742621061 : Int) * (4956347311289742621061 : Int) * (1701301249461360788202647913398418025000000 : Int) = (24565378670129060842639509420401298240765721 : Int) * 1304339391976398445000 * 1304339391976398445000 := rfl
  have hBridge6 : (q11EdgeS003G033082F01U * q11EdgeS003G033082F01U) = N3.frac (24565378670129060842639509420401298240765721) (1701301249461360788202647913398418025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G033082F01U ^ 2) = (q11EdgeS003G033082F01U * q11EdgeS003G033082F01U) := pow_two q11EdgeS003G033082F01U
  have hBridge8 : (q11EdgeS003G033082F01U ^ 2) = N3.frac (24565378670129060842639509420401298240765721) (1701301249461360788202647913398418025000000) := hBridge7.trans hBridge6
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
  have hInt20 : ((24565378670129060842639509420401298240765721 : Int) * 68052049978454431528105916535936721 + (14248060273171554271225000000000000 : Int) * 1701301249461360788202647913398418025000000) * (1701301249461360788202647913398418025000000 : Int) = (24921580176958349699420134420401298240765721 : Int) * 1701301249461360788202647913398418025000000 * 68052049978454431528105916535936721 := rfl
  have hBridge21 : ((q11EdgeS003G033082F01U ^ 2) + (q11EdgeS003G033082Y ^ 2)) = N3.frac (24921580176958349699420134420401298240765721) (1701301249461360788202647913398418025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS003G033082F01LogArgument = N3.frac (24921580176958349699420134420401298240765721) (1701301249461360788202647913398418025000000) := rfl
  have hInt23 : (1701301249461360788202647913398418025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1701301249461360788202647913398418025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (24921580176958349699420134420401298240765721 : Int) * 1701301249461360788202647913398418025000000 = (24921580176958349699420134420401298240765721 : Int) * 1701301249461360788202647913398418025000000 := rfl
  have hBridge26 : ((q11EdgeS003G033082F01U ^ 2) + (q11EdgeS003G033082Y ^ 2)) = q11EdgeS003G033082F01LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS003G033082F01AtanArgument_exact : q11EdgeS003G033082F01U / q11EdgeS003G033082Y = q11EdgeS003G033082F01AtanArgument := by
  have hBridge1 : q11EdgeS003G033082F01U = N3.frac (4956347311289742621061) (1304339391976398445000) := rfl
  have hBridge2 : q11EdgeS003G033082Y = N3.frac (119365238965000000) (260867878395279689) := rfl
  have hInt3 : (1304339391976398445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (260867878395279689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (596826194825000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (119365238965000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (4956347311289742621061 : Int) * 260867878395279689 * (596826194825000000000 : Int) = (4956347311289742621061 : Int) * 1304339391976398445000 * (119365238965000000 : Int) := rfl
  have hBridge8 : (q11EdgeS003G033082F01U / q11EdgeS003G033082Y) = N3.frac (4956347311289742621061) (596826194825000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS003G033082F01AtanArgument = N3.frac (4956347311289742621061) (596826194825000000000) := rfl
  have hInt10 : (596826194825000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (596826194825000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4956347311289742621061 : Int) * 596826194825000000000 = (4956347311289742621061 : Int) * 596826194825000000000 := rfl
  have hBridge13 : (q11EdgeS003G033082F01U / q11EdgeS003G033082Y) = q11EdgeS003G033082F01AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS003G033082F01LogK : Int := 4
def q11EdgeS003G033082F01LogDown : Rat := ((125830004367 : Rat) / 137438953472)
def q11EdgeS003G033082F01LogUp : Rat := ((1006640034937 : Rat) / 1099511627776)
def q11EdgeS003G033082F01LogY : Rat := ((-11608949105 : Rat) / 263268957839)
theorem q11EdgeS003G033082F01LogK_exact : logRed q11EdgeS003G033082F01LogArgument = q11EdgeS003G033082F01LogK := by
  have hBridge1 : q11EdgeS003G033082F01LogArgument = N3.frac (24921580176958349699420134420401298240765721) (1701301249461360788202647913398418025000000) := rfl
  have hInt2 : (1701301249461360788202647913398418025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (186105805140814464898834974657616689464681 : Int) * 24921580176958349699420134420401298240765721 + (-2726178415305708904976773875769552656747081 : Int) * 1701301249461360788202647913398418025000000 = 1 := rfl
  have hBridge4 : q11EdgeS003G033082F01LogArgument.num = (24921580176958349699420134420401298240765721 : Int) ∧ q11EdgeS003G033082F01LogArgument.den = (1701301249461360788202647913398418025000000 : Nat) := N3.canonical hInt2 (186105805140814464898834974657616689464681) (-2726178415305708904976773875769552656747081) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 144 ≤ 24921580176958349699420134420401298240765721 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (24921580176958349699420134420401298240765721 : Nat) < 2 ^ (144 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 24921580176958349699420134420401298240765721 = 144 := N3.log2 hInt5 hInt6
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
  have hInt21 : (24921580176958349699420134420401298240765721 : Int) * 1 * (27220819991381772611242366614374688400000000 : Int) = (24921580176958349699420134420401298240765721 : Int) * 1701301249461360788202647913398418025000000 * (16 : Int) := rfl
  have hBridge22 : (q11EdgeS003G033082F01LogArgument / pow2z (4 : Int)) = N3.frac (24921580176958349699420134420401298240765721) (27220819991381772611242366614374688400000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (27220819991381772611242366614374688400000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 27220819991381772611242366614374688399999999 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (24921580176958349699420134420401298240765721 : Int) * 3 ≤ (4 : Int) * 27220819991381772611242366614374688400000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 34118539434652041346709063196294858877702837 rfl
  have hBridge42 : (q11EdgeS003G033082F01LogArgument / pow2z (4 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (27220819991381772611242366614374688400000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 27220819991381772611242366614374688399999999 rfl
  have hInt45 : (2 : Int) * 27220819991381772611242366614374688400000000 ≤ (24921580176958349699420134420401298240765721 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 20323100548111503875775670032454517922297163 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS003G033082F01LogArgument / pow2z (4 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (144 : Int) - 140 = 4 := rfl
  have he : (Nat.log2 q11EdgeS003G033082F01LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS003G033082F01LogArgument.den : Int) = 4 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 24921580176958349699420134420401298240765721 : Int) - (Nat.log2 1701301249461360788202647913398418025000000 : Int)) = 4
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS003G033082F01LogArgument (4) he hBridge42 hBridge46
theorem q11EdgeS003G033082F01LogDown_exact : rdn (q11EdgeS003G033082F01LogArgument / pow2z q11EdgeS003G033082F01LogK) = q11EdgeS003G033082F01LogDown := by
  have hBridge1 : (16 : Rat) = N3.frac (16) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (16 : Int)
  have hInt2 : 0 ≤ (4 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4 rfl
  have hInt3 : ((2 : Int) ^ 4) = 16 := rfl
  have hBridge4 : pow2z (4 : Int) = (16 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (4 : Int) = (16 : Rat) := hBridge4
  have hBridge6 : pow2z (4 : Int) = N3.frac (16) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS003G033082F01LogK = pow2z (4 : Int) := by simp only [q11EdgeS003G033082F01LogK]
  have hBridge8 : pow2z q11EdgeS003G033082F01LogK = N3.frac (16) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G033082F01LogArgument = N3.frac (24921580176958349699420134420401298240765721) (1701301249461360788202647913398418025000000) := rfl
  have hInt10 : (1701301249461360788202647913398418025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (27220819991381772611242366614374688400000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (16 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (24921580176958349699420134420401298240765721 : Int) * 1 * (27220819991381772611242366614374688400000000 : Int) = (24921580176958349699420134420401298240765721 : Int) * 1701301249461360788202647913398418025000000 * (16 : Int) := rfl
  have hBridge15 : (q11EdgeS003G033082F01LogArgument / pow2z q11EdgeS003G033082F01LogK) = N3.frac (24921580176958349699420134420401298240765721) (27220819991381772611242366614374688400000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (27220819991381772611242366614374688400000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (1006640034936 : Int) * 27220819991381772611242366614374688400000000 ≤ (24921580176958349699420134420401298240765721 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6454406269448444826701361077849114972266496 rfl
  have hInt18 : (24921580176958349699420134420401298240765721 : Int) * 1099511627776 < ((1006640034936 : Int)+1) * 27220819991381772611242366614374688400000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 20766413721933327784541005536525573427733503 rfl
  have hBridge19 : (rdn (q11EdgeS003G033082F01LogArgument / pow2z q11EdgeS003G033082F01LogK)) = N3.frac (1006640034936) 1099511627776 := root129_rdn_cert (1006640034936 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS003G033082F01LogDown = N3.frac (125830004367) (137438953472) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1006640034936 : Int) * 137438953472 = (125830004367 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS003G033082F01LogArgument / pow2z q11EdgeS003G033082F01LogK)) = q11EdgeS003G033082F01LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS003G033082F01LogUp_exact : rup (q11EdgeS003G033082F01LogArgument / pow2z q11EdgeS003G033082F01LogK) = q11EdgeS003G033082F01LogUp := by
  have hBridge1 : (16 : Rat) = N3.frac (16) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (16 : Int)
  have hInt2 : 0 ≤ (4 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4 rfl
  have hInt3 : ((2 : Int) ^ 4) = 16 := rfl
  have hBridge4 : pow2z (4 : Int) = (16 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (4 : Int) = (16 : Rat) := hBridge4
  have hBridge6 : pow2z (4 : Int) = N3.frac (16) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS003G033082F01LogK = pow2z (4 : Int) := by simp only [q11EdgeS003G033082F01LogK]
  have hBridge8 : pow2z q11EdgeS003G033082F01LogK = N3.frac (16) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G033082F01LogArgument = N3.frac (24921580176958349699420134420401298240765721) (1701301249461360788202647913398418025000000) := rfl
  have hInt10 : (1701301249461360788202647913398418025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (27220819991381772611242366614374688400000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (16 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (24921580176958349699420134420401298240765721 : Int) * 1 * (27220819991381772611242366614374688400000000 : Int) = (24921580176958349699420134420401298240765721 : Int) * 1701301249461360788202647913398418025000000 * (16 : Int) := rfl
  have hBridge15 : (q11EdgeS003G033082F01LogArgument / pow2z q11EdgeS003G033082F01LogK) = N3.frac (24921580176958349699420134420401298240765721) (27220819991381772611242366614374688400000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (27220819991381772611242366614374688400000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((1006640034937 : Int)-1) * 27220819991381772611242366614374688400000000 < (24921580176958349699420134420401298240765721 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6454406269448444826701361077849114972266495 rfl
  have hInt18 : (24921580176958349699420134420401298240765721 : Int) * 1099511627776 ≤ (1006640034937 : Int) * 27220819991381772611242366614374688400000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 20766413721933327784541005536525573427733504 rfl
  have hBridge19 : (rup (q11EdgeS003G033082F01LogArgument / pow2z q11EdgeS003G033082F01LogK)) = N3.frac (1006640034937) 1099511627776 := root129_rup_cert (1006640034937 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS003G033082F01LogUp = N3.frac (1006640034937) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1006640034937 : Int) * 1099511627776 = (1006640034937 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS003G033082F01LogArgument / pow2z q11EdgeS003G033082F01LogK)) = q11EdgeS003G033082F01LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS003G033082F01LogY_exact : logCoordinate q11EdgeS003G033082F01LogDown = q11EdgeS003G033082F01LogY := by
  have hBridge1 : q11EdgeS003G033082F01LogDown = N3.frac (125830004367) (137438953472) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((125830004367 : Int) * 1 - (1 : Int) * 137438953472) * (137438953472 : Int) = (-11608949105 : Int) * 137438953472 * 1 := rfl
  have hBridge7 : (q11EdgeS003G033082F01LogDown - (1 : Rat)) = N3.frac (-11608949105) (137438953472) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((125830004367 : Int) * 1 + (1 : Int) * 137438953472) * (137438953472 : Int) = (263268957839 : Int) * 137438953472 * 1 := rfl
  have hBridge13 : (q11EdgeS003G033082F01LogDown + (1 : Rat)) = N3.frac (263268957839) (137438953472) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (263268957839 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (263268957839 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-11608949105 : Int) * 137438953472 * (263268957839 : Int) = (-11608949105 : Int) * 137438953472 * (263268957839 : Int) := rfl
  have hBridge19 : ((q11EdgeS003G033082F01LogDown - (1 : Rat)) / (q11EdgeS003G033082F01LogDown + (1 : Rat))) = N3.frac (-11608949105) (263268957839) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS003G033082F01LogDown = ((q11EdgeS003G033082F01LogDown - (1 : Rat)) / (q11EdgeS003G033082F01LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS003G033082F01LogDown = N3.frac (-11608949105) (263268957839) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS003G033082F01LogY = N3.frac (-11608949105) (263268957839) := rfl
  have hInt23 : (263268957839 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (263268957839 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-11608949105 : Int) * 263268957839 = (-11608949105 : Int) * 263268957839 := rfl
  have hBridge26 : logCoordinate q11EdgeS003G033082F01LogDown = q11EdgeS003G033082F01LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS003G033082F01LogH0 : Rat := ((1109204176206111013461063237690563718101611065537349115391853629466004928815850084955980403939481741881351600883830268 : Rat) / 1108484889384595084622337485559557438670398862347853455369000508856042333871458474773158661133650656641341130200665493)
def q11EdgeS003G033082F01LogH1 : Rat := ((5337234553472459548937775635819751030839660655109442777416410432156586990884244970783337012551 : Rat) / 15993019572889123483326582801970770228529069164497975201850498877449187725413960212817561006133)
def q11EdgeS003G033082F01LogH2 : Rat := ((231065351986986497504092986577402763517163018978112843027475603495338848 : Rat) / 1153721974508898522490116803374617021443903449996991122242345258153869865)
def q11EdgeS003G033082F01LogH3 : Rat := ((476311589231463368213081423266393618241443322159 : Rat) / 3329138411663318418650351896895785187160736625013)
def q11EdgeS003G033082F01LogH4 : Rat := ((763628895071867077758356 : Rat) / 6861743872001682795442179)
def q11EdgeS003G033082F01LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS003G033082F01LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS003G033082F01LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS003G033082F01LogP1 : Rat := ((134767699322480301025 : Rat) / 69310544161633159549921)
def q11EdgeS003G033082F01LogP2 : Rat := ((18162332780674457387926727499174616050625 : Rat) / 4803951531981700459812917600138218163291106241)
def q11EdgeS003G033082F01LogP3 : Rat := ((2447695803180762832672559766650933688928174384919346639390625 : Rat) / 332964494807762921353569063022977495366205901875033512912653754156961)
def q11EdgeS003G033082F01LogP4 : Rat := ((329870332035961967451364450960902048265328690229192032426542418038885872562890625 : Rat) / 23077950321629326815767074750318571758339205143575721791992061872221050108822453409549150081)
def q11EdgeS003G033082F01LogP5 : Rat := ((44455865723229263579106997855566368201960832091014267934937331064439701738019308659622631994150390625 : Rat) / 1599545294927265634375667367329808713810099368467321003418471152750421838198352777450445398461256358789814040693601)
def q11EdgeS003G033082F01LogP6 : Rat := ((5991214744908719662774706829872107353512100518665668593730747137984354963649761735065798665992925232858835882871337890625 : Rat) / 110865354802588781413386773440651823606350051510755489706001832101933758725319105991252659309262254589814181166559241130858607787824755521)
theorem q11EdgeS003G033082F01LogH6_exact : hsum (q11EdgeS003G033082F01LogY ^ 2) 6 0 = q11EdgeS003G033082F01LogH6 := by
  have hBridge1 : q11EdgeS003G033082F01LogY = N3.frac (-11608949105) (263268957839) := rfl
  have hInt2 : (263268957839 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (263268957839 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (69310544161633159549921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-11608949105 : Int) * (-11608949105 : Int) * (69310544161633159549921 : Int) = (134767699322480301025 : Int) * 263268957839 * 263268957839 := rfl
  have hBridge6 : (q11EdgeS003G033082F01LogY * q11EdgeS003G033082F01LogY) = N3.frac (134767699322480301025) (69310544161633159549921) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G033082F01LogY ^ 2) = (q11EdgeS003G033082F01LogY * q11EdgeS003G033082F01LogY) := pow_two q11EdgeS003G033082F01LogY
  have hBridge8 : (q11EdgeS003G033082F01LogY ^ 2) = N3.frac (134767699322480301025) (69310544161633159549921) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G033082F01LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS003G033082F01LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS003G033082F01LogH5_exact : hsum (q11EdgeS003G033082F01LogY ^ 2) 5 1 = q11EdgeS003G033082F01LogH5 := by
  have hBridge1 : q11EdgeS003G033082F01LogY = N3.frac (-11608949105) (263268957839) := rfl
  have hInt2 : (263268957839 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (263268957839 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (69310544161633159549921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-11608949105 : Int) * (-11608949105 : Int) * (69310544161633159549921 : Int) = (134767699322480301025 : Int) * 263268957839 * 263268957839 := rfl
  have hBridge6 : (q11EdgeS003G033082F01LogY * q11EdgeS003G033082F01LogY) = N3.frac (134767699322480301025) (69310544161633159549921) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G033082F01LogY ^ 2) = (q11EdgeS003G033082F01LogY * q11EdgeS003G033082F01LogY) := pow_two q11EdgeS003G033082F01LogY
  have hBridge8 : (q11EdgeS003G033082F01LogY ^ 2) = N3.frac (134767699322480301025) (69310544161633159549921) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G033082F01LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G033082F01LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (69310544161633159549921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (134767699322480301025 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 69310544161633159549921 * 1 := rfl
  have hBridge23 : ((q11EdgeS003G033082F01LogY ^ 2) * q11EdgeS003G033082F01LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS003G033082F01LogY ^ 2) * q11EdgeS003G033082F01LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS003G033082F01LogY ^ 2) * q11EdgeS003G033082F01LogH6)) = q11EdgeS003G033082F01LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G033082F01LogY ^ 2) 5 0 q11EdgeS003G033082F01LogH6 q11EdgeS003G033082F01LogH5 q11EdgeS003G033082F01LogH6_exact hBridge32
theorem q11EdgeS003G033082F01LogH4_exact : hsum (q11EdgeS003G033082F01LogY ^ 2) 4 2 = q11EdgeS003G033082F01LogH4 := by
  have hBridge1 : q11EdgeS003G033082F01LogY = N3.frac (-11608949105) (263268957839) := rfl
  have hInt2 : (263268957839 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (263268957839 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (69310544161633159549921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-11608949105 : Int) * (-11608949105 : Int) * (69310544161633159549921 : Int) = (134767699322480301025 : Int) * 263268957839 * 263268957839 := rfl
  have hBridge6 : (q11EdgeS003G033082F01LogY * q11EdgeS003G033082F01LogY) = N3.frac (134767699322480301025) (69310544161633159549921) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G033082F01LogY ^ 2) = (q11EdgeS003G033082F01LogY * q11EdgeS003G033082F01LogY) := pow_two q11EdgeS003G033082F01LogY
  have hBridge8 : (q11EdgeS003G033082F01LogY ^ 2) = N3.frac (134767699322480301025) (69310544161633159549921) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G033082F01LogH4 = N3.frac (763628895071867077758356) (6861743872001682795442179) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G033082F01LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (69310544161633159549921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (762415985777964755049131 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (134767699322480301025 : Int) * (1 : Int) * (762415985777964755049131 : Int) = (134767699322480301025 : Int) * 69310544161633159549921 * 11 := rfl
  have hBridge23 : ((q11EdgeS003G033082F01LogY ^ 2) * q11EdgeS003G033082F01LogH5) = N3.frac (134767699322480301025) (762415985777964755049131) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (762415985777964755049131 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (6861743872001682795442179 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 762415985777964755049131 + (134767699322480301025 : Int) * 9) * (6861743872001682795442179 : Int) = (763628895071867077758356 : Int) * 9 * 762415985777964755049131 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS003G033082F01LogY ^ 2) * q11EdgeS003G033082F01LogH5)) = N3.frac (763628895071867077758356) (6861743872001682795442179) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (6861743872001682795442179 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (6861743872001682795442179 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (763628895071867077758356 : Int) * 6861743872001682795442179 = (763628895071867077758356 : Int) * 6861743872001682795442179 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS003G033082F01LogY ^ 2) * q11EdgeS003G033082F01LogH5)) = q11EdgeS003G033082F01LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G033082F01LogY ^ 2) 4 1 q11EdgeS003G033082F01LogH5 q11EdgeS003G033082F01LogH4 q11EdgeS003G033082F01LogH5_exact hBridge32
theorem q11EdgeS003G033082F01LogH3_exact : hsum (q11EdgeS003G033082F01LogY ^ 2) 3 3 = q11EdgeS003G033082F01LogH3 := by
  have hBridge1 : q11EdgeS003G033082F01LogY = N3.frac (-11608949105) (263268957839) := rfl
  have hInt2 : (263268957839 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (263268957839 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (69310544161633159549921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-11608949105 : Int) * (-11608949105 : Int) * (69310544161633159549921 : Int) = (134767699322480301025 : Int) * 263268957839 * 263268957839 := rfl
  have hBridge6 : (q11EdgeS003G033082F01LogY * q11EdgeS003G033082F01LogY) = N3.frac (134767699322480301025) (69310544161633159549921) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G033082F01LogY ^ 2) = (q11EdgeS003G033082F01LogY * q11EdgeS003G033082F01LogY) := pow_two q11EdgeS003G033082F01LogY
  have hBridge8 : (q11EdgeS003G033082F01LogY ^ 2) = N3.frac (134767699322480301025) (69310544161633159549921) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G033082F01LogH3 = N3.frac (476311589231463368213081423266393618241443322159) (3329138411663318418650351896895785187160736625013) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G033082F01LogH4 = N3.frac (763628895071867077758356) (6861743872001682795442179) := rfl
  have hInt19 : (69310544161633159549921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (6861743872001682795442179 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (475591201666188345521478842413683598165819517859 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (134767699322480301025 : Int) * (763628895071867077758356 : Int) * (475591201666188345521478842413683598165819517859 : Int) = (102912509325003241657511550387145725089114900 : Int) * 69310544161633159549921 * 6861743872001682795442179 := rfl
  have hBridge23 : ((q11EdgeS003G033082F01LogY ^ 2) * q11EdgeS003G033082F01LogH4) = N3.frac (102912509325003241657511550387145725089114900) (475591201666188345521478842413683598165819517859) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (475591201666188345521478842413683598165819517859 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (3329138411663318418650351896895785187160736625013 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 475591201666188345521478842413683598165819517859 + (102912509325003241657511550387145725089114900 : Int) * 7) * (3329138411663318418650351896895785187160736625013 : Int) = (476311589231463368213081423266393618241443322159 : Int) * 7 * 475591201666188345521478842413683598165819517859 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS003G033082F01LogY ^ 2) * q11EdgeS003G033082F01LogH4)) = N3.frac (476311589231463368213081423266393618241443322159) (3329138411663318418650351896895785187160736625013) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (3329138411663318418650351896895785187160736625013 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (3329138411663318418650351896895785187160736625013 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (476311589231463368213081423266393618241443322159 : Int) * 3329138411663318418650351896895785187160736625013 = (476311589231463368213081423266393618241443322159 : Int) * 3329138411663318418650351896895785187160736625013 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS003G033082F01LogY ^ 2) * q11EdgeS003G033082F01LogH4)) = q11EdgeS003G033082F01LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G033082F01LogY ^ 2) 3 2 q11EdgeS003G033082F01LogH4 q11EdgeS003G033082F01LogH3 q11EdgeS003G033082F01LogH4_exact hBridge32
theorem q11EdgeS003G033082F01LogH2_exact : hsum (q11EdgeS003G033082F01LogY ^ 2) 2 4 = q11EdgeS003G033082F01LogH2 := by
  have hBridge1 : q11EdgeS003G033082F01LogY = N3.frac (-11608949105) (263268957839) := rfl
  have hInt2 : (263268957839 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (263268957839 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (69310544161633159549921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-11608949105 : Int) * (-11608949105 : Int) * (69310544161633159549921 : Int) = (134767699322480301025 : Int) * 263268957839 * 263268957839 := rfl
  have hBridge6 : (q11EdgeS003G033082F01LogY * q11EdgeS003G033082F01LogY) = N3.frac (134767699322480301025) (69310544161633159549921) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G033082F01LogY ^ 2) = (q11EdgeS003G033082F01LogY * q11EdgeS003G033082F01LogY) := pow_two q11EdgeS003G033082F01LogY
  have hBridge8 : (q11EdgeS003G033082F01LogY ^ 2) = N3.frac (134767699322480301025) (69310544161633159549921) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G033082F01LogH2 = N3.frac (231065351986986497504092986577402763517163018978112843027475603495338848) (1153721974508898522490116803374617021443903449996991122242345258153869865) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G033082F01LogH3 = N3.frac (476311589231463368213081423266393618241443322159) (3329138411663318418650351896895785187160736625013) := rfl
  have hInt19 : (69310544161633159549921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3329138411663318418650351896895785187160736625013 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (230744394901779704498023360674923404288780689999398224448469051630773973 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (134767699322480301025 : Int) * (476311589231463368213081423266393618241443322159 : Int) * (230744394901779704498023360674923404288780689999398224448469051630773973 : Int) = (64191417041358601213925180495871845676465795742923715801310372912975 : Int) * 69310544161633159549921 * 3329138411663318418650351896895785187160736625013 := rfl
  have hBridge23 : ((q11EdgeS003G033082F01LogY ^ 2) * q11EdgeS003G033082F01LogH3) = N3.frac (64191417041358601213925180495871845676465795742923715801310372912975) (230744394901779704498023360674923404288780689999398224448469051630773973) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (230744394901779704498023360674923404288780689999398224448469051630773973 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1153721974508898522490116803374617021443903449996991122242345258153869865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 230744394901779704498023360674923404288780689999398224448469051630773973 + (64191417041358601213925180495871845676465795742923715801310372912975 : Int) * 5) * (1153721974508898522490116803374617021443903449996991122242345258153869865 : Int) = (231065351986986497504092986577402763517163018978112843027475603495338848 : Int) * 5 * 230744394901779704498023360674923404288780689999398224448469051630773973 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS003G033082F01LogY ^ 2) * q11EdgeS003G033082F01LogH3)) = N3.frac (231065351986986497504092986577402763517163018978112843027475603495338848) (1153721974508898522490116803374617021443903449996991122242345258153869865) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1153721974508898522490116803374617021443903449996991122242345258153869865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1153721974508898522490116803374617021443903449996991122242345258153869865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (231065351986986497504092986577402763517163018978112843027475603495338848 : Int) * 1153721974508898522490116803374617021443903449996991122242345258153869865 = (231065351986986497504092986577402763517163018978112843027475603495338848 : Int) * 1153721974508898522490116803374617021443903449996991122242345258153869865 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS003G033082F01LogY ^ 2) * q11EdgeS003G033082F01LogH3)) = q11EdgeS003G033082F01LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G033082F01LogY ^ 2) 2 3 q11EdgeS003G033082F01LogH3 q11EdgeS003G033082F01LogH2 q11EdgeS003G033082F01LogH3_exact hBridge32
theorem q11EdgeS003G033082F01LogH1_exact : hsum (q11EdgeS003G033082F01LogY ^ 2) 1 5 = q11EdgeS003G033082F01LogH1 := by
  have hBridge1 : q11EdgeS003G033082F01LogY = N3.frac (-11608949105) (263268957839) := rfl
  have hInt2 : (263268957839 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (263268957839 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (69310544161633159549921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-11608949105 : Int) * (-11608949105 : Int) * (69310544161633159549921 : Int) = (134767699322480301025 : Int) * 263268957839 * 263268957839 := rfl
  have hBridge6 : (q11EdgeS003G033082F01LogY * q11EdgeS003G033082F01LogY) = N3.frac (134767699322480301025) (69310544161633159549921) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G033082F01LogY ^ 2) = (q11EdgeS003G033082F01LogY * q11EdgeS003G033082F01LogY) := pow_two q11EdgeS003G033082F01LogY
  have hBridge8 : (q11EdgeS003G033082F01LogY ^ 2) = N3.frac (134767699322480301025) (69310544161633159549921) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G033082F01LogH1 = N3.frac (5337234553472459548937775635819751030839660655109442777416410432156586990884244970783337012551) (15993019572889123483326582801970770228529069164497975201850498877449187725413960212817561006133) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G033082F01LogH2 = N3.frac (231065351986986497504092986577402763517163018978112843027475603495338848) (1153721974508898522490116803374617021443903449996991122242345258153869865) := rfl
  have hInt19 : (69310544161633159549921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1153721974508898522490116803374617021443903449996991122242345258153869865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (15993019572889123483326582801970770228529069164497975201850498877449187725413960212817561006133 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (134767699322480301025 : Int) * (231065351986986497504092986577402763517163018978112843027475603495338848 : Int) * (15993019572889123483326582801970770228529069164497975201850498877449187725413960212817561006133 : Int) = (6228029176085054495581368496160954663304266943451043466244139673524415746258233177483343840 : Int) * 69310544161633159549921 * 1153721974508898522490116803374617021443903449996991122242345258153869865 := rfl
  have hBridge23 : ((q11EdgeS003G033082F01LogY ^ 2) * q11EdgeS003G033082F01LogH2) = N3.frac (6228029176085054495581368496160954663304266943451043466244139673524415746258233177483343840) (15993019572889123483326582801970770228529069164497975201850498877449187725413960212817561006133) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (15993019572889123483326582801970770228529069164497975201850498877449187725413960212817561006133 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (15993019572889123483326582801970770228529069164497975201850498877449187725413960212817561006133 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 15993019572889123483326582801970770228529069164497975201850498877449187725413960212817561006133 + (6228029176085054495581368496160954663304266943451043466244139673524415746258233177483343840 : Int) * 3) * (15993019572889123483326582801970770228529069164497975201850498877449187725413960212817561006133 : Int) = (5337234553472459548937775635819751030839660655109442777416410432156586990884244970783337012551 : Int) * 3 * 15993019572889123483326582801970770228529069164497975201850498877449187725413960212817561006133 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS003G033082F01LogY ^ 2) * q11EdgeS003G033082F01LogH2)) = N3.frac (5337234553472459548937775635819751030839660655109442777416410432156586990884244970783337012551) (15993019572889123483326582801970770228529069164497975201850498877449187725413960212817561006133) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (15993019572889123483326582801970770228529069164497975201850498877449187725413960212817561006133 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (15993019572889123483326582801970770228529069164497975201850498877449187725413960212817561006133 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (5337234553472459548937775635819751030839660655109442777416410432156586990884244970783337012551 : Int) * 15993019572889123483326582801970770228529069164497975201850498877449187725413960212817561006133 = (5337234553472459548937775635819751030839660655109442777416410432156586990884244970783337012551 : Int) * 15993019572889123483326582801970770228529069164497975201850498877449187725413960212817561006133 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS003G033082F01LogY ^ 2) * q11EdgeS003G033082F01LogH2)) = q11EdgeS003G033082F01LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G033082F01LogY ^ 2) 1 4 q11EdgeS003G033082F01LogH2 q11EdgeS003G033082F01LogH1 q11EdgeS003G033082F01LogH2_exact hBridge32
theorem q11EdgeS003G033082F01LogH0_exact : hsum (q11EdgeS003G033082F01LogY ^ 2) 0 6 = q11EdgeS003G033082F01LogH0 := by
  have hBridge1 : q11EdgeS003G033082F01LogY = N3.frac (-11608949105) (263268957839) := rfl
  have hInt2 : (263268957839 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (263268957839 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (69310544161633159549921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-11608949105 : Int) * (-11608949105 : Int) * (69310544161633159549921 : Int) = (134767699322480301025 : Int) * 263268957839 * 263268957839 := rfl
  have hBridge6 : (q11EdgeS003G033082F01LogY * q11EdgeS003G033082F01LogY) = N3.frac (134767699322480301025) (69310544161633159549921) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G033082F01LogY ^ 2) = (q11EdgeS003G033082F01LogY * q11EdgeS003G033082F01LogY) := pow_two q11EdgeS003G033082F01LogY
  have hBridge8 : (q11EdgeS003G033082F01LogY ^ 2) = N3.frac (134767699322480301025) (69310544161633159549921) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G033082F01LogH0 = N3.frac (1109204176206111013461063237690563718101611065537349115391853629466004928815850084955980403939481741881351600883830268) (1108484889384595084622337485559557438670398862347853455369000508856042333871458474773158661133650656641341130200665493) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G033082F01LogH1 = N3.frac (5337234553472459548937775635819751030839660655109442777416410432156586990884244970783337012551) (15993019572889123483326582801970770228529069164497975201850498877449187725413960212817561006133) := rfl
  have hInt19 : (69310544161633159549921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (15993019572889123483326582801970770228529069164497975201850498877449187725413960212817561006133 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1108484889384595084622337485559557438670398862347853455369000508856042333871458474773158661133650656641341130200665493 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (134767699322480301025 : Int) * (5337234553472459548937775635819751030839660655109442777416410432156586990884244970783337012551 : Int) * (1108484889384595084622337485559557438670398862347853455369000508856042333871458474773158661133650656641341130200665493 : Int) = (719286821515928838725752131006279431212203189495660022853120609962594944391610182821742805831085240010470683164775 : Int) * 69310544161633159549921 * 15993019572889123483326582801970770228529069164497975201850498877449187725413960212817561006133 := rfl
  have hBridge23 : ((q11EdgeS003G033082F01LogY ^ 2) * q11EdgeS003G033082F01LogH1) = N3.frac (719286821515928838725752131006279431212203189495660022853120609962594944391610182821742805831085240010470683164775) (1108484889384595084622337485559557438670398862347853455369000508856042333871458474773158661133650656641341130200665493) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1108484889384595084622337485559557438670398862347853455369000508856042333871458474773158661133650656641341130200665493 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1108484889384595084622337485559557438670398862347853455369000508856042333871458474773158661133650656641341130200665493 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1108484889384595084622337485559557438670398862347853455369000508856042333871458474773158661133650656641341130200665493 + (719286821515928838725752131006279431212203189495660022853120609962594944391610182821742805831085240010470683164775 : Int) * 1) * (1108484889384595084622337485559557438670398862347853455369000508856042333871458474773158661133650656641341130200665493 : Int) = (1109204176206111013461063237690563718101611065537349115391853629466004928815850084955980403939481741881351600883830268 : Int) * 1 * 1108484889384595084622337485559557438670398862347853455369000508856042333871458474773158661133650656641341130200665493 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS003G033082F01LogY ^ 2) * q11EdgeS003G033082F01LogH1)) = N3.frac (1109204176206111013461063237690563718101611065537349115391853629466004928815850084955980403939481741881351600883830268) (1108484889384595084622337485559557438670398862347853455369000508856042333871458474773158661133650656641341130200665493) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1108484889384595084622337485559557438670398862347853455369000508856042333871458474773158661133650656641341130200665493 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1108484889384595084622337485559557438670398862347853455369000508856042333871458474773158661133650656641341130200665493 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1109204176206111013461063237690563718101611065537349115391853629466004928815850084955980403939481741881351600883830268 : Int) * 1108484889384595084622337485559557438670398862347853455369000508856042333871458474773158661133650656641341130200665493 = (1109204176206111013461063237690563718101611065537349115391853629466004928815850084955980403939481741881351600883830268 : Int) * 1108484889384595084622337485559557438670398862347853455369000508856042333871458474773158661133650656641341130200665493 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS003G033082F01LogY ^ 2) * q11EdgeS003G033082F01LogH1)) = q11EdgeS003G033082F01LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G033082F01LogY ^ 2) 0 5 q11EdgeS003G033082F01LogH1 q11EdgeS003G033082F01LogH0 q11EdgeS003G033082F01LogH1_exact hBridge32
theorem q11EdgeS003G033082F01LogP0_exact : (q11EdgeS003G033082F01LogY ^ 2) ^ (0 : Nat) = q11EdgeS003G033082F01LogP0 := by
  have hBridge1 : q11EdgeS003G033082F01LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS003G033082F01LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS003G033082F01LogP1_exact : (q11EdgeS003G033082F01LogY ^ 2) ^ (1 : Nat) = q11EdgeS003G033082F01LogP1 := by
  have hBridge1 : q11EdgeS003G033082F01LogP1 = N3.frac (134767699322480301025) (69310544161633159549921) := rfl
  have hBridge2 : q11EdgeS003G033082F01LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS003G033082F01LogY = N3.frac (-11608949105) (263268957839) := rfl
  have hInt4 : (263268957839 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (263268957839 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (69310544161633159549921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-11608949105 : Int) * (-11608949105 : Int) * (69310544161633159549921 : Int) = (134767699322480301025 : Int) * 263268957839 * 263268957839 := rfl
  have hBridge8 : (q11EdgeS003G033082F01LogY * q11EdgeS003G033082F01LogY) = N3.frac (134767699322480301025) (69310544161633159549921) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G033082F01LogY ^ 2) = (q11EdgeS003G033082F01LogY * q11EdgeS003G033082F01LogY) := pow_two q11EdgeS003G033082F01LogY
  have hBridge10 : (q11EdgeS003G033082F01LogY ^ 2) = N3.frac (134767699322480301025) (69310544161633159549921) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (69310544161633159549921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (69310544161633159549921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (134767699322480301025 : Int) * (69310544161633159549921 : Int) = (134767699322480301025 : Int) * 1 * 69310544161633159549921 := rfl
  have hBridge15 : (q11EdgeS003G033082F01LogP0 * (q11EdgeS003G033082F01LogY ^ 2)) = N3.frac (134767699322480301025) (69310544161633159549921) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (69310544161633159549921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (69310544161633159549921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (134767699322480301025 : Int) * 69310544161633159549921 = (134767699322480301025 : Int) * 69310544161633159549921 := rfl
  have hBridge19 : (q11EdgeS003G033082F01LogP0 * (q11EdgeS003G033082F01LogY ^ 2)) = q11EdgeS003G033082F01LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G033082F01LogY ^ 2) 0 q11EdgeS003G033082F01LogP0 q11EdgeS003G033082F01LogP1 q11EdgeS003G033082F01LogP0_exact hBridge19
theorem q11EdgeS003G033082F01LogP2_exact : (q11EdgeS003G033082F01LogY ^ 2) ^ (2 : Nat) = q11EdgeS003G033082F01LogP2 := by
  have hBridge1 : q11EdgeS003G033082F01LogP2 = N3.frac (18162332780674457387926727499174616050625) (4803951531981700459812917600138218163291106241) := rfl
  have hBridge2 : q11EdgeS003G033082F01LogP1 = N3.frac (134767699322480301025) (69310544161633159549921) := rfl
  have hBridge3 : q11EdgeS003G033082F01LogY = N3.frac (-11608949105) (263268957839) := rfl
  have hInt4 : (263268957839 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (263268957839 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (69310544161633159549921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-11608949105 : Int) * (-11608949105 : Int) * (69310544161633159549921 : Int) = (134767699322480301025 : Int) * 263268957839 * 263268957839 := rfl
  have hBridge8 : (q11EdgeS003G033082F01LogY * q11EdgeS003G033082F01LogY) = N3.frac (134767699322480301025) (69310544161633159549921) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G033082F01LogY ^ 2) = (q11EdgeS003G033082F01LogY * q11EdgeS003G033082F01LogY) := pow_two q11EdgeS003G033082F01LogY
  have hBridge10 : (q11EdgeS003G033082F01LogY ^ 2) = N3.frac (134767699322480301025) (69310544161633159549921) := hBridge9.trans hBridge8
  have hInt11 : (69310544161633159549921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (69310544161633159549921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4803951531981700459812917600138218163291106241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (134767699322480301025 : Int) * (134767699322480301025 : Int) * (4803951531981700459812917600138218163291106241 : Int) = (18162332780674457387926727499174616050625 : Int) * 69310544161633159549921 * 69310544161633159549921 := rfl
  have hBridge15 : (q11EdgeS003G033082F01LogP1 * (q11EdgeS003G033082F01LogY ^ 2)) = N3.frac (18162332780674457387926727499174616050625) (4803951531981700459812917600138218163291106241) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (4803951531981700459812917600138218163291106241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (4803951531981700459812917600138218163291106241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (18162332780674457387926727499174616050625 : Int) * 4803951531981700459812917600138218163291106241 = (18162332780674457387926727499174616050625 : Int) * 4803951531981700459812917600138218163291106241 := rfl
  have hBridge19 : (q11EdgeS003G033082F01LogP1 * (q11EdgeS003G033082F01LogY ^ 2)) = q11EdgeS003G033082F01LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G033082F01LogY ^ 2) 1 q11EdgeS003G033082F01LogP1 q11EdgeS003G033082F01LogP2 q11EdgeS003G033082F01LogP1_exact hBridge19
theorem q11EdgeS003G033082F01LogP3_exact : (q11EdgeS003G033082F01LogY ^ 2) ^ (3 : Nat) = q11EdgeS003G033082F01LogP3 := by
  have hBridge1 : q11EdgeS003G033082F01LogP3 = N3.frac (2447695803180762832672559766650933688928174384919346639390625) (332964494807762921353569063022977495366205901875033512912653754156961) := rfl
  have hBridge2 : q11EdgeS003G033082F01LogP2 = N3.frac (18162332780674457387926727499174616050625) (4803951531981700459812917600138218163291106241) := rfl
  have hBridge3 : q11EdgeS003G033082F01LogY = N3.frac (-11608949105) (263268957839) := rfl
  have hInt4 : (263268957839 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (263268957839 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (69310544161633159549921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-11608949105 : Int) * (-11608949105 : Int) * (69310544161633159549921 : Int) = (134767699322480301025 : Int) * 263268957839 * 263268957839 := rfl
  have hBridge8 : (q11EdgeS003G033082F01LogY * q11EdgeS003G033082F01LogY) = N3.frac (134767699322480301025) (69310544161633159549921) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G033082F01LogY ^ 2) = (q11EdgeS003G033082F01LogY * q11EdgeS003G033082F01LogY) := pow_two q11EdgeS003G033082F01LogY
  have hBridge10 : (q11EdgeS003G033082F01LogY ^ 2) = N3.frac (134767699322480301025) (69310544161633159549921) := hBridge9.trans hBridge8
  have hInt11 : (4803951531981700459812917600138218163291106241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (69310544161633159549921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (332964494807762921353569063022977495366205901875033512912653754156961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (18162332780674457387926727499174616050625 : Int) * (134767699322480301025 : Int) * (332964494807762921353569063022977495366205901875033512912653754156961 : Int) = (2447695803180762832672559766650933688928174384919346639390625 : Int) * 4803951531981700459812917600138218163291106241 * 69310544161633159549921 := rfl
  have hBridge15 : (q11EdgeS003G033082F01LogP2 * (q11EdgeS003G033082F01LogY ^ 2)) = N3.frac (2447695803180762832672559766650933688928174384919346639390625) (332964494807762921353569063022977495366205901875033512912653754156961) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (332964494807762921353569063022977495366205901875033512912653754156961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (332964494807762921353569063022977495366205901875033512912653754156961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (2447695803180762832672559766650933688928174384919346639390625 : Int) * 332964494807762921353569063022977495366205901875033512912653754156961 = (2447695803180762832672559766650933688928174384919346639390625 : Int) * 332964494807762921353569063022977495366205901875033512912653754156961 := rfl
  have hBridge19 : (q11EdgeS003G033082F01LogP2 * (q11EdgeS003G033082F01LogY ^ 2)) = q11EdgeS003G033082F01LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G033082F01LogY ^ 2) 2 q11EdgeS003G033082F01LogP2 q11EdgeS003G033082F01LogP3 q11EdgeS003G033082F01LogP2_exact hBridge19
theorem q11EdgeS003G033082F01LogP4_exact : (q11EdgeS003G033082F01LogY ^ 2) ^ (4 : Nat) = q11EdgeS003G033082F01LogP4 := by
  have hBridge1 : q11EdgeS003G033082F01LogP4 = N3.frac (329870332035961967451364450960902048265328690229192032426542418038885872562890625) (23077950321629326815767074750318571758339205143575721791992061872221050108822453409549150081) := rfl
  have hBridge2 : q11EdgeS003G033082F01LogP3 = N3.frac (2447695803180762832672559766650933688928174384919346639390625) (332964494807762921353569063022977495366205901875033512912653754156961) := rfl
  have hBridge3 : q11EdgeS003G033082F01LogY = N3.frac (-11608949105) (263268957839) := rfl
  have hInt4 : (263268957839 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (263268957839 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (69310544161633159549921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-11608949105 : Int) * (-11608949105 : Int) * (69310544161633159549921 : Int) = (134767699322480301025 : Int) * 263268957839 * 263268957839 := rfl
  have hBridge8 : (q11EdgeS003G033082F01LogY * q11EdgeS003G033082F01LogY) = N3.frac (134767699322480301025) (69310544161633159549921) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G033082F01LogY ^ 2) = (q11EdgeS003G033082F01LogY * q11EdgeS003G033082F01LogY) := pow_two q11EdgeS003G033082F01LogY
  have hBridge10 : (q11EdgeS003G033082F01LogY ^ 2) = N3.frac (134767699322480301025) (69310544161633159549921) := hBridge9.trans hBridge8
  have hInt11 : (332964494807762921353569063022977495366205901875033512912653754156961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (69310544161633159549921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (23077950321629326815767074750318571758339205143575721791992061872221050108822453409549150081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (2447695803180762832672559766650933688928174384919346639390625 : Int) * (134767699322480301025 : Int) * (23077950321629326815767074750318571758339205143575721791992061872221050108822453409549150081 : Int) = (329870332035961967451364450960902048265328690229192032426542418038885872562890625 : Int) * 332964494807762921353569063022977495366205901875033512912653754156961 * 69310544161633159549921 := rfl
  have hBridge15 : (q11EdgeS003G033082F01LogP3 * (q11EdgeS003G033082F01LogY ^ 2)) = N3.frac (329870332035961967451364450960902048265328690229192032426542418038885872562890625) (23077950321629326815767074750318571758339205143575721791992061872221050108822453409549150081) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (23077950321629326815767074750318571758339205143575721791992061872221050108822453409549150081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (23077950321629326815767074750318571758339205143575721791992061872221050108822453409549150081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (329870332035961967451364450960902048265328690229192032426542418038885872562890625 : Int) * 23077950321629326815767074750318571758339205143575721791992061872221050108822453409549150081 = (329870332035961967451364450960902048265328690229192032426542418038885872562890625 : Int) * 23077950321629326815767074750318571758339205143575721791992061872221050108822453409549150081 := rfl
  have hBridge19 : (q11EdgeS003G033082F01LogP3 * (q11EdgeS003G033082F01LogY ^ 2)) = q11EdgeS003G033082F01LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G033082F01LogY ^ 2) 3 q11EdgeS003G033082F01LogP3 q11EdgeS003G033082F01LogP4 q11EdgeS003G033082F01LogP3_exact hBridge19
theorem q11EdgeS003G033082F01LogP5_exact : (q11EdgeS003G033082F01LogY ^ 2) ^ (5 : Nat) = q11EdgeS003G033082F01LogP5 := by
  have hBridge1 : q11EdgeS003G033082F01LogP5 = N3.frac (44455865723229263579106997855566368201960832091014267934937331064439701738019308659622631994150390625) (1599545294927265634375667367329808713810099368467321003418471152750421838198352777450445398461256358789814040693601) := rfl
  have hBridge2 : q11EdgeS003G033082F01LogP4 = N3.frac (329870332035961967451364450960902048265328690229192032426542418038885872562890625) (23077950321629326815767074750318571758339205143575721791992061872221050108822453409549150081) := rfl
  have hBridge3 : q11EdgeS003G033082F01LogY = N3.frac (-11608949105) (263268957839) := rfl
  have hInt4 : (263268957839 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (263268957839 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (69310544161633159549921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-11608949105 : Int) * (-11608949105 : Int) * (69310544161633159549921 : Int) = (134767699322480301025 : Int) * 263268957839 * 263268957839 := rfl
  have hBridge8 : (q11EdgeS003G033082F01LogY * q11EdgeS003G033082F01LogY) = N3.frac (134767699322480301025) (69310544161633159549921) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G033082F01LogY ^ 2) = (q11EdgeS003G033082F01LogY * q11EdgeS003G033082F01LogY) := pow_two q11EdgeS003G033082F01LogY
  have hBridge10 : (q11EdgeS003G033082F01LogY ^ 2) = N3.frac (134767699322480301025) (69310544161633159549921) := hBridge9.trans hBridge8
  have hInt11 : (23077950321629326815767074750318571758339205143575721791992061872221050108822453409549150081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (69310544161633159549921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1599545294927265634375667367329808713810099368467321003418471152750421838198352777450445398461256358789814040693601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (329870332035961967451364450960902048265328690229192032426542418038885872562890625 : Int) * (134767699322480301025 : Int) * (1599545294927265634375667367329808713810099368467321003418471152750421838198352777450445398461256358789814040693601 : Int) = (44455865723229263579106997855566368201960832091014267934937331064439701738019308659622631994150390625 : Int) * 23077950321629326815767074750318571758339205143575721791992061872221050108822453409549150081 * 69310544161633159549921 := rfl
  have hBridge15 : (q11EdgeS003G033082F01LogP4 * (q11EdgeS003G033082F01LogY ^ 2)) = N3.frac (44455865723229263579106997855566368201960832091014267934937331064439701738019308659622631994150390625) (1599545294927265634375667367329808713810099368467321003418471152750421838198352777450445398461256358789814040693601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1599545294927265634375667367329808713810099368467321003418471152750421838198352777450445398461256358789814040693601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1599545294927265634375667367329808713810099368467321003418471152750421838198352777450445398461256358789814040693601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (44455865723229263579106997855566368201960832091014267934937331064439701738019308659622631994150390625 : Int) * 1599545294927265634375667367329808713810099368467321003418471152750421838198352777450445398461256358789814040693601 = (44455865723229263579106997855566368201960832091014267934937331064439701738019308659622631994150390625 : Int) * 1599545294927265634375667367329808713810099368467321003418471152750421838198352777450445398461256358789814040693601 := rfl
  have hBridge19 : (q11EdgeS003G033082F01LogP4 * (q11EdgeS003G033082F01LogY ^ 2)) = q11EdgeS003G033082F01LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G033082F01LogY ^ 2) 4 q11EdgeS003G033082F01LogP4 q11EdgeS003G033082F01LogP5 q11EdgeS003G033082F01LogP4_exact hBridge19
theorem q11EdgeS003G033082F01LogP6_exact : (q11EdgeS003G033082F01LogY ^ 2) ^ (6 : Nat) = q11EdgeS003G033082F01LogP6 := by
  have hBridge1 : q11EdgeS003G033082F01LogP6 = N3.frac (5991214744908719662774706829872107353512100518665668593730747137984354963649761735065798665992925232858835882871337890625) (110865354802588781413386773440651823606350051510755489706001832101933758725319105991252659309262254589814181166559241130858607787824755521) := rfl
  have hBridge2 : q11EdgeS003G033082F01LogP5 = N3.frac (44455865723229263579106997855566368201960832091014267934937331064439701738019308659622631994150390625) (1599545294927265634375667367329808713810099368467321003418471152750421838198352777450445398461256358789814040693601) := rfl
  have hBridge3 : q11EdgeS003G033082F01LogY = N3.frac (-11608949105) (263268957839) := rfl
  have hInt4 : (263268957839 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (263268957839 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (69310544161633159549921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-11608949105 : Int) * (-11608949105 : Int) * (69310544161633159549921 : Int) = (134767699322480301025 : Int) * 263268957839 * 263268957839 := rfl
  have hBridge8 : (q11EdgeS003G033082F01LogY * q11EdgeS003G033082F01LogY) = N3.frac (134767699322480301025) (69310544161633159549921) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G033082F01LogY ^ 2) = (q11EdgeS003G033082F01LogY * q11EdgeS003G033082F01LogY) := pow_two q11EdgeS003G033082F01LogY
  have hBridge10 : (q11EdgeS003G033082F01LogY ^ 2) = N3.frac (134767699322480301025) (69310544161633159549921) := hBridge9.trans hBridge8
  have hInt11 : (1599545294927265634375667367329808713810099368467321003418471152750421838198352777450445398461256358789814040693601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (69310544161633159549921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (110865354802588781413386773440651823606350051510755489706001832101933758725319105991252659309262254589814181166559241130858607787824755521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (44455865723229263579106997855566368201960832091014267934937331064439701738019308659622631994150390625 : Int) * (134767699322480301025 : Int) * (110865354802588781413386773440651823606350051510755489706001832101933758725319105991252659309262254589814181166559241130858607787824755521 : Int) = (5991214744908719662774706829872107353512100518665668593730747137984354963649761735065798665992925232858835882871337890625 : Int) * 1599545294927265634375667367329808713810099368467321003418471152750421838198352777450445398461256358789814040693601 * 69310544161633159549921 := rfl
  have hBridge15 : (q11EdgeS003G033082F01LogP5 * (q11EdgeS003G033082F01LogY ^ 2)) = N3.frac (5991214744908719662774706829872107353512100518665668593730747137984354963649761735065798665992925232858835882871337890625) (110865354802588781413386773440651823606350051510755489706001832101933758725319105991252659309262254589814181166559241130858607787824755521) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (110865354802588781413386773440651823606350051510755489706001832101933758725319105991252659309262254589814181166559241130858607787824755521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (110865354802588781413386773440651823606350051510755489706001832101933758725319105991252659309262254589814181166559241130858607787824755521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (5991214744908719662774706829872107353512100518665668593730747137984354963649761735065798665992925232858835882871337890625 : Int) * 110865354802588781413386773440651823606350051510755489706001832101933758725319105991252659309262254589814181166559241130858607787824755521 = (5991214744908719662774706829872107353512100518665668593730747137984354963649761735065798665992925232858835882871337890625 : Int) * 110865354802588781413386773440651823606350051510755489706001832101933758725319105991252659309262254589814181166559241130858607787824755521 := rfl
  have hBridge19 : (q11EdgeS003G033082F01LogP5 * (q11EdgeS003G033082F01LogY ^ 2)) = q11EdgeS003G033082F01LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G033082F01LogY ^ 2) 5 q11EdgeS003G033082F01LogP5 q11EdgeS003G033082F01LogP6 q11EdgeS003G033082F01LogP5_exact hBridge19
def q11EdgeS003G033082F01LogPositive : QI := ⟨((46116622119 : Rat) / 17179869184), ((1475731907809 : Rat) / 549755813888)⟩
theorem q11EdgeS003G033082F01LogPositive_exact : logPos q11EdgeS003G033082F01LogArgument q11EdgeS003G033082F01LogK = q11EdgeS003G033082F01LogPositive := by
  refine q11LogPos082_exact q11EdgeS003G033082F01LogArgument q11EdgeS003G033082F01LogK q11EdgeS003G033082F01LogDown q11EdgeS003G033082F01LogUp q11EdgeS003G033082F01LogY q11EdgeS003G033082F01LogH0 q11EdgeS003G033082F01LogP6 q11EdgeS003G033082F01LogPositive
    q11EdgeS003G033082F01LogDown_exact q11EdgeS003G033082F01LogUp_exact q11EdgeS003G033082F01LogY_exact q11EdgeS003G033082F01LogH0_exact q11EdgeS003G033082F01LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G033082F01LogDown = N3.frac (125830004367) (137438953472) := rfl
  have hBridge5 : q11EdgeS003G033082F01LogUp = N3.frac (1006640034937) (1099511627776) := rfl
  have hBridge6 : q11EdgeS003G033082F01LogY = N3.frac (-11608949105) (263268957839) := rfl
  have hBridge7 : q11EdgeS003G033082F01LogH0 = N3.frac (1109204176206111013461063237690563718101611065537349115391853629466004928815850084955980403939481741881351600883830268) (1108484889384595084622337485559557438670398862347853455369000508856042333871458474773158661133650656641341130200665493) := rfl
  have hBridge8 : q11EdgeS003G033082F01LogP6 = N3.frac (5991214744908719662774706829872107353512100518665668593730747137984354963649761735065798665992925232858835882871337890625) (110865354802588781413386773440651823606350051510755489706001832101933758725319105991252659309262254589814181166559241130858607787824755521) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (137438953472 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 137438953471 rfl
  have hInt11 : (0 : Int) * 137438953472 < (125830004367 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 125830004366 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS003G033082F01LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (263268957839 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 263268957838 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-11608949105 : Int) * 1 < (0 : Int) * 263268957839 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 11608949104 rfl
  have hBridge16 : q11EdgeS003G033082F01LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS003G033082F01LogY) = N3.frac (11608949105) (263268957839) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-11608949105) (263268957839))
  have hInt18 : (263268957839 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1108484889384595084622337485559557438670398862347853455369000508856042333871458474773158661133650656641341130200665493 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (291829661608561541989524804723408398644816066308770595893691863153590955316404162840493952646852762667463903351215613286359149627 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-11608949105 : Int) * (1109204176206111013461063237690563718101611065537349115391853629466004928815850084955980403939481741881351600883830268 : Int) * (291829661608561541989524804723408398644816066308770595893691863153590955316404162840493952646852762667463903351215613286359149627 : Int) = (-12876694828630194745249453025536271942201170078327905357200800916080379546302351553563902674710785041577357683270658598670510140 : Int) * 263268957839 * 1108484889384595084622337485559557438670398862347853455369000508856042333871458474773158661133650656641341130200665493 := rfl
  have hBridge22 : (q11EdgeS003G033082F01LogY * q11EdgeS003G033082F01LogH0) = N3.frac (-12876694828630194745249453025536271942201170078327905357200800916080379546302351553563902674710785041577357683270658598670510140) (291829661608561541989524804723408398644816066308770595893691863153590955316404162840493952646852762667463903351215613286359149627) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (291829661608561541989524804723408398644816066308770595893691863153590955316404162840493952646852762667463903351215613286359149627 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (291829661608561541989524804723408398644816066308770595893691863153590955316404162840493952646852762667463903351215613286359149627 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-12876694828630194745249453025536271942201170078327905357200800916080379546302351553563902674710785041577357683270658598670510140 : Int) * (291829661608561541989524804723408398644816066308770595893691863153590955316404162840493952646852762667463903351215613286359149627 : Int) = (-25753389657260389490498906051072543884402340156655810714401601832160759092604703107127805349421570083154715366541317197341020280 : Int) * 1 * 291829661608561541989524804723408398644816066308770595893691863153590955316404162840493952646852762667463903351215613286359149627 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS003G033082F01LogY * q11EdgeS003G033082F01LogH0)) = N3.frac (-25753389657260389490498906051072543884402340156655810714401601832160759092604703107127805349421570083154715366541317197341020280) (291829661608561541989524804723408398644816066308770595893691863153590955316404162840493952646852762667463903351215613286359149627) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (263268957839 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (110865354802588781413386773440651823606350051510755489706001832101933758725319105991252659309262254589814181166559241130858607787824755521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (29187406419328522061975309287147209917698636643860565274447194840900755476226834097032268666486795365799873900383192689975849495563072618778631479119 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11608949105 : Int) * (5991214744908719662774706829872107353512100518665668593730747137984354963649761735065798665992925232858835882871337890625 : Int) * (29187406419328522061975309287147209917698636643860565274447194840900755476226834097032268666486795365799873900383192689975849495563072618778631479119 : Int) = (69551707050770884435864334669281187926018217922833849215417165598484789059264209027755350539688763318328499413801102835523681640625 : Int) * 263268957839 * 110865354802588781413386773440651823606350051510755489706001832101933758725319105991252659309262254589814181166559241130858607787824755521 := rfl
  have hBridge32 : ((-q11EdgeS003G033082F01LogY) * q11EdgeS003G033082F01LogP6) = N3.frac (69551707050770884435864334669281187926018217922833849215417165598484789059264209027755350539688763318328499413801102835523681640625) (29187406419328522061975309287147209917698636643860565274447194840900755476226834097032268666486795365799873900383192689975849495563072618778631479119) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (263268957839 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (263268957839 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (69310544161633159549921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-11608949105 : Int) * (-11608949105 : Int) * (69310544161633159549921 : Int) = (134767699322480301025 : Int) * 263268957839 * 263268957839 := rfl
  have hBridge37 : (q11EdgeS003G033082F01LogY * q11EdgeS003G033082F01LogY) = N3.frac (134767699322480301025) (69310544161633159549921) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS003G033082F01LogY ^ 2) = (q11EdgeS003G033082F01LogY * q11EdgeS003G033082F01LogY) := pow_two q11EdgeS003G033082F01LogY
  have hBridge39 : (q11EdgeS003G033082F01LogY ^ 2) = N3.frac (134767699322480301025) (69310544161633159549921) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (69310544161633159549921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (69310544161633159549921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 69310544161633159549921 - (134767699322480301025 : Int) * 1) * (69310544161633159549921 : Int) = (69175776462310679248896 : Int) * 1 * 69310544161633159549921 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS003G033082F01LogY ^ 2)) = N3.frac (69175776462310679248896) (69310544161633159549921) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (29187406419328522061975309287147209917698636643860565274447194840900755476226834097032268666486795365799873900383192689975849495563072618778631479119 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (69310544161633159549921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (29130654309531922069424987567357861840142293697549370579142057173694841020868151956974280192352600682790153284446600541950599902554281007853699334144 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (69175776462310679248896 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (69551707050770884435864334669281187926018217922833849215417165598484789059264209027755350539688763318328499413801102835523681640625 : Int) * 69310544161633159549921 * (29130654309531922069424987567357861840142293697549370579142057173694841020868151956974280192352600682790153284446600541950599902554281007853699334144 : Int) = (69551707050770884435864334669281187926018217922833849215417165598484789059264209027755350539688763318328499413801102835523681640625 : Int) * 29187406419328522061975309287147209917698636643860565274447194840900755476226834097032268666486795365799873900383192689975849495563072618778631479119 * (69175776462310679248896 : Int) := rfl
  have hBridge50 : (((-q11EdgeS003G033082F01LogY) * q11EdgeS003G033082F01LogP6) / ((1 : Rat) - (q11EdgeS003G033082F01LogY ^ 2))) = N3.frac (69551707050770884435864334669281187926018217922833849215417165598484789059264209027755350539688763318328499413801102835523681640625) (29130654309531922069424987567357861840142293697549370579142057173694841020868151956974280192352600682790153284446600541950599902554281007853699334144) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (29130654309531922069424987567357861840142293697549370579142057173694841020868151956974280192352600682790153284446600541950599902554281007853699334144 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (14565327154765961034712493783678930920071146848774685289571028586847420510434075978487140096176300341395076642223300270975299951277140503926849667072 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (69551707050770884435864334669281187926018217922833849215417165598484789059264209027755350539688763318328499413801102835523681640625 : Int) * (14565327154765961034712493783678930920071146848774685289571028586847420510434075978487140096176300341395076642223300270975299951277140503926849667072 : Int) = (69551707050770884435864334669281187926018217922833849215417165598484789059264209027755350539688763318328499413801102835523681640625 : Int) * 1 * 29130654309531922069424987567357861840142293697549370579142057173694841020868151956974280192352600682790153284446600541950599902554281007853699334144 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS003G033082F01LogY) * q11EdgeS003G033082F01LogP6) / ((1 : Rat) - (q11EdgeS003G033082F01LogY ^ 2)))) = N3.frac (69551707050770884435864334669281187926018217922833849215417165598484789059264209027755350539688763318328499413801102835523681640625) (14565327154765961034712493783678930920071146848774685289571028586847420510434075978487140096176300341395076642223300270975299951277140503926849667072) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hBridge61 : (q11EdgeS003G033082F01LogK : Rat) = (4 : Rat) := by simp only [q11EdgeS003G033082F01LogK, Int.cast_ofNat]
  have hBridge62 : (q11EdgeS003G033082F01LogK : Rat) = N3.frac (4) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (4 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS003G033082F01LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((1006640034937 : Int) * 137438953472 - (125830004367 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 137438953472 := rfl
  have hBridge71 : (q11EdgeS003G033082F01LogUp - q11EdgeS003G033082F01LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (1006640034936 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (125830004367 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 137438953472 * (1006640034936 : Int) = (1 : Int) * 1099511627776 * (125830004367 : Int) := rfl
  have hBridge77 : ((q11EdgeS003G033082F01LogUp - q11EdgeS003G033082F01LogDown) / q11EdgeS003G033082F01LogDown) = N3.frac (1) (1006640034936) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (291829661608561541989524804723408398644816066308770595893691863153590955316404162840493952646852762667463903351215613286359149627 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (14565327154765961034712493783678930920071146848774685289571028586847420510434075978487140096176300341395076642223300270975299951277140503926849667072 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (3364590572750936999018586064029833042536434922066952301890907603561754137910271551030529362216725378862262704353582362595294288745019456407102273093632 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-25753389657260389490498906051072543884402340156655810714401601832160759092604703107127805349421570083154715366541317197341020280 : Int) * 14565327154765961034712493783678930920071146848774685289571028586847420510434075978487140096176300341395076642223300270975299951277140503926849667072 - (69551707050770884435864334669281187926018217922833849215417165598484789059264209027755350539688763318328499413801102835523681640625 : Int) * 291829661608561541989524804723408398644816066308770595893691863153590955316404162840493952646852762667463903351215613286359149627) * (3364590572750936999018586064029833042536434922066952301890907603561754137910271551030529362216725378862262704353582362595294288745019456407102273093632 : Int) = (-296918454346238106479286007148829981910221031686574834367302383288656927472293896843347194920997931588688062364536673827639445492806262564130576252855 : Int) * 291829661608561541989524804723408398644816066308770595893691863153590955316404162840493952646852762667463903351215613286359149627 * 14565327154765961034712493783678930920071146848774685289571028586847420510434075978487140096176300341395076642223300270975299951277140503926849667072 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS003G033082F01LogY * q11EdgeS003G033082F01LogH0)) - ((2 : Rat) * (((-q11EdgeS003G033082F01LogY) * q11EdgeS003G033082F01LogP6) / ((1 : Rat) - (q11EdgeS003G033082F01LogY ^ 2))))) = N3.frac (-296918454346238106479286007148829981910221031686574834367302383288656927472293896843347194920997931588688062364536673827639445492806262564130576252855) (3364590572750936999018586064029833042536434922066952301890907603561754137910271551030529362216725378862262704353582362595294288745019456407102273093632) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (4 : Int) * (693147180559945309417 : Int) * (250000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS003G033082F01LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (250000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (3364590572750936999018586064029833042536434922066952301890907603561754137910271551030529362216725378862262704353582362595294288745019456407102273093632 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (1604361807227581500539105445876041909473626576455570364900068094044568127589355254664673501118052186423426963974753552720687050220975616649199616000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-296918454346238106479286007148829981910221031686574834367302383288656927472293896843347194920997931588688062364536673827639445492806262564130576252855 : Int) * 250000000000000000000 + (693147180559945309417 : Int) * 3364590572750936999018586064029833042536434922066952301890907603561754137910271551030529362216725378862262704353582362595294288745019456407102273093632) * (1604361807227581500539105445876041909473626576455570364900068094044568127589355254664673501118052186423426963974753552720687050220975616649199616000000000000000000000 : Int) = (4306653701122901927810895658253681779450271019906041384870967035483757509103978608016296035808095037909288306484740086532138300202046122116443803098272652018619163613 : Int) * 3364590572750936999018586064029833042536434922066952301890907603561754137910271551030529362216725378862262704353582362595294288745019456407102273093632 * 250000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS003G033082F01LogY * q11EdgeS003G033082F01LogH0)) - ((2 : Rat) * (((-q11EdgeS003G033082F01LogY) * q11EdgeS003G033082F01LogP6) / ((1 : Rat) - (q11EdgeS003G033082F01LogY ^ 2))))) + ((q11EdgeS003G033082F01LogK : Rat) * L2.lo)) = N3.frac (4306653701122901927810895658253681779450271019906041384870967035483757509103978608016296035808095037909288306484740086532138300202046122116443803098272652018619163613) (1604361807227581500539105445876041909473626576455570364900068094044568127589355254664673501118052186423426963974753552720687050220975616649199616000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (291829661608561541989524804723408398644816066308770595893691863153590955316404162840493952646852762667463903351215613286359149627 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (14565327154765961034712493783678930920071146848774685289571028586847420510434075978487140096176300341395076642223300270975299951277140503926849667072 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (3364590572750936999018586064029833042536434922066952301890907603561754137910271551030529362216725378862262704353582362595294288745019456407102273093632 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-25753389657260389490498906051072543884402340156655810714401601832160759092604703107127805349421570083154715366541317197341020280 : Int) * 14565327154765961034712493783678930920071146848774685289571028586847420510434075978487140096176300341395076642223300270975299951277140503926849667072 + (69551707050770884435864334669281187926018217922833849215417165598484789059264209027755350539688763318328499413801102835523681640625 : Int) * 291829661608561541989524804723408398644816066308770595893691863153590955316404162840493952646852762667463903351215613286359149627) * (3364590572750936999018586064029833042536434922066952301890907603561754137910271551030529362216725378862262704353582362595294288745019456407102273093632 : Int) = (-296918454346238074346397349692681372540898414478666012546885702939418589949563390343374649540933360765716113028328020759872716316696752552189658284105 : Int) * 291829661608561541989524804723408398644816066308770595893691863153590955316404162840493952646852762667463903351215613286359149627 * 14565327154765961034712493783678930920071146848774685289571028586847420510434075978487140096176300341395076642223300270975299951277140503926849667072 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS003G033082F01LogY * q11EdgeS003G033082F01LogH0)) + ((2 : Rat) * (((-q11EdgeS003G033082F01LogY) * q11EdgeS003G033082F01LogP6) / ((1 : Rat) - (q11EdgeS003G033082F01LogY ^ 2))))) = N3.frac (-296918454346238074346397349692681372540898414478666012546885702939418589949563390343374649540933360765716113028328020759872716316696752552189658284105) (3364590572750936999018586064029833042536434922066952301890907603561754137910271551030529362216725378862262704353582362595294288745019456407102273093632) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (3364590572750936999018586064029833042536434922066952301890907603561754137910271551030529362216725378862262704353582362595294288745019456407102273093632 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (1006640034936 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (3364590572750936999018586064029833042536434922066952301890907603561754137910271551030529362216725378862262704353582362595294288745019456407102273093632 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-296918454346238074346397349692681372540898414478666012546885702939418589949563390343374649540933360765716113028328020759872716316696752552189658284105 : Int) * 1006640034936 + (1 : Int) * 3364590572750936999018586064029833042536434922066952301890907603561754137910271551030529362216725378862262704353582362595294288745019456407102273093632) * (3364590572750936999018586064029833042536434922066952301890907603561754137910271551030529362216725378862262704353582362595294288745019456407102273093632 : Int) = (-296918454342895677406099966822152466378584213417782770614268270546539020763040775468587040976351547456105432353704001591462114020938097537367430021193 : Int) * 3364590572750936999018586064029833042536434922066952301890907603561754137910271551030529362216725378862262704353582362595294288745019456407102273093632 * 1006640034936 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS003G033082F01LogY * q11EdgeS003G033082F01LogH0)) + ((2 : Rat) * (((-q11EdgeS003G033082F01LogY) * q11EdgeS003G033082F01LogP6) / ((1 : Rat) - (q11EdgeS003G033082F01LogY ^ 2))))) + ((q11EdgeS003G033082F01LogUp - q11EdgeS003G033082F01LogDown) / q11EdgeS003G033082F01LogDown)) = N3.frac (-296918454342895677406099966822152466378584213417782770614268270546539020763040775468587040976351547456105432353704001591462114020938097537367430021193) (3364590572750936999018586064029833042536434922066952301890907603561754137910271551030529362216725378862262704353582362595294288745019456407102273093632) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (125000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (4 : Int) * (693147180559945309418 : Int) * (125000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS003G033082F01LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (125000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (3364590572750936999018586064029833042536434922066952301890907603561754137910271551030529362216725378862262704353582362595294288745019456407102273093632 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (125000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (1604361807227581500539105445876041909473626576455570364900068094044568127589355254664673501118052186423426963974753552720687050220975616649199616000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-296918454342895677406099966822152466378584213417782770614268270546539020763040775468587040976351547456105432353704001591462114020938097537367430021193 : Int) * 125000000000000000000 + (346573590279972654709 : Int) * 3364590572750936999018586064029833042536434922066952301890907603561754137910271551030529362216725378862262704353582362595294288745019456407102273093632) * (1604361807227581500539105445876041909473626576455570364900068094044568127589355254664673501118052186423426963974753552720687050220975616649199616000000000000000000000 : Int) = (4306653701124495722198066641862729317982390371543362568992661529936417934250470970891761033336308286322710293760674102641426698128988229544586504908461936260118305827 : Int) * 3364590572750936999018586064029833042536434922066952301890907603561754137910271551030529362216725378862262704353582362595294288745019456407102273093632 * 125000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS003G033082F01LogY * q11EdgeS003G033082F01LogH0)) + ((2 : Rat) * (((-q11EdgeS003G033082F01LogY) * q11EdgeS003G033082F01LogP6) / ((1 : Rat) - (q11EdgeS003G033082F01LogY ^ 2))))) + ((q11EdgeS003G033082F01LogUp - q11EdgeS003G033082F01LogDown) / q11EdgeS003G033082F01LogDown)) + ((q11EdgeS003G033082F01LogK : Rat) * L2.hi)) = N3.frac (4306653701124495722198066641862729317982390371543362568992661529936417934250470970891761033336308286322710293760674102641426698128988229544586504908461936260118305827) (1604361807227581500539105445876041909473626576455570364900068094044568127589355254664673501118052186423426963974753552720687050220975616649199616000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (1604361807227581500539105445876041909473626576455570364900068094044568127589355254664673501118052186423426963974753552720687050220975616649199616000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (2951463815616 : Int) * 1604361807227581500539105445876041909473626576455570364900068094044568127589355254664673501118052186423426963974753552720687050220975616649199616000000000000000000000 ≤ (4306653701122901927810895658253681779450271019906041384870967035483757509103978608016296035808095037909288306484740086532138300202046122116443803098272652018619163613 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 677755623403409210329036973923362074550403370369849520981598630039478619943662452922610490250914389094254840979658250864971940534404969207792258856368843957299314688 rfl
  have hInt115 : (4306653701122901927810895658253681779450271019906041384870967035483757509103978608016296035808095037909288306484740086532138300202046122116443803098272652018619163613 : Int) * 1099511627776 < ((2951463815616 : Int)+1) * 1604361807227581500539105445876041909473626576455570364900068094044568127589355254664673501118052186423426963974753552720687050220975616649199616000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 926606183824172290210068471952679834923223206085720843918469464005089507645692801742063010867137797329172122995095301855715109686570647441407357143631156042700685311 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS003G033082F01LogY * q11EdgeS003G033082F01LogH0)) - ((2 : Rat) * (((-q11EdgeS003G033082F01LogY) * q11EdgeS003G033082F01LogP6) / ((1 : Rat) - (q11EdgeS003G033082F01LogY ^ 2))))) + ((q11EdgeS003G033082F01LogK : Rat) * L2.lo))) = N3.frac (2951463815616) 1099511627776 := root129_rdn_cert (2951463815616 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (1604361807227581500539105445876041909473626576455570364900068094044568127589355254664673501118052186423426963974753552720687050220975616649199616000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((2951463815618 : Int)-1) * 1604361807227581500539105445876041909473626576455570364900068094044568127589355254664673501118052186423426963974753552720687050220975616649199616000000000000000000000 < (4306653701124495722198066641862729317982390371543362568992661529936417934250470970891761033336308286322710293760674102641426698128988229544586504908461936260118305827 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 825789277154448269408805820463950142937522739686397627103596762590931654309298603415502237023120838821798000097597415827625354746472372294394341899436190180155850751 rfl
  have hInt119 : (4306653701124495722198066641862729317982390371543362568992661529936417934250470970891761033336308286322710293760674102641426698128988229544586504908461936260118305827 : Int) * 1099511627776 ≤ (2951463815618 : Int) * 1604361807227581500539105445876041909473626576455570364900068094044568127589355254664673501118052186423426963974753552720687050220975616649199616000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 778572530073133231130299625412091766536103836769172737796471331453636473280056651249171264094931347601628963877156136893061695474503244354805274100563809819844149248 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS003G033082F01LogY * q11EdgeS003G033082F01LogH0)) + ((2 : Rat) * (((-q11EdgeS003G033082F01LogY) * q11EdgeS003G033082F01LogP6) / ((1 : Rat) - (q11EdgeS003G033082F01LogY ^ 2))))) + ((q11EdgeS003G033082F01LogUp - q11EdgeS003G033082F01LogDown) / q11EdgeS003G033082F01LogDown)) + ((q11EdgeS003G033082F01LogK : Rat) * L2.hi))) = N3.frac (2951463815618) 1099511627776 := root129_rup_cert (2951463815618 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS003G033082F01LogPositive.lo = N3.frac (46116622119) (17179869184) := rfl
  have hBridge122 : q11EdgeS003G033082F01LogPositive.hi = N3.frac (1475731907809) (549755813888) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (17179869184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (2951463815616 : Int) * 17179869184 = (46116622119 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS003G033082F01LogY * q11EdgeS003G033082F01LogH0)) - ((2 : Rat) * (((-q11EdgeS003G033082F01LogY) * q11EdgeS003G033082F01LogP6) / ((1 : Rat) - (q11EdgeS003G033082F01LogY ^ 2))))) + ((q11EdgeS003G033082F01LogK : Rat) * L2.lo))) = q11EdgeS003G033082F01LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (2951463815618 : Int) * 549755813888 = (1475731907809 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS003G033082F01LogY * q11EdgeS003G033082F01LogH0)) + ((2 : Rat) * (((-q11EdgeS003G033082F01LogY) * q11EdgeS003G033082F01LogP6) / ((1 : Rat) - (q11EdgeS003G033082F01LogY ^ 2))))) + ((q11EdgeS003G033082F01LogUp - q11EdgeS003G033082F01LogDown) / q11EdgeS003G033082F01LogDown)) + ((q11EdgeS003G033082F01LogK : Rat) * L2.hi))) = q11EdgeS003G033082F01LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS003G033082F01LogValue : QI := ⟨((46116622119 : Rat) / 17179869184), ((1475731907809 : Rat) / 549755813888)⟩
theorem q11EdgeS003G033082F01LogValue_exact : logI q11EdgeS003G033082F01LogArgument = q11EdgeS003G033082F01LogValue := by
  refine q11LogI082_exact q11EdgeS003G033082F01LogArgument q11EdgeS003G033082F01LogK q11EdgeS003G033082F01LogPositive q11EdgeS003G033082F01LogValue q11EdgeS003G033082F01LogK_exact q11EdgeS003G033082F01LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G033082F01LogArgument = N3.frac (24921580176958349699420134420401298240765721) (1701301249461360788202647913398418025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (1701301249461360788202647913398418025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1701301249461360788202647913398418024999999 rfl
  have hInt7 : (0 : Int) * 1701301249461360788202647913398418025000000 < (24921580176958349699420134420401298240765721 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 24921580176958349699420134420401298240765720 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS003G033082F01LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS003G033082F01LogPositive.lo = N3.frac (46116622119) (17179869184) := rfl
  have hBridge10 : q11EdgeS003G033082F01LogPositive.hi = N3.frac (1475731907809) (549755813888) := rfl
  have hBridge11 : q11EdgeS003G033082F01LogValue.lo = N3.frac (46116622119) (17179869184) := rfl
  have hBridge12 : q11EdgeS003G033082F01LogValue.hi = N3.frac (1475731907809) (549755813888) := rfl
  have hInt13 : (17179869184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (17179869184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (46116622119 : Int) * 17179869184 = (46116622119 : Int) * 17179869184 := rfl
  have hBridge16 : q11EdgeS003G033082F01LogPositive.lo = q11EdgeS003G033082F01LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1475731907809 : Int) * 549755813888 = (1475731907809 : Int) * 549755813888 := rfl
  have hBridge20 : q11EdgeS003G033082F01LogPositive.hi = q11EdgeS003G033082F01LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS003G033082F01AtanMagnitude : Rat := ((4956347311289742621061 : Rat) / 596826194825000000000)
def q11EdgeS003G033082F01AtanReduced : Rat := ((596826194825000000000 : Rat) / 4956347311289742621061)
def q11EdgeS003G033082F01AtanRatio : Rat := ((596826194825000000000 : Rat) / 4956347311289742621061)
def q11EdgeS003G033082F01AtanDown : Rat := ((132399386031 : Rat) / 1099511627776)
def q11EdgeS003G033082F01AtanUp : Rat := ((8274961627 : Rat) / 68719476736)
def q11EdgeS003G033082F01AtanIndex : Nat := 0
theorem q11EdgeS003G033082F01AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS003G033082F01AtanArgument = q11EdgeS003G033082F01AtanMagnitude := by
  have hBridge1 : q11EdgeS003G033082F01AtanArgument = N3.frac (4956347311289742621061) (596826194825000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (596826194825000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 596826194824999999999 rfl
  have hInt5 : (0 : Int) * 596826194825000000000 ≤ (4956347311289742621061 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4956347311289742621061 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS003G033082F01AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS003G033082F01AtanMagnitude = N3.frac (4956347311289742621061) (596826194825000000000) := rfl
  have hInt8 : (596826194825000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (596826194825000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (4956347311289742621061 : Int) * 596826194825000000000 = (4956347311289742621061 : Int) * 596826194825000000000 := rfl
  have hBridge11 : q11EdgeS003G033082F01AtanArgument = q11EdgeS003G033082F01AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS003G033082F01AtanReduced_exact : q11AtanPArg082 q11EdgeS003G033082F01AtanMagnitude = q11EdgeS003G033082F01AtanReduced := by
  have hBridge1 : q11EdgeS003G033082F01AtanMagnitude = N3.frac (4956347311289742621061) (596826194825000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (596826194825000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 596826194824999999999 rfl
  have hInt5 : (1 : Int) * 596826194825000000000 < (4956347311289742621061 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4359521116464742621060 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS003G033082F01AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (596826194825000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4956347311289742621061 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (4956347311289742621061 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 596826194825000000000 * (4956347311289742621061 : Int) = (596826194825000000000 : Int) * 1 * (4956347311289742621061 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS003G033082F01AtanMagnitude) = N3.frac (596826194825000000000) (4956347311289742621061) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS003G033082F01AtanReduced = N3.frac (596826194825000000000) (4956347311289742621061) := rfl
  have hInt14 : (4956347311289742621061 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (4956347311289742621061 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (596826194825000000000 : Int) * 4956347311289742621061 = (596826194825000000000 : Int) * 4956347311289742621061 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS003G033082F01AtanMagnitude) = q11EdgeS003G033082F01AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS003G033082F01AtanIndex_exact : atIdx q11EdgeS003G033082F01AtanReduced = q11EdgeS003G033082F01AtanIndex := by
  have hBridge1 : q11EdgeS003G033082F01AtanReduced = N3.frac (596826194825000000000) (4956347311289742621061) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (4956347311289742621061 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4956347311289742621060 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (596826194825000000000 : Int) * 8 < (1 : Int) * 4956347311289742621061 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 181737752689742621060 rfl
  have hBridge13 : q11EdgeS003G033082F01AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS003G033082F01AtanIndex]
theorem q11EdgeS003G033082F01AtanRatio_exact : (q11EdgeS003G033082F01AtanReduced - (q11EdgeS003G033082F01AtanIndex : Rat) / 4) / (1 + q11EdgeS003G033082F01AtanReduced * ((q11EdgeS003G033082F01AtanIndex : Rat) / 4)) = q11EdgeS003G033082F01AtanRatio := by
  have hBridge1 : q11EdgeS003G033082F01AtanReduced = N3.frac (596826194825000000000) (4956347311289742621061) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS003G033082F01AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS003G033082F01AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS003G033082F01AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS003G033082F01AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (4956347311289742621061 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (4956347311289742621061 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((596826194825000000000 : Int) * 1 - (0 : Int) * 4956347311289742621061) * (4956347311289742621061 : Int) = (596826194825000000000 : Int) * 4956347311289742621061 * 1 := rfl
  have hBridge16 : (q11EdgeS003G033082F01AtanReduced - ((q11EdgeS003G033082F01AtanIndex : Rat) / (4 : Rat))) = N3.frac (596826194825000000000) (4956347311289742621061) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (4956347311289742621061 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (596826194825000000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 4956347311289742621061 * 1 := rfl
  have hBridge22 : (q11EdgeS003G033082F01AtanReduced * ((q11EdgeS003G033082F01AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS003G033082F01AtanReduced * ((q11EdgeS003G033082F01AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (4956347311289742621061 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (4956347311289742621061 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (596826194825000000000 : Int) * 1 * (4956347311289742621061 : Int) = (596826194825000000000 : Int) * 4956347311289742621061 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS003G033082F01AtanReduced - ((q11EdgeS003G033082F01AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS003G033082F01AtanReduced * ((q11EdgeS003G033082F01AtanIndex : Rat) / (4 : Rat))))) = N3.frac (596826194825000000000) (4956347311289742621061) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS003G033082F01AtanRatio = N3.frac (596826194825000000000) (4956347311289742621061) := rfl
  have hInt35 : (4956347311289742621061 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (4956347311289742621061 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (596826194825000000000 : Int) * 4956347311289742621061 = (596826194825000000000 : Int) * 4956347311289742621061 := rfl
  have hBridge38 : ((q11EdgeS003G033082F01AtanReduced - ((q11EdgeS003G033082F01AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS003G033082F01AtanReduced * ((q11EdgeS003G033082F01AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS003G033082F01AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS003G033082F01AtanDown_exact : rdn q11EdgeS003G033082F01AtanRatio = q11EdgeS003G033082F01AtanDown := by
  have hBridge1 : q11EdgeS003G033082F01AtanRatio = N3.frac (596826194825000000000) (4956347311289742621061) := rfl
  have hInt2 : 0 < (4956347311289742621061 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (132399386031 : Int) * 4956347311289742621061 ≤ (596826194825000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 232299682710910201109 rfl
  have hInt4 : (596826194825000000000 : Int) * 1099511627776 < ((132399386031 : Int)+1) * 4956347311289742621061 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4724047628578832419951 rfl
  have hBridge5 : (rdn q11EdgeS003G033082F01AtanRatio) = N3.frac (132399386031) 1099511627776 := root129_rdn_cert (132399386031 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS003G033082F01AtanDown = N3.frac (132399386031) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (132399386031 : Int) * 1099511627776 = (132399386031 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS003G033082F01AtanRatio) = q11EdgeS003G033082F01AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS003G033082F01AtanUp_exact : rup q11EdgeS003G033082F01AtanRatio = q11EdgeS003G033082F01AtanUp := by
  have hBridge1 : q11EdgeS003G033082F01AtanRatio = N3.frac (596826194825000000000) (4956347311289742621061) := rfl
  have hInt2 : 0 < (4956347311289742621061 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((132399386032 : Int)-1) * 4956347311289742621061 < (596826194825000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 232299682710910201108 rfl
  have hInt4 : (596826194825000000000 : Int) * 1099511627776 ≤ (132399386032 : Int) * 4956347311289742621061 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4724047628578832419952 rfl
  have hBridge5 : (rup q11EdgeS003G033082F01AtanRatio) = N3.frac (132399386032) 1099511627776 := root129_rup_cert (132399386032 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS003G033082F01AtanUp = N3.frac (8274961627) (68719476736) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (132399386032 : Int) * 68719476736 = (8274961627 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS003G033082F01AtanRatio) = q11EdgeS003G033082F01AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS003G033082F01AtanH0 : Rat := ((89945672393836871473288931802461810742060789951814861262373115403657738261742803446436502162586723771714815047154815009687 : Rat) / (35 * 2 ^ 400))
def q11EdgeS003G033082F01AtanH1 : Rat := ((74115793214381813544249152588713891835436477850190405124716669561079000131320425637273555028831579 : Rat) / (105 * 2 ^ 320))
def q11EdgeS003G033082F01AtanH2 : Rat := ((12241259308949740710135444196213407381702849278230074812245060578112750807 : Rat) / (35 * 2 ^ 240))
def q11EdgeS003G033082F01AtanH3 : Rat := ((1445214530077166021399864255853774514980828633525 : Rat) / (7 * 2 ^ 160))
def q11EdgeS003G033082F01AtanH4 : Rat := ((1194583421724404463670117 : Rat) / (9 * 2 ^ 80))
def q11EdgeS003G033082F01AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS003G033082F01AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS003G033082F01AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS003G033082F01AtanP1 : Rat := ((17529597421385757932961 : Rat) / (1 * 2 ^ 80))
def q11EdgeS003G033082F01AtanP2 : Rat := ((307286785755854213774675682170004343370227521 : Rat) / (1 * 2 ^ 160))
def q11EdgeS003G033082F01AtanP3 : Rat := ((5386613647211739876735945492789304525663592278799714393849235219681 : Rat) / (1 * 2 ^ 240))
def q11EdgeS003G033082F01AtanP4 : Rat := ((94425168700164248130361202064338041974362502168151736348279789416430866073315823305805441 : Rat) / (1 * 2 ^ 320))
def q11EdgeS003G033082F01AtanP5 : Rat := ((1655235193760314384199652875045440862840624955330727720019571449000205066896968188486540087559149077711387040801 : Rat) / (1 * 2 ^ 400))
def q11EdgeS003G033082F01AtanP6 : Rat := ((29015606584327762428324717389214169098470284037190128640454104225321881989779596766283988186838314200751540152800025595612636329741761 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS003G033082F01AtanH6_exact : hsum (-q11EdgeS003G033082F01AtanDown ^ 2) 6 0 = q11EdgeS003G033082F01AtanH6 := by
  have hBridge1 : q11EdgeS003G033082F01AtanDown = N3.frac (132399386031) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (132399386031 : Int) * (132399386031 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (17529597421385757932961 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G033082F01AtanDown * q11EdgeS003G033082F01AtanDown) = N3.frac (17529597421385757932961) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G033082F01AtanDown ^ 2) = (q11EdgeS003G033082F01AtanDown * q11EdgeS003G033082F01AtanDown) := pow_two q11EdgeS003G033082F01AtanDown
  have hBridge8 : (q11EdgeS003G033082F01AtanDown ^ 2) = N3.frac (17529597421385757932961) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G033082F01AtanDown ^ 2)) = N3.frac (-17529597421385757932961) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (17529597421385757932961) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G033082F01AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS003G033082F01AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS003G033082F01AtanH5_exact : hsum (-q11EdgeS003G033082F01AtanDown ^ 2) 5 1 = q11EdgeS003G033082F01AtanH5 := by
  have hBridge1 : q11EdgeS003G033082F01AtanDown = N3.frac (132399386031) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (132399386031 : Int) * (132399386031 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (17529597421385757932961 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G033082F01AtanDown * q11EdgeS003G033082F01AtanDown) = N3.frac (17529597421385757932961) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G033082F01AtanDown ^ 2) = (q11EdgeS003G033082F01AtanDown * q11EdgeS003G033082F01AtanDown) := pow_two q11EdgeS003G033082F01AtanDown
  have hBridge8 : (q11EdgeS003G033082F01AtanDown ^ 2) = N3.frac (17529597421385757932961) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G033082F01AtanDown ^ 2)) = N3.frac (-17529597421385757932961) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (17529597421385757932961) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G033082F01AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G033082F01AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-17529597421385757932961 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS003G033082F01AtanDown ^ 2)) * q11EdgeS003G033082F01AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS003G033082F01AtanDown ^ 2)) * q11EdgeS003G033082F01AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS003G033082F01AtanDown ^ 2)) * q11EdgeS003G033082F01AtanH6)) = q11EdgeS003G033082F01AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G033082F01AtanDown ^ 2) 5 0 q11EdgeS003G033082F01AtanH6 q11EdgeS003G033082F01AtanH5 q11EdgeS003G033082F01AtanH6_exact hBridge33
private theorem root158SharedFracBridge_707e42245308f182 : q11EdgeS003G033082F01AtanH4 = N3.frac (1194583421724404463670117) (((9 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS003G033082F01AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G033082F01AtanH4_exact : hsum (-q11EdgeS003G033082F01AtanDown ^ 2) 4 2 = q11EdgeS003G033082F01AtanH4 := by
  have hBridge1 : q11EdgeS003G033082F01AtanDown = N3.frac (132399386031) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (132399386031 : Int) * (132399386031 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (17529597421385757932961 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G033082F01AtanDown * q11EdgeS003G033082F01AtanDown) = N3.frac (17529597421385757932961) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G033082F01AtanDown ^ 2) = (q11EdgeS003G033082F01AtanDown * q11EdgeS003G033082F01AtanDown) := pow_two q11EdgeS003G033082F01AtanDown
  have hBridge8 : (q11EdgeS003G033082F01AtanDown ^ 2) = N3.frac (17529597421385757932961) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G033082F01AtanDown ^ 2)) = N3.frac (-17529597421385757932961) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (17529597421385757932961) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G033082F01AtanH4 = N3.frac (1194583421724404463670117) (((9 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_707e42245308f182
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G033082F01AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt23 : (-17529597421385757932961 : Int) * (1 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (-1593599765580523448451 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS003G033082F01AtanDown ^ 2)) * q11EdgeS003G033082F01AtanH5) = N3.frac (-1593599765580523448451) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt27 : (((9 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt28 : ((1 : Int) * ((1 * 2 ^ 80 : Nat) : Int) + (-1593599765580523448451 : Int) * 9) * (((9 * 2 ^ 80 : Nat) : Int) : Int) = (1194583421724404463670117 : Int) * 9 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS003G033082F01AtanDown ^ 2)) * q11EdgeS003G033082F01AtanH5)) = N3.frac (1194583421724404463670117) (((9 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((9 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt31 : (((9 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt32 : (1194583421724404463670117 : Int) * ((9 * 2 ^ 80 : Nat) : Int) = (1194583421724404463670117 : Int) * ((9 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS003G033082F01AtanDown ^ 2)) * q11EdgeS003G033082F01AtanH5)) = q11EdgeS003G033082F01AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G033082F01AtanDown ^ 2) 4 1 q11EdgeS003G033082F01AtanH5 q11EdgeS003G033082F01AtanH4 q11EdgeS003G033082F01AtanH5_exact hBridge33
private theorem root158SharedFracBridge_c05242cda7e5647f : q11EdgeS003G033082F01AtanH3 = N3.frac (1445214530077166021399864255853774514980828633525) (((7 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS003G033082F01AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G033082F01AtanH3_exact : hsum (-q11EdgeS003G033082F01AtanDown ^ 2) 3 3 = q11EdgeS003G033082F01AtanH3 := by
  have hBridge1 : q11EdgeS003G033082F01AtanDown = N3.frac (132399386031) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (132399386031 : Int) * (132399386031 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (17529597421385757932961 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G033082F01AtanDown * q11EdgeS003G033082F01AtanDown) = N3.frac (17529597421385757932961) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G033082F01AtanDown ^ 2) = (q11EdgeS003G033082F01AtanDown * q11EdgeS003G033082F01AtanDown) := pow_two q11EdgeS003G033082F01AtanDown
  have hBridge8 : (q11EdgeS003G033082F01AtanDown ^ 2) = N3.frac (17529597421385757932961) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G033082F01AtanDown ^ 2)) = N3.frac (-17529597421385757932961) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (17529597421385757932961) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G033082F01AtanH3 = N3.frac (1445214530077166021399864255853774514980828633525) (((7 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_c05242cda7e5647f
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G033082F01AtanH4 = N3.frac (1194583421724404463670117) (((9 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_707e42245308f182
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((9 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt22 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt23 : (-17529597421385757932961 : Int) * (1194583421724404463670117 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (-2326729607676699543402939551786929239300558493 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((9 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G033082F01AtanDown ^ 2)) * q11EdgeS003G033082F01AtanH4) = N3.frac (-2326729607676699543402939551786929239300558493) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt27 : (((7 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 7 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6)
  have hInt28 : ((1 : Int) * ((1 * 2 ^ 160 : Nat) : Int) + (-2326729607676699543402939551786929239300558493 : Int) * 7) * (((7 * 2 ^ 160 : Nat) : Int) : Int) = (1445214530077166021399864255853774514980828633525 : Int) * 7 * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS003G033082F01AtanDown ^ 2)) * q11EdgeS003G033082F01AtanH4)) = N3.frac (1445214530077166021399864255853774514980828633525) (((7 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((7 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 7 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6)
  have hInt31 : (((7 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 7 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6)
  have hInt32 : (1445214530077166021399864255853774514980828633525 : Int) * ((7 * 2 ^ 160 : Nat) : Int) = (1445214530077166021399864255853774514980828633525 : Int) * ((7 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS003G033082F01AtanDown ^ 2)) * q11EdgeS003G033082F01AtanH4)) = q11EdgeS003G033082F01AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G033082F01AtanDown ^ 2) 3 2 q11EdgeS003G033082F01AtanH4 q11EdgeS003G033082F01AtanH3 q11EdgeS003G033082F01AtanH4_exact hBridge33
private theorem root158SharedFracBridge_92c0cc707ef467ec : q11EdgeS003G033082F01AtanH2 = N3.frac (12241259308949740710135444196213407381702849278230074812245060578112750807) (((35 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS003G033082F01AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G033082F01AtanH2_exact : hsum (-q11EdgeS003G033082F01AtanDown ^ 2) 2 4 = q11EdgeS003G033082F01AtanH2 := by
  have hBridge1 : q11EdgeS003G033082F01AtanDown = N3.frac (132399386031) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (132399386031 : Int) * (132399386031 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (17529597421385757932961 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G033082F01AtanDown * q11EdgeS003G033082F01AtanDown) = N3.frac (17529597421385757932961) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G033082F01AtanDown ^ 2) = (q11EdgeS003G033082F01AtanDown * q11EdgeS003G033082F01AtanDown) := pow_two q11EdgeS003G033082F01AtanDown
  have hBridge8 : (q11EdgeS003G033082F01AtanDown ^ 2) = N3.frac (17529597421385757932961) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G033082F01AtanDown ^ 2)) = N3.frac (-17529597421385757932961) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (17529597421385757932961) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G033082F01AtanH2 = N3.frac (12241259308949740710135444196213407381702849278230074812245060578112750807) (((35 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_92c0cc707ef467ec
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G033082F01AtanH3 = N3.frac (1445214530077166021399864255853774514980828633525) (((7 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_c05242cda7e5647f
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((7 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 7 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6)
  have hInt22 : (((7 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 7 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6)
  have hInt23 : (-17529597421385757932961 : Int) * (1445214530077166021399864255853774514980828633525 : Int) * (((7 * 2 ^ 240 : Nat) : Int) : Int) = (-25334028899789919389527661797404445817907599979851578921236566187117525 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((7 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G033082F01AtanDown ^ 2)) * q11EdgeS003G033082F01AtanH3) = N3.frac (-25334028899789919389527661797404445817907599979851578921236566187117525) (((7 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((7 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 7 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6)
  have hInt27 : (((35 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 35 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 34)
  have hInt28 : ((1 : Int) * ((7 * 2 ^ 240 : Nat) : Int) + (-25334028899789919389527661797404445817907599979851578921236566187117525 : Int) * 5) * (((35 * 2 ^ 240 : Nat) : Int) : Int) = (12241259308949740710135444196213407381702849278230074812245060578112750807 : Int) * 5 * ((7 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS003G033082F01AtanDown ^ 2)) * q11EdgeS003G033082F01AtanH3)) = N3.frac (12241259308949740710135444196213407381702849278230074812245060578112750807) (((35 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((35 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 35 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 34)
  have hInt31 : (((35 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 35 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 34)
  have hInt32 : (12241259308949740710135444196213407381702849278230074812245060578112750807 : Int) * ((35 * 2 ^ 240 : Nat) : Int) = (12241259308949740710135444196213407381702849278230074812245060578112750807 : Int) * ((35 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS003G033082F01AtanDown ^ 2)) * q11EdgeS003G033082F01AtanH3)) = q11EdgeS003G033082F01AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G033082F01AtanDown ^ 2) 2 3 q11EdgeS003G033082F01AtanH3 q11EdgeS003G033082F01AtanH2 q11EdgeS003G033082F01AtanH3_exact hBridge33
private theorem root158SharedFracBridge_d903feb597f40568 : q11EdgeS003G033082F01AtanH1 = N3.frac (74115793214381813544249152588713891835436477850190405124716669561079000131320425637273555028831579) (((105 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS003G033082F01AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G033082F01AtanH1_exact : hsum (-q11EdgeS003G033082F01AtanDown ^ 2) 1 5 = q11EdgeS003G033082F01AtanH1 := by
  have hBridge1 : q11EdgeS003G033082F01AtanDown = N3.frac (132399386031) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (132399386031 : Int) * (132399386031 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (17529597421385757932961 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G033082F01AtanDown * q11EdgeS003G033082F01AtanDown) = N3.frac (17529597421385757932961) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G033082F01AtanDown ^ 2) = (q11EdgeS003G033082F01AtanDown * q11EdgeS003G033082F01AtanDown) := pow_two q11EdgeS003G033082F01AtanDown
  have hBridge8 : (q11EdgeS003G033082F01AtanDown ^ 2) = N3.frac (17529597421385757932961) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G033082F01AtanDown ^ 2)) = N3.frac (-17529597421385757932961) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (17529597421385757932961) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G033082F01AtanH1 = N3.frac (74115793214381813544249152588713891835436477850190405124716669561079000131320425637273555028831579) (((105 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_d903feb597f40568
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G033082F01AtanH2 = N3.frac (12241259308949740710135444196213407381702849278230074812245060578112750807) (((35 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_92c0cc707ef467ec
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((35 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 35 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 34)
  have hInt22 : (((35 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 35 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 34)
  have hInt23 : (-17529597421385757932961 : Int) * (12241259308949740710135444196213407381702849278230074812245060578112750807 : Int) * (((35 * 2 ^ 320 : Nat) : Int) : Int) = (-214584347616679779858869042406810725219393477430813941143262237566230090333997871176706004649527 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((35 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G033082F01AtanDown ^ 2)) * q11EdgeS003G033082F01AtanH2) = N3.frac (-214584347616679779858869042406810725219393477430813941143262237566230090333997871176706004649527) (((35 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((35 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 35 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 34)
  have hInt27 : (((105 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 105 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 104)
  have hInt28 : ((1 : Int) * ((35 * 2 ^ 320 : Nat) : Int) + (-214584347616679779858869042406810725219393477430813941143262237566230090333997871176706004649527 : Int) * 3) * (((105 * 2 ^ 320 : Nat) : Int) : Int) = (74115793214381813544249152588713891835436477850190405124716669561079000131320425637273555028831579 : Int) * 3 * ((35 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS003G033082F01AtanDown ^ 2)) * q11EdgeS003G033082F01AtanH2)) = N3.frac (74115793214381813544249152588713891835436477850190405124716669561079000131320425637273555028831579) (((105 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((105 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 105 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 104)
  have hInt31 : (((105 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 105 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 104)
  have hInt32 : (74115793214381813544249152588713891835436477850190405124716669561079000131320425637273555028831579 : Int) * ((105 * 2 ^ 320 : Nat) : Int) = (74115793214381813544249152588713891835436477850190405124716669561079000131320425637273555028831579 : Int) * ((105 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS003G033082F01AtanDown ^ 2)) * q11EdgeS003G033082F01AtanH2)) = q11EdgeS003G033082F01AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G033082F01AtanDown ^ 2) 1 4 q11EdgeS003G033082F01AtanH2 q11EdgeS003G033082F01AtanH1 q11EdgeS003G033082F01AtanH2_exact hBridge33
private theorem root158SharedFracBridge_727160589c45ca67 : q11EdgeS003G033082F01AtanH0 = N3.frac (89945672393836871473288931802461810742060789951814861262373115403657738261742803446436502162586723771714815047154815009687) (((35 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS003G033082F01AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G033082F01AtanH0_exact : hsum (-q11EdgeS003G033082F01AtanDown ^ 2) 0 6 = q11EdgeS003G033082F01AtanH0 := by
  have hBridge1 : q11EdgeS003G033082F01AtanDown = N3.frac (132399386031) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (132399386031 : Int) * (132399386031 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (17529597421385757932961 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G033082F01AtanDown * q11EdgeS003G033082F01AtanDown) = N3.frac (17529597421385757932961) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G033082F01AtanDown ^ 2) = (q11EdgeS003G033082F01AtanDown * q11EdgeS003G033082F01AtanDown) := pow_two q11EdgeS003G033082F01AtanDown
  have hBridge8 : (q11EdgeS003G033082F01AtanDown ^ 2) = N3.frac (17529597421385757932961) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G033082F01AtanDown ^ 2)) = N3.frac (-17529597421385757932961) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (17529597421385757932961) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G033082F01AtanH0 = N3.frac (89945672393836871473288931802461810742060789951814861262373115403657738261742803446436502162586723771714815047154815009687) (((35 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_727160589c45ca67
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G033082F01AtanH1 = N3.frac (74115793214381813544249152588713891835436477850190405124716669561079000131320425637273555028831579) (((105 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_d903feb597f40568
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((105 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 105 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 104)
  have hInt22 : (((35 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 35 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 34)
  have hInt23 : (-17529597421385757932961 : Int) * (74115793214381813544249152588713891835436477850190405124716669561079000131320425637273555028831579 : Int) * (((35 * 2 ^ 400 : Nat) : Int) : Int) = (-433073339204929164668239217643604859478912797207961686699962075264928508846638365601085202218100328541795971891347258473 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((105 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G033082F01AtanDown ^ 2)) * q11EdgeS003G033082F01AtanH1) = N3.frac (-433073339204929164668239217643604859478912797207961686699962075264928508846638365601085202218100328541795971891347258473) (((35 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((35 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 35 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 34)
  have hInt27 : (((35 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 35 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 34)
  have hInt28 : ((1 : Int) * ((35 * 2 ^ 400 : Nat) : Int) + (-433073339204929164668239217643604859478912797207961686699962075264928508846638365601085202218100328541795971891347258473 : Int) * 1) * (((35 * 2 ^ 400 : Nat) : Int) : Int) = (89945672393836871473288931802461810742060789951814861262373115403657738261742803446436502162586723771714815047154815009687 : Int) * 1 * ((35 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS003G033082F01AtanDown ^ 2)) * q11EdgeS003G033082F01AtanH1)) = N3.frac (89945672393836871473288931802461810742060789951814861262373115403657738261742803446436502162586723771714815047154815009687) (((35 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((35 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 35 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 34)
  have hInt31 : (((35 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 35 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 34)
  have hInt32 : (89945672393836871473288931802461810742060789951814861262373115403657738261742803446436502162586723771714815047154815009687 : Int) * ((35 * 2 ^ 400 : Nat) : Int) = (89945672393836871473288931802461810742060789951814861262373115403657738261742803446436502162586723771714815047154815009687 : Int) * ((35 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS003G033082F01AtanDown ^ 2)) * q11EdgeS003G033082F01AtanH1)) = q11EdgeS003G033082F01AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G033082F01AtanDown ^ 2) 0 5 q11EdgeS003G033082F01AtanH1 q11EdgeS003G033082F01AtanH0 q11EdgeS003G033082F01AtanH1_exact hBridge33
theorem q11EdgeS003G033082F01AtanP0_exact : (q11EdgeS003G033082F01AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS003G033082F01AtanP0 := by
  have hBridge1 : q11EdgeS003G033082F01AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS003G033082F01AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_1af17a4debbc12ff : q11EdgeS003G033082F01AtanP1 = N3.frac (17529597421385757932961) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS003G033082F01AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G033082F01AtanP1_exact : (q11EdgeS003G033082F01AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS003G033082F01AtanP1 := by
  have hBridge1 : q11EdgeS003G033082F01AtanP1 = N3.frac (17529597421385757932961) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_1af17a4debbc12ff
  have hBridge2 : q11EdgeS003G033082F01AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS003G033082F01AtanDown = N3.frac (132399386031) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (132399386031 : Int) * (132399386031 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (17529597421385757932961 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G033082F01AtanDown * q11EdgeS003G033082F01AtanDown) = N3.frac (17529597421385757932961) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G033082F01AtanDown ^ 2) = (q11EdgeS003G033082F01AtanDown * q11EdgeS003G033082F01AtanDown) := pow_two q11EdgeS003G033082F01AtanDown
  have hBridge10 : (q11EdgeS003G033082F01AtanDown ^ 2) = N3.frac (17529597421385757932961) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (17529597421385757932961 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (17529597421385757932961 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G033082F01AtanP0 * (q11EdgeS003G033082F01AtanDown ^ 2)) = N3.frac (17529597421385757932961) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (17529597421385757932961 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (17529597421385757932961 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G033082F01AtanP0 * (q11EdgeS003G033082F01AtanDown ^ 2)) = q11EdgeS003G033082F01AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G033082F01AtanDown ^ 2) 0 q11EdgeS003G033082F01AtanP0 q11EdgeS003G033082F01AtanP1 q11EdgeS003G033082F01AtanP0_exact hBridge19
private theorem root158SharedFracBridge_15adba249efd59c1 : q11EdgeS003G033082F01AtanP2 = N3.frac (307286785755854213774675682170004343370227521) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS003G033082F01AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G033082F01AtanP2_exact : (q11EdgeS003G033082F01AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS003G033082F01AtanP2 := by
  have hBridge1 : q11EdgeS003G033082F01AtanP2 = N3.frac (307286785755854213774675682170004343370227521) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_15adba249efd59c1
  have hBridge2 : q11EdgeS003G033082F01AtanP1 = N3.frac (17529597421385757932961) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_1af17a4debbc12ff
  have hBridge3 : q11EdgeS003G033082F01AtanDown = N3.frac (132399386031) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (132399386031 : Int) * (132399386031 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (17529597421385757932961 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G033082F01AtanDown * q11EdgeS003G033082F01AtanDown) = N3.frac (17529597421385757932961) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G033082F01AtanDown ^ 2) = (q11EdgeS003G033082F01AtanDown * q11EdgeS003G033082F01AtanDown) := pow_two q11EdgeS003G033082F01AtanDown
  have hBridge10 : (q11EdgeS003G033082F01AtanDown ^ 2) = N3.frac (17529597421385757932961) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (17529597421385757932961 : Int) * (17529597421385757932961 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (307286785755854213774675682170004343370227521 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G033082F01AtanP1 * (q11EdgeS003G033082F01AtanDown ^ 2)) = N3.frac (307286785755854213774675682170004343370227521) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (307286785755854213774675682170004343370227521 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (307286785755854213774675682170004343370227521 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G033082F01AtanP1 * (q11EdgeS003G033082F01AtanDown ^ 2)) = q11EdgeS003G033082F01AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G033082F01AtanDown ^ 2) 1 q11EdgeS003G033082F01AtanP1 q11EdgeS003G033082F01AtanP2 q11EdgeS003G033082F01AtanP1_exact hBridge19
private theorem root158SharedFracBridge_c0848a2ce97f49ab : q11EdgeS003G033082F01AtanP3 = N3.frac (5386613647211739876735945492789304525663592278799714393849235219681) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS003G033082F01AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G033082F01AtanP3_exact : (q11EdgeS003G033082F01AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS003G033082F01AtanP3 := by
  have hBridge1 : q11EdgeS003G033082F01AtanP3 = N3.frac (5386613647211739876735945492789304525663592278799714393849235219681) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_c0848a2ce97f49ab
  have hBridge2 : q11EdgeS003G033082F01AtanP2 = N3.frac (307286785755854213774675682170004343370227521) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_15adba249efd59c1
  have hBridge3 : q11EdgeS003G033082F01AtanDown = N3.frac (132399386031) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (132399386031 : Int) * (132399386031 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (17529597421385757932961 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G033082F01AtanDown * q11EdgeS003G033082F01AtanDown) = N3.frac (17529597421385757932961) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G033082F01AtanDown ^ 2) = (q11EdgeS003G033082F01AtanDown * q11EdgeS003G033082F01AtanDown) := pow_two q11EdgeS003G033082F01AtanDown
  have hBridge10 : (q11EdgeS003G033082F01AtanDown ^ 2) = N3.frac (17529597421385757932961) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (307286785755854213774675682170004343370227521 : Int) * (17529597421385757932961 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (5386613647211739876735945492789304525663592278799714393849235219681 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G033082F01AtanP2 * (q11EdgeS003G033082F01AtanDown ^ 2)) = N3.frac (5386613647211739876735945492789304525663592278799714393849235219681) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (5386613647211739876735945492789304525663592278799714393849235219681 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (5386613647211739876735945492789304525663592278799714393849235219681 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G033082F01AtanP2 * (q11EdgeS003G033082F01AtanDown ^ 2)) = q11EdgeS003G033082F01AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G033082F01AtanDown ^ 2) 2 q11EdgeS003G033082F01AtanP2 q11EdgeS003G033082F01AtanP3 q11EdgeS003G033082F01AtanP2_exact hBridge19
private theorem root158SharedFracBridge_294a16c4eff99c90 : q11EdgeS003G033082F01AtanP4 = N3.frac (94425168700164248130361202064338041974362502168151736348279789416430866073315823305805441) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS003G033082F01AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G033082F01AtanP4_exact : (q11EdgeS003G033082F01AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS003G033082F01AtanP4 := by
  have hBridge1 : q11EdgeS003G033082F01AtanP4 = N3.frac (94425168700164248130361202064338041974362502168151736348279789416430866073315823305805441) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_294a16c4eff99c90
  have hBridge2 : q11EdgeS003G033082F01AtanP3 = N3.frac (5386613647211739876735945492789304525663592278799714393849235219681) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_c0848a2ce97f49ab
  have hBridge3 : q11EdgeS003G033082F01AtanDown = N3.frac (132399386031) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (132399386031 : Int) * (132399386031 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (17529597421385757932961 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G033082F01AtanDown * q11EdgeS003G033082F01AtanDown) = N3.frac (17529597421385757932961) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G033082F01AtanDown ^ 2) = (q11EdgeS003G033082F01AtanDown * q11EdgeS003G033082F01AtanDown) := pow_two q11EdgeS003G033082F01AtanDown
  have hBridge10 : (q11EdgeS003G033082F01AtanDown ^ 2) = N3.frac (17529597421385757932961) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (5386613647211739876735945492789304525663592278799714393849235219681 : Int) * (17529597421385757932961 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (94425168700164248130361202064338041974362502168151736348279789416430866073315823305805441 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G033082F01AtanP3 * (q11EdgeS003G033082F01AtanDown ^ 2)) = N3.frac (94425168700164248130361202064338041974362502168151736348279789416430866073315823305805441) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (94425168700164248130361202064338041974362502168151736348279789416430866073315823305805441 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (94425168700164248130361202064338041974362502168151736348279789416430866073315823305805441 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G033082F01AtanP3 * (q11EdgeS003G033082F01AtanDown ^ 2)) = q11EdgeS003G033082F01AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G033082F01AtanDown ^ 2) 3 q11EdgeS003G033082F01AtanP3 q11EdgeS003G033082F01AtanP4 q11EdgeS003G033082F01AtanP3_exact hBridge19
private theorem root158SharedFracBridge_f1f80841de32c927 : q11EdgeS003G033082F01AtanP5 = N3.frac (1655235193760314384199652875045440862840624955330727720019571449000205066896968188486540087559149077711387040801) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS003G033082F01AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G033082F01AtanP5_exact : (q11EdgeS003G033082F01AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS003G033082F01AtanP5 := by
  have hBridge1 : q11EdgeS003G033082F01AtanP5 = N3.frac (1655235193760314384199652875045440862840624955330727720019571449000205066896968188486540087559149077711387040801) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_f1f80841de32c927
  have hBridge2 : q11EdgeS003G033082F01AtanP4 = N3.frac (94425168700164248130361202064338041974362502168151736348279789416430866073315823305805441) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_294a16c4eff99c90
  have hBridge3 : q11EdgeS003G033082F01AtanDown = N3.frac (132399386031) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (132399386031 : Int) * (132399386031 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (17529597421385757932961 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G033082F01AtanDown * q11EdgeS003G033082F01AtanDown) = N3.frac (17529597421385757932961) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G033082F01AtanDown ^ 2) = (q11EdgeS003G033082F01AtanDown * q11EdgeS003G033082F01AtanDown) := pow_two q11EdgeS003G033082F01AtanDown
  have hBridge10 : (q11EdgeS003G033082F01AtanDown ^ 2) = N3.frac (17529597421385757932961) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (94425168700164248130361202064338041974362502168151736348279789416430866073315823305805441 : Int) * (17529597421385757932961 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (1655235193760314384199652875045440862840624955330727720019571449000205066896968188486540087559149077711387040801 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G033082F01AtanP4 * (q11EdgeS003G033082F01AtanDown ^ 2)) = N3.frac (1655235193760314384199652875045440862840624955330727720019571449000205066896968188486540087559149077711387040801) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1655235193760314384199652875045440862840624955330727720019571449000205066896968188486540087559149077711387040801 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (1655235193760314384199652875045440862840624955330727720019571449000205066896968188486540087559149077711387040801 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G033082F01AtanP4 * (q11EdgeS003G033082F01AtanDown ^ 2)) = q11EdgeS003G033082F01AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G033082F01AtanDown ^ 2) 4 q11EdgeS003G033082F01AtanP4 q11EdgeS003G033082F01AtanP5 q11EdgeS003G033082F01AtanP4_exact hBridge19
private theorem root158SharedFracBridge_f36898231b728814 : q11EdgeS003G033082F01AtanP6 = N3.frac (29015606584327762428324717389214169098470284037190128640454104225321881989779596766283988186838314200751540152800025595612636329741761) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS003G033082F01AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G033082F01AtanP6_exact : (q11EdgeS003G033082F01AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS003G033082F01AtanP6 := by
  have hBridge1 : q11EdgeS003G033082F01AtanP6 = N3.frac (29015606584327762428324717389214169098470284037190128640454104225321881989779596766283988186838314200751540152800025595612636329741761) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_f36898231b728814
  have hBridge2 : q11EdgeS003G033082F01AtanP5 = N3.frac (1655235193760314384199652875045440862840624955330727720019571449000205066896968188486540087559149077711387040801) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_f1f80841de32c927
  have hBridge3 : q11EdgeS003G033082F01AtanDown = N3.frac (132399386031) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (132399386031 : Int) * (132399386031 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (17529597421385757932961 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G033082F01AtanDown * q11EdgeS003G033082F01AtanDown) = N3.frac (17529597421385757932961) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G033082F01AtanDown ^ 2) = (q11EdgeS003G033082F01AtanDown * q11EdgeS003G033082F01AtanDown) := pow_two q11EdgeS003G033082F01AtanDown
  have hBridge10 : (q11EdgeS003G033082F01AtanDown ^ 2) = N3.frac (17529597421385757932961) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1655235193760314384199652875045440862840624955330727720019571449000205066896968188486540087559149077711387040801 : Int) * (17529597421385757932961 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (29015606584327762428324717389214169098470284037190128640454104225321881989779596766283988186838314200751540152800025595612636329741761 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G033082F01AtanP5 * (q11EdgeS003G033082F01AtanDown ^ 2)) = N3.frac (29015606584327762428324717389214169098470284037190128640454104225321881989779596766283988186838314200751540152800025595612636329741761) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (29015606584327762428324717389214169098470284037190128640454104225321881989779596766283988186838314200751540152800025595612636329741761 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (29015606584327762428324717389214169098470284037190128640454104225321881989779596766283988186838314200751540152800025595612636329741761 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G033082F01AtanP5 * (q11EdgeS003G033082F01AtanDown ^ 2)) = q11EdgeS003G033082F01AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G033082F01AtanDown ^ 2) 5 q11EdgeS003G033082F01AtanP5 q11EdgeS003G033082F01AtanP6 q11EdgeS003G033082F01AtanP5_exact hBridge19
def q11EdgeS003G033082F01AtanSeries : QI := ⟨((187158367912216133650043135746662689809928918484654135303476915698708164128920193518610607781619180126571891995379393732416245944236613648244534602600809440851 : Rat) / (455 * 2 ^ 520)), ((187158367913905444635232654786007792105321157321283976945537028282517782795942406663889339004794592116078422322324375053727071669660656346794027381897823312301 : Rat) / (455 * 2 ^ 520))⟩
def q11EdgeS003G033082F01AtanShifted : QI := ⟨((187158367912216133650043135746662689809928918484654135303476915698708164128920193518610607781619180126571891995379393732416245944236613648244534602600809440851 : Rat) / (455 * 2 ^ 520)), ((187158367913905444635232654786007792105321157321283976945537028282517782795942406663889339004794592116078422322324375053727071669660656346794027381897823312301 : Rat) / (455 * 2 ^ 520))⟩
def q11EdgeS003G033082F01AtanPositive : QI := ⟨((43220889910138313460984918362301741533627283664319534399250151241140924618242336801303935068434687561503934876618266815209441715395115445532631871628924462055281327359468743 : Rat) / (8678436279296875 * 2 ^ 520)), ((43220889910170534511113821300720009181297727218159884100687225811562575096037144527784462690548683032481640677975486241890912591700349442392501238096337249564947826634316601 : Rat) / (8678436279296875 * 2 ^ 520))⟩
def q11EdgeS003G033082F01AtanValue : QI := ⟨((797671933173 : Rat) / 549755813888), ((398835966587 : Rat) / 274877906944)⟩
private theorem root158SharedFracBridge_ea2c3bcd6146ba89 : q11EdgeS003G033082F01AtanSeries.lo = N3.frac (187158367912216133650043135746662689809928918484654135303476915698708164128920193518610607781619180126571891995379393732416245944236613648244534602600809440851) (((455 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G033082F01AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_0cba50a8e9e4be07 : q11EdgeS003G033082F01AtanSeries.hi = N3.frac (187158367913905444635232654786007792105321157321283976945537028282517782795942406663889339004794592116078422322324375053727071669660656346794027381897823312301) (((455 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G033082F01AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G033082F01AtanSeries_exact : atser q11EdgeS003G033082F01AtanRatio = q11EdgeS003G033082F01AtanSeries := by
  refine q11Atser082_exact q11EdgeS003G033082F01AtanRatio q11EdgeS003G033082F01AtanDown q11EdgeS003G033082F01AtanUp q11EdgeS003G033082F01AtanH0 q11EdgeS003G033082F01AtanP6 q11EdgeS003G033082F01AtanSeries
    q11EdgeS003G033082F01AtanDown_exact q11EdgeS003G033082F01AtanUp_exact q11EdgeS003G033082F01AtanH0_exact q11EdgeS003G033082F01AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G033082F01AtanDown = N3.frac (132399386031) (1099511627776) := rfl
  have hBridge5 : q11EdgeS003G033082F01AtanUp = N3.frac (8274961627) (68719476736) := rfl
  have hBridge6 : q11EdgeS003G033082F01AtanH0 = N3.frac (89945672393836871473288931802461810742060789951814861262373115403657738261742803446436502162586723771714815047154815009687) (((35 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_727160589c45ca67
  have hBridge7 : q11EdgeS003G033082F01AtanP6 = N3.frac (29015606584327762428324717389214169098470284037190128640454104225321881989779596766283988186838314200751540152800025595612636329741761) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_f36898231b728814
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt10 : (0 : Int) * 1099511627776 ≤ (132399386031 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 132399386031 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS003G033082F01AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((35 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 35 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 34)
  have hInt14 : (((35 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 35 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 34)
  have hInt15 : (132399386031 : Int) * (89945672393836871473288931802461810742060789951814861262373115403657738261742803446436502162586723771714815047154815009687 : Int) * (((35 * 2 ^ 440 : Nat) : Int) : Int) = (11908751801089467811433312986913773916573369097299141705319646081484993277516844352340903681153685966166834116270017820687942117482297 : Int) * 1099511627776 * ((35 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS003G033082F01AtanDown * q11EdgeS003G033082F01AtanH0) = N3.frac (11908751801089467811433312986913773916573369097299141705319646081484993277516844352340903681153685966166834116270017820687942117482297) (((35 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (132399386031 : Int) * (29015606584327762428324717389214169098470284037190128640454104225321881989779596766283988186838314200751540152800025595612636329741761 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (3841648497082036772378222226233545250203278387822153002410032148466700058796255228866753037323449715246572395008367314380198137363094421180740591 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS003G033082F01AtanDown * q11EdgeS003G033082F01AtanP6) = N3.frac (3841648497082036772378222226233545250203278387822153002410032148466700058796255228866753037323449715246572395008367314380198137363094421180740591) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (3841648497082036772378222226233545250203278387822153002410032148466700058796255228866753037323449715246572395008367314380198137363094421180740591 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (3841648497082036772378222226233545250203278387822153002410032148466700058796255228866753037323449715246572395008367314380198137363094421180740591 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS003G033082F01AtanDown * q11EdgeS003G033082F01AtanP6) / (13 : Rat)) = N3.frac (3841648497082036772378222226233545250203278387822153002410032148466700058796255228866753037323449715246572395008367314380198137363094421180740591) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((35 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 35 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 34)
  have hInt30 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((455 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 455 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 454)
  have hInt32 : ((11908751801089467811433312986913773916573369097299141705319646081484993277516844352340903681153685966166834116270017820687942117482297 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (3841648497082036772378222226233545250203278387822153002410032148466700058796255228866753037323449715246572395008367314380198137363094421180740591 : Int) * ((35 * 2 ^ 440 : Nat) : Int)) * (((455 * 2 ^ 520 : Nat) : Int) : Int) = (187158367912216133650043135746662689809928918484654135303476915698708164128920193518610607781619180126571891995379393732416245944236613648244534602600809440851 : Int) * ((35 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS003G033082F01AtanDown * q11EdgeS003G033082F01AtanH0) - ((q11EdgeS003G033082F01AtanDown * q11EdgeS003G033082F01AtanP6) / (13 : Rat))) = N3.frac (187158367912216133650043135746662689809928918484654135303476915698708164128920193518610607781619180126571891995379393732416245944236613648244534602600809440851) (((455 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((35 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 35 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 34)
  have hInt35 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((455 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 455 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 454)
  have hInt37 : ((11908751801089467811433312986913773916573369097299141705319646081484993277516844352340903681153685966166834116270017820687942117482297 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (3841648497082036772378222226233545250203278387822153002410032148466700058796255228866753037323449715246572395008367314380198137363094421180740591 : Int) * ((35 * 2 ^ 440 : Nat) : Int)) * (((455 * 2 ^ 520 : Nat) : Int) : Int) = (187158367912485049044838878320729165365765266652168364790624466408876866379312862522726345647639852839184533475446653800066831656243227517859951212083461282221 : Int) * ((35 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS003G033082F01AtanDown * q11EdgeS003G033082F01AtanH0) + ((q11EdgeS003G033082F01AtanDown * q11EdgeS003G033082F01AtanP6) / (13 : Rat))) = N3.frac (187158367912485049044838878320729165365765266652168364790624466408876866379312862522726345647639852839184533475446653800066831656243227517859951212083461282221) (((455 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((8274961627 : Int) * 1099511627776 - (132399386031 : Int) * 68719476736) * (1099511627776 : Int) = (1 : Int) * 68719476736 * 1099511627776 := rfl
  have hBridge43 : (q11EdgeS003G033082F01AtanUp - q11EdgeS003G033082F01AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((455 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 455 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 454)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((455 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 455 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 454)
  have hInt47 : ((187158367912485049044838878320729165365765266652168364790624466408876866379312862522726345647639852839184533475446653800066831656243227517859951212083461282221 : Int) * 1099511627776 + (1 : Int) * ((455 * 2 ^ 520 : Nat) : Int)) * (((455 * 2 ^ 520 : Nat) : Int) : Int) = (187158367913905444635232654786007792105321157321283976945537028282517782795942406663889339004794592116078422322324375053727071669660656346794027381897823312301 : Int) * ((455 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS003G033082F01AtanDown * q11EdgeS003G033082F01AtanH0) + ((q11EdgeS003G033082F01AtanDown * q11EdgeS003G033082F01AtanP6) / (13 : Rat))) + (q11EdgeS003G033082F01AtanUp - q11EdgeS003G033082F01AtanDown)) = N3.frac (187158367913905444635232654786007792105321157321283976945537028282517782795942406663889339004794592116078422322324375053727071669660656346794027381897823312301) (((455 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS003G033082F01AtanSeries.lo = N3.frac (187158367912216133650043135746662689809928918484654135303476915698708164128920193518610607781619180126571891995379393732416245944236613648244534602600809440851) (((455 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_ea2c3bcd6146ba89
  have hBridge52 : q11EdgeS003G033082F01AtanSeries.hi = N3.frac (187158367913905444635232654786007792105321157321283976945537028282517782795942406663889339004794592116078422322324375053727071669660656346794027381897823312301) (((455 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_0cba50a8e9e4be07
  have hInt53 : (((455 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 455 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 454)
  have hInt54 : (((455 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 455 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 454)
  have hInt55 : (187158367912216133650043135746662689809928918484654135303476915698708164128920193518610607781619180126571891995379393732416245944236613648244534602600809440851 : Int) * ((455 * 2 ^ 520 : Nat) : Int) = (187158367912216133650043135746662689809928918484654135303476915698708164128920193518610607781619180126571891995379393732416245944236613648244534602600809440851 : Int) * ((455 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS003G033082F01AtanDown * q11EdgeS003G033082F01AtanH0) - ((q11EdgeS003G033082F01AtanDown * q11EdgeS003G033082F01AtanP6) / (13 : Rat))) = q11EdgeS003G033082F01AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((455 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 455 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 454)
  have hInt58 : (((455 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 455 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 454)
  have hInt59 : (187158367913905444635232654786007792105321157321283976945537028282517782795942406663889339004794592116078422322324375053727071669660656346794027381897823312301 : Int) * ((455 * 2 ^ 520 : Nat) : Int) = (187158367913905444635232654786007792105321157321283976945537028282517782795942406663889339004794592116078422322324375053727071669660656346794027381897823312301 : Int) * ((455 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS003G033082F01AtanDown * q11EdgeS003G033082F01AtanH0) + ((q11EdgeS003G033082F01AtanDown * q11EdgeS003G033082F01AtanP6) / (13 : Rat))) + (q11EdgeS003G033082F01AtanUp - q11EdgeS003G033082F01AtanDown)) = q11EdgeS003G033082F01AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_ffad6c5afcd1e568 : q11EdgeS003G033082F01AtanShifted.lo = N3.frac (187158367912216133650043135746662689809928918484654135303476915698708164128920193518610607781619180126571891995379393732416245944236613648244534602600809440851) (((455 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G033082F01AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_27d215f51b4c9e0a : q11EdgeS003G033082F01AtanShifted.hi = N3.frac (187158367913905444635232654786007792105321157321283976945537028282517782795942406663889339004794592116078422322324375053727071669660656346794027381897823312301) (((455 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G033082F01AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G033082F01AtanShifted_exact : atanS q11EdgeS003G033082F01AtanReduced = q11EdgeS003G033082F01AtanShifted := by
  refine q11AtanS082_exact q11EdgeS003G033082F01AtanReduced q11EdgeS003G033082F01AtanRatio q11EdgeS003G033082F01AtanIndex q11EdgeS003G033082F01AtanSeries q11EdgeS003G033082F01AtanShifted
    q11EdgeS003G033082F01AtanIndex_exact q11EdgeS003G033082F01AtanRatio_exact q11EdgeS003G033082F01AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G033082F01AtanSeries.lo = N3.frac (187158367912216133650043135746662689809928918484654135303476915698708164128920193518610607781619180126571891995379393732416245944236613648244534602600809440851) (((455 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_ea2c3bcd6146ba89
  have hBridge5 : q11EdgeS003G033082F01AtanSeries.hi = N3.frac (187158367913905444635232654786007792105321157321283976945537028282517782795942406663889339004794592116078422322324375053727071669660656346794027381897823312301) (((455 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_0cba50a8e9e4be07
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((455 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 455 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 454)
  have hInt8 : (((455 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 455 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 454)
  have hInt9 : ((0 : Int) * ((455 * 2 ^ 520 : Nat) : Int) + (187158367912216133650043135746662689809928918484654135303476915698708164128920193518610607781619180126571891995379393732416245944236613648244534602600809440851 : Int) * 1) * (((455 * 2 ^ 520 : Nat) : Int) : Int) = (187158367912216133650043135746662689809928918484654135303476915698708164128920193518610607781619180126571891995379393732416245944236613648244534602600809440851 : Int) * 1 * ((455 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS003G033082F01AtanSeries.lo) = N3.frac (187158367912216133650043135746662689809928918484654135303476915698708164128920193518610607781619180126571891995379393732416245944236613648244534602600809440851) (((455 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((455 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 455 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 454)
  have hInt13 : (((455 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 455 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 454)
  have hInt14 : ((0 : Int) * ((455 * 2 ^ 520 : Nat) : Int) + (187158367913905444635232654786007792105321157321283976945537028282517782795942406663889339004794592116078422322324375053727071669660656346794027381897823312301 : Int) * 1) * (((455 * 2 ^ 520 : Nat) : Int) : Int) = (187158367913905444635232654786007792105321157321283976945537028282517782795942406663889339004794592116078422322324375053727071669660656346794027381897823312301 : Int) * 1 * ((455 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS003G033082F01AtanSeries.hi) = N3.frac (187158367913905444635232654786007792105321157321283976945537028282517782795942406663889339004794592116078422322324375053727071669660656346794027381897823312301) (((455 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS003G033082F01AtanShifted.lo = N3.frac (187158367912216133650043135746662689809928918484654135303476915698708164128920193518610607781619180126571891995379393732416245944236613648244534602600809440851) (((455 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_ffad6c5afcd1e568
  have hBridge17 : q11EdgeS003G033082F01AtanShifted.hi = N3.frac (187158367913905444635232654786007792105321157321283976945537028282517782795942406663889339004794592116078422322324375053727071669660656346794027381897823312301) (((455 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_27d215f51b4c9e0a
  have hInt18 : (((455 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 455 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 454)
  have hInt19 : (((455 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 455 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 454)
  have hInt20 : (187158367912216133650043135746662689809928918484654135303476915698708164128920193518610607781619180126571891995379393732416245944236613648244534602600809440851 : Int) * ((455 * 2 ^ 520 : Nat) : Int) = (187158367912216133650043135746662689809928918484654135303476915698708164128920193518610607781619180126571891995379393732416245944236613648244534602600809440851 : Int) * ((455 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS003G033082F01AtanSeries.lo) = q11EdgeS003G033082F01AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((455 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 455 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 454)
  have hInt23 : (((455 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 455 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 454)
  have hInt24 : (187158367913905444635232654786007792105321157321283976945537028282517782795942406663889339004794592116078422322324375053727071669660656346794027381897823312301 : Int) * ((455 * 2 ^ 520 : Nat) : Int) = (187158367913905444635232654786007792105321157321283976945537028282517782795942406663889339004794592116078422322324375053727071669660656346794027381897823312301 : Int) * ((455 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS003G033082F01AtanSeries.hi) = q11EdgeS003G033082F01AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS003G033082F01AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_7ee8028919ecb6b3 : q11EdgeS003G033082F01AtanPositive.lo = N3.frac (43220889910138313460984918362301741533627283664319534399250151241140924618242336801303935068434687561503934876618266815209441715395115445532631871628924462055281327359468743) (((8678436279296875 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G033082F01AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_664d0560299e1b2c : q11EdgeS003G033082F01AtanPositive.hi = N3.frac (43220889910170534511113821300720009181297727218159884100687225811562575096037144527784462690548683032481640677975486241890912591700349442392501238096337249564947826634316601) (((8678436279296875 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G033082F01AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G033082F01AtanPositive_exact : atanP q11EdgeS003G033082F01AtanMagnitude = q11EdgeS003G033082F01AtanPositive := by
  refine q11AtanP082_exact q11EdgeS003G033082F01AtanMagnitude q11EdgeS003G033082F01AtanReduced q11EdgeS003G033082F01AtanShifted q11EdgeS003G033082F01AtanPositive
    q11EdgeS003G033082F01AtanReduced_exact q11EdgeS003G033082F01AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G033082F01AtanMagnitude = N3.frac (4956347311289742621061) (596826194825000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (596826194825000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 596826194824999999999 rfl
  have hInt7 : (1 : Int) * 596826194825000000000 < (4956347311289742621061 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4359521116464742621060 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS003G033082F01AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS003G033082F01AtanShifted.lo = N3.frac (187158367912216133650043135746662689809928918484654135303476915698708164128920193518610607781619180126571891995379393732416245944236613648244534602600809440851) (((455 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_ffad6c5afcd1e568
  have hBridge24 : q11EdgeS003G033082F01AtanShifted.hi = N3.frac (187158367913905444635232654786007792105321157321283976945537028282517782795942406663889339004794592116078422322324375053727071669660656346794027381897823312301) (((455 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_27d215f51b4c9e0a
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((455 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 455 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 454)
  have hInt32 : (((8678436279296875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 8678436279296875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8678436279296874)
  have hInt33 : ((157079632679489661923 : Int) * ((455 * 2 ^ 520 : Nat) : Int) - (187158367913905444635232654786007792105321157321283976945537028282517782795942406663889339004794592116078422322324375053727071669660656346794027381897823312301 : Int) * 100000000000000000000) * (((8678436279296875 * 2 ^ 520 : Nat) : Int) : Int) = (43220889910138313460984918362301741533627283664319534399250151241140924618242336801303935068434687561503934876618266815209441715395115445532631871628924462055281327359468743 : Int) * 100000000000000000000 * ((455 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS003G033082F01AtanShifted.hi) = N3.frac (43220889910138313460984918362301741533627283664319534399250151241140924618242336801303935068434687561503934876618266815209441715395115445532631871628924462055281327359468743) (((8678436279296875 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((455 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 455 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 454)
  have hInt42 : (((8678436279296875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 8678436279296875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8678436279296874)
  have hInt43 : ((314159265358979323847 : Int) * ((455 * 2 ^ 520 : Nat) : Int) - (187158367912216133650043135746662689809928918484654135303476915698708164128920193518610607781619180126571891995379393732416245944236613648244534602600809440851 : Int) * 200000000000000000000) * (((8678436279296875 * 2 ^ 520 : Nat) : Int) : Int) = (43220889910170534511113821300720009181297727218159884100687225811562575096037144527784462690548683032481640677975486241890912591700349442392501238096337249564947826634316601 : Int) * 200000000000000000000 * ((455 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS003G033082F01AtanShifted.lo) = N3.frac (43220889910170534511113821300720009181297727218159884100687225811562575096037144527784462690548683032481640677975486241890912591700349442392501238096337249564947826634316601) (((8678436279296875 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS003G033082F01AtanPositive.lo = N3.frac (43220889910138313460984918362301741533627283664319534399250151241140924618242336801303935068434687561503934876618266815209441715395115445532631871628924462055281327359468743) (((8678436279296875 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_7ee8028919ecb6b3
  have hBridge46 : q11EdgeS003G033082F01AtanPositive.hi = N3.frac (43220889910170534511113821300720009181297727218159884100687225811562575096037144527784462690548683032481640677975486241890912591700349442392501238096337249564947826634316601) (((8678436279296875 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_664d0560299e1b2c
  have hInt47 : (((8678436279296875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 8678436279296875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8678436279296874)
  have hInt48 : (((8678436279296875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 8678436279296875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8678436279296874)
  have hInt49 : (43220889910138313460984918362301741533627283664319534399250151241140924618242336801303935068434687561503934876618266815209441715395115445532631871628924462055281327359468743 : Int) * ((8678436279296875 * 2 ^ 520 : Nat) : Int) = (43220889910138313460984918362301741533627283664319534399250151241140924618242336801303935068434687561503934876618266815209441715395115445532631871628924462055281327359468743 : Int) * ((8678436279296875 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS003G033082F01AtanShifted.hi) = q11EdgeS003G033082F01AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((8678436279296875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 8678436279296875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8678436279296874)
  have hInt52 : (((8678436279296875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 8678436279296875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8678436279296874)
  have hInt53 : (43220889910170534511113821300720009181297727218159884100687225811562575096037144527784462690548683032481640677975486241890912591700349442392501238096337249564947826634316601 : Int) * ((8678436279296875 * 2 ^ 520 : Nat) : Int) = (43220889910170534511113821300720009181297727218159884100687225811562575096037144527784462690548683032481640677975486241890912591700349442392501238096337249564947826634316601 : Int) * ((8678436279296875 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS003G033082F01AtanShifted.lo) = q11EdgeS003G033082F01AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS003G033082F01AtanValue_exact : atanI q11EdgeS003G033082F01AtanArgument = q11EdgeS003G033082F01AtanValue := by
  refine q11AtanI082_exact q11EdgeS003G033082F01AtanArgument q11EdgeS003G033082F01AtanMagnitude q11EdgeS003G033082F01AtanPositive q11EdgeS003G033082F01AtanValue
    q11EdgeS003G033082F01AtanMagnitude_exact q11EdgeS003G033082F01AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G033082F01AtanArgument = N3.frac (4956347311289742621061) (596826194825000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (596826194825000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 596826194824999999999 rfl
  have hInt7 : (0 : Int) * 596826194825000000000 ≤ (4956347311289742621061 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4956347311289742621061 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS003G033082F01AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS003G033082F01AtanPositive.lo = N3.frac (43220889910138313460984918362301741533627283664319534399250151241140924618242336801303935068434687561503934876618266815209441715395115445532631871628924462055281327359468743) (((8678436279296875 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_7ee8028919ecb6b3
  have hBridge10 : q11EdgeS003G033082F01AtanPositive.hi = N3.frac (43220889910170534511113821300720009181297727218159884100687225811562575096037144527784462690548683032481640677975486241890912591700349442392501238096337249564947826634316601) (((8678436279296875 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_664d0560299e1b2c
  have hInt11 : 0 < ((8678436279296875 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 8678436279296875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8678436279296874)
  have hInt12 : (1595343866346 : Int) * ((8678436279296875 * 2 ^ 520 : Nat) : Int) ≤ (43220889910138313460984918362301741533627283664319534399250151241140924618242336801303935068434687561503934876618266815209441715395115445532631871628924462055281327359468743 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 21871744508132715249710168626638872192259940483739507189425656099493564860282303801566747261269038960125514959960480083037503502346023842428813805332645142627401502522605568 rfl
  have hInt13 : (43220889910138313460984918362301741533627283664319534399250151241140924618242336801303935068434687561503934876618266815209441715395115445532631871628924462055281327359468743 : Int) * 1099511627776 < ((1595343866346 : Int)+1) * ((8678436279296875 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 7916110023722175767409857614492280092911502135252382394872295350181252687000234647871010578896688869947553865600316563146373532221533234356475795730676457372598497477394431 rfl
  have hBridge14 : (rdn q11EdgeS003G033082F01AtanPositive.lo) = N3.frac (1595343866346) 1099511627776 := root129_rdn_cert (1595343866346 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((8678436279296875 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 8678436279296875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8678436279296874)
  have hInt16 : ((1595343866348 : Int)-1) * ((8678436279296875 * 2 ^ 520 : Nat) : Int) < (43220889910170534511113821300720009181297727218159884100687225811562575096037144527784462690548683032481640677975486241890912591700349442392501238096337249564947826634316601 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 27511309252159988677969090409675566194017694120901084964932564162515933576546470710018763946892382986367288014153212501158606983747906460946429058340337495210893466849509375 rfl
  have hInt17 : (43220889910170534511113821300720009181297727218159884100687225811562575096037144527784462690548683032481640677975486241890912591700349442392501238096337249564947826634316601 : Int) * 1099511627776 ≤ (1595343866348 : Int) * ((8678436279296875 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 2276545279694902339150935831455586091153748498090804619365387287158883970736067739418993893273344843705780811407584145025270050819650615838860542722984104789106533150490624 rfl
  have hBridge18 : (rup q11EdgeS003G033082F01AtanPositive.hi) = N3.frac (1595343866348) 1099511627776 := root129_rup_cert (1595343866348 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS003G033082F01AtanValue.lo = N3.frac (797671933173) (549755813888) := rfl
  have hBridge20 : q11EdgeS003G033082F01AtanValue.hi = N3.frac (398835966587) (274877906944) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1595343866346 : Int) * 549755813888 = (797671933173 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS003G033082F01AtanPositive.lo) = q11EdgeS003G033082F01AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1595343866348 : Int) * 274877906944 = (398835966587 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS003G033082F01AtanPositive.hi) = q11EdgeS003G033082F01AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS003G033082F01 : EV := ⟨⟨((16871695501 : Rat) / 8589934592), ((1079788512067 : Rat) / 549755813888)⟩, ⟨((46116622119 : Rat) / 34359738368), ((1475731907809 : Rat) / 1099511627776)⟩, ⟨((797671933173 : Rat) / 549755813888), ((398835966587 : Rat) / 274877906944)⟩⟩
theorem q11EdgeS003G033082F01AtU_exact : edge q11EdgeS003G033082F01U q11EdgeS003G033082Y = q11EdgeS003G033082F01 := by
  refine q11Edge082_exact q11EdgeS003G033082F01U q11EdgeS003G033082Y q11EdgeS003G033082F01LogArgument q11EdgeS003G033082F01AtanArgument q11EdgeS003G033082F01LogValue q11EdgeS003G033082F01AtanValue q11EdgeS003G033082F01
    q11EdgeS003G033082F01LogArgument_exact q11EdgeS003G033082F01AtanArgument_exact q11EdgeS003G033082F01LogValue_exact q11EdgeS003G033082F01AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G033082F01U = N3.frac (4956347311289742621061) (1304339391976398445000) := rfl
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
  have hInt18 : (0 : Int) * 1304339391976398445000 ≤ (4956347311289742621061 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4956347311289742621061 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS003G033082F01U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (260867878395279689 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 260867878395279688 rfl
  have hInt22 : (0 : Int) * 260867878395279689 ≤ (119365238965000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 119365238965000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS003G033082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS003G033082F01LogValue.lo = N3.frac (46116622119) (17179869184) := rfl
  have hBridge25 : q11EdgeS003G033082F01LogValue.hi = N3.frac (1475731907809) (549755813888) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (17179869184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (46116622119 : Int) * (34359738368 : Int) = (46116622119 : Int) * 2 * 17179869184 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G033082F01LogValue.lo) = N3.frac (46116622119) (34359738368) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (1475731907809 : Int) * (1099511627776 : Int) = (1475731907809 : Int) * 2 * 549755813888 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G033082F01LogValue.hi) = N3.frac (1475731907809) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS003G033082F01AtanValue.lo = N3.frac (797671933173) (549755813888) := rfl
  have hBridge37 : q11EdgeS003G033082F01AtanValue.hi = N3.frac (398835966587) (274877906944) := rfl
  have hInt38 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((46116622119 : Int) * 1 - (1 : Int) * 34359738368) * (34359738368 : Int) = (11756883751 : Int) * 34359738368 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G033082F01LogValue.lo) - (1 : Rat)) = N3.frac (11756883751) (34359738368) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (1304339391976398445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (44816760251385249001122037760000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (4956347311289742621061 : Int) * (11756883751 : Int) * (44816760251385249001122037760000 : Int) = (58271199168414913874524221279811 : Int) * 1304339391976398445000 * 34359738368 := rfl
  have hBridge47 : (q11EdgeS003G033082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G033082F01LogValue.lo) - (1 : Rat))) = N3.frac (58271199168414913874524221279811) (44816760251385249001122037760000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (260867878395279689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (2240838012569262450056101888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (119365238965000000 : Int) * (797671933173 : Int) * (2240838012569262450056101888 : Int) = (1487723451857322745092890625 : Int) * 260867878395279689 * 549755813888 := rfl
  have hBridge52 : (q11EdgeS003G033082Y * q11EdgeS003G033082F01AtanValue.lo) = N3.frac (1487723451857322745092890625) (2240838012569262450056101888) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (44816760251385249001122037760000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2240838012569262450056101888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (44816760251385249001122037760000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((58271199168414913874524221279811 : Int) * 2240838012569262450056101888 + (1487723451857322745092890625 : Int) * 44816760251385249001122037760000) * (44816760251385249001122037760000 : Int) = (88025668205561368776382033779811 : Int) * 44816760251385249001122037760000 * 2240838012569262450056101888 := rfl
  have hBridge57 : ((q11EdgeS003G033082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G033082F01LogValue.lo) - (1 : Rat))) + (q11EdgeS003G033082Y * q11EdgeS003G033082F01AtanValue.lo)) = N3.frac (88025668205561368776382033779811) (44816760251385249001122037760000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((1475731907809 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (376220280033 : Int) * 1099511627776 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G033082F01LogValue.hi) - (1 : Rat)) = N3.frac (376220280033) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (1304339391976398445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (1434136328044327968035905208320000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (4956347311289742621061 : Int) * (376220280033 : Int) * (1434136328044327968035905208320000 : Int) = (1864678373394233591296064823575013 : Int) * 1304339391976398445000 * 1099511627776 := rfl
  have hBridge67 : (q11EdgeS003G033082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G033082F01LogValue.hi) - (1 : Rat))) = N3.frac (1864678373394233591296064823575013) (1434136328044327968035905208320000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (260867878395279689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (1120419006284631225028050944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (119365238965000000 : Int) * (398835966587 : Int) * (1120419006284631225028050944 : Int) = (743861725929593913475859375 : Int) * 260867878395279689 * 274877906944 := rfl
  have hBridge72 : (q11EdgeS003G033082Y * q11EdgeS003G033082F01AtanValue.hi) = N3.frac (743861725929593913475859375) (1120419006284631225028050944) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (1434136328044327968035905208320000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (1120419006284631225028050944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (1434136328044327968035905208320000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((1864678373394233591296064823575013 : Int) * 1120419006284631225028050944 + (743861725929593913475859375 : Int) * 1434136328044327968035905208320000) * (1434136328044327968035905208320000 : Int) = (2816821382584113800545164823575013 : Int) * 1434136328044327968035905208320000 * 1120419006284631225028050944 := rfl
  have hBridge77 : ((q11EdgeS003G033082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G033082F01LogValue.hi) - (1 : Rat))) + (q11EdgeS003G033082Y * q11EdgeS003G033082F01AtanValue.hi)) = N3.frac (2816821382584113800545164823575013) (1434136328044327968035905208320000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (44816760251385249001122037760000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (2159577024128 : Int) * 44816760251385249001122037760000 ≤ (88025668205561368776382033779811 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 22276331663016466581363502350336 rfl
  have hInt80 : (88025668205561368776382033779811 : Int) * 1099511627776 < ((2159577024128 : Int)+1) * 44816760251385249001122037760000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 22540428588368782419758535409663 rfl
  have hBridge81 : (rdn ((q11EdgeS003G033082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G033082F01LogValue.lo) - (1 : Rat))) + (q11EdgeS003G033082Y * q11EdgeS003G033082F01AtanValue.lo))) = N3.frac (2159577024128) 1099511627776 := root129_rdn_cert (2159577024128 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (1434136328044327968035905208320000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((2159577024134 : Int)-1) * 1434136328044327968035905208320000 < (2816821382584113800545164823575013 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 304157154997056696597370883801087 rfl
  have hInt84 : (2816821382584113800545164823575013 : Int) * 1099511627776 ≤ (2159577024134 : Int) * 1434136328044327968035905208320000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1129979173047271271438534324518912 rfl
  have hBridge85 : (rup ((q11EdgeS003G033082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G033082F01LogValue.hi) - (1 : Rat))) + (q11EdgeS003G033082Y * q11EdgeS003G033082F01AtanValue.hi))) = N3.frac (2159577024134) 1099511627776 := root129_rup_cert (2159577024134 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS003G033082F01.g.lo = N3.frac (16871695501) (8589934592) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (8589934592 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (2159577024128 : Int) * 8589934592 = (16871695501 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS003G033082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G033082F01LogValue.lo) - (1 : Rat))) + (q11EdgeS003G033082Y * q11EdgeS003G033082F01AtanValue.lo))) = q11EdgeS003G033082F01.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS003G033082F01.g.hi = N3.frac (1079788512067) (549755813888) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (2159577024134 : Int) * 549755813888 = (1079788512067 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS003G033082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G033082F01LogValue.hi) - (1 : Rat))) + (q11EdgeS003G033082Y * q11EdgeS003G033082F01AtanValue.hi))) = q11EdgeS003G033082F01.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS003G033082F01.l.lo = N3.frac (46116622119) (34359738368) := rfl
  have hInt97 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (46116622119 : Int) * 34359738368 = (46116622119 : Int) * 34359738368 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G033082F01LogValue.lo) = q11EdgeS003G033082F01.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS003G033082F01.l.hi = N3.frac (1475731907809) (1099511627776) := rfl
  have hInt102 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1475731907809 : Int) * 1099511627776 = (1475731907809 : Int) * 1099511627776 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G033082F01LogValue.hi) = q11EdgeS003G033082F01.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS003G033082F01.a.lo = N3.frac (797671933173) (549755813888) := rfl
  have hInt107 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (797671933173 : Int) * 549755813888 = (797671933173 : Int) * 549755813888 := rfl
  have hBridge110 : q11EdgeS003G033082F01AtanValue.lo = q11EdgeS003G033082F01.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS003G033082F01.a.hi = N3.frac (398835966587) (274877906944) := rfl
  have hInt112 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (398835966587 : Int) * 274877906944 = (398835966587 : Int) * 274877906944 := rfl
  have hBridge115 : q11EdgeS003G033082F01AtanValue.hi = q11EdgeS003G033082F01.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS003G033082F01_exact : edge (q11EdgeS003G033082X + frequencyEdge 1) q11EdgeS003G033082Y = q11EdgeS003G033082F01 := by
  rw [q11EdgeS003G033082F01U_exact]
  exact q11EdgeS003G033082F01AtU_exact

end Li2Lean.P0.Q11Data
end
