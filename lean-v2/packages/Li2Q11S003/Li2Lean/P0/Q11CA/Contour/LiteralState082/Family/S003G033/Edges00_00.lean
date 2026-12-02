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
def q11EdgeS003G033082P00U : Rat := ((2673753375331045342311 : Rat) / 1304339391976398445000)
def q11EdgeS003G033082P00LogArgument : Rat := ((7505158618923446684454349117915807166820721 : Rat) / 1701301249461360788202647913398418025000000)
def q11EdgeS003G033082P00AtanArgument : Rat := ((2673753375331045342311 : Rat) / 596826194825000000000)
theorem q11EdgeS003G033082P00U_exact : q11EdgeS003G033082X - pinnedEdge 0 = q11EdgeS003G033082P00U := by
  have hBridge1 : q11EdgeS003G033082X = N3.frac (2999838223325144953561) (1304339391976398445000) := rfl
  have hBridge2 : pinnedEdge 0 = N3.frac (8) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (1304339391976398445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1304339391976398445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((2999838223325144953561 : Int) * 32 - (8 : Int) * 1304339391976398445000) * (1304339391976398445000 : Int) = (2673753375331045342311 : Int) * 1304339391976398445000 * 32 := rfl
  have hBridge7 : (q11EdgeS003G033082X - pinnedEdge 0) = N3.frac (2673753375331045342311) (1304339391976398445000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS003G033082P00U = N3.frac (2673753375331045342311) (1304339391976398445000) := rfl
  have hInt9 : (1304339391976398445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1304339391976398445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (2673753375331045342311 : Int) * 1304339391976398445000 = (2673753375331045342311 : Int) * 1304339391976398445000 := rfl
  have hBridge12 : (q11EdgeS003G033082X - pinnedEdge 0) = q11EdgeS003G033082P00U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS003G033082P00LogArgument_exact : q11EdgeS003G033082P00U ^ 2 + q11EdgeS003G033082Y ^ 2 = q11EdgeS003G033082P00LogArgument := by
  have hBridge1 : q11EdgeS003G033082P00U = N3.frac (2673753375331045342311) (1304339391976398445000) := rfl
  have hInt2 : (1304339391976398445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1304339391976398445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1701301249461360788202647913398418025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2673753375331045342311 : Int) * (2673753375331045342311 : Int) * (1701301249461360788202647913398418025000000 : Int) = (7148957112094157827673724117915807166820721 : Int) * 1304339391976398445000 * 1304339391976398445000 := rfl
  have hBridge6 : (q11EdgeS003G033082P00U * q11EdgeS003G033082P00U) = N3.frac (7148957112094157827673724117915807166820721) (1701301249461360788202647913398418025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G033082P00U ^ 2) = (q11EdgeS003G033082P00U * q11EdgeS003G033082P00U) := pow_two q11EdgeS003G033082P00U
  have hBridge8 : (q11EdgeS003G033082P00U ^ 2) = N3.frac (7148957112094157827673724117915807166820721) (1701301249461360788202647913398418025000000) := hBridge7.trans hBridge6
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
  have hInt20 : ((7148957112094157827673724117915807166820721 : Int) * 68052049978454431528105916535936721 + (14248060273171554271225000000000000 : Int) * 1701301249461360788202647913398418025000000) * (1701301249461360788202647913398418025000000 : Int) = (7505158618923446684454349117915807166820721 : Int) * 1701301249461360788202647913398418025000000 * 68052049978454431528105916535936721 := rfl
  have hBridge21 : ((q11EdgeS003G033082P00U ^ 2) + (q11EdgeS003G033082Y ^ 2)) = N3.frac (7505158618923446684454349117915807166820721) (1701301249461360788202647913398418025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS003G033082P00LogArgument = N3.frac (7505158618923446684454349117915807166820721) (1701301249461360788202647913398418025000000) := rfl
  have hInt23 : (1701301249461360788202647913398418025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1701301249461360788202647913398418025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (7505158618923446684454349117915807166820721 : Int) * 1701301249461360788202647913398418025000000 = (7505158618923446684454349117915807166820721 : Int) * 1701301249461360788202647913398418025000000 := rfl
  have hBridge26 : ((q11EdgeS003G033082P00U ^ 2) + (q11EdgeS003G033082Y ^ 2)) = q11EdgeS003G033082P00LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS003G033082P00AtanArgument_exact : q11EdgeS003G033082P00U / q11EdgeS003G033082Y = q11EdgeS003G033082P00AtanArgument := by
  have hBridge1 : q11EdgeS003G033082P00U = N3.frac (2673753375331045342311) (1304339391976398445000) := rfl
  have hBridge2 : q11EdgeS003G033082Y = N3.frac (119365238965000000) (260867878395279689) := rfl
  have hInt3 : (1304339391976398445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (260867878395279689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (596826194825000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (119365238965000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (2673753375331045342311 : Int) * 260867878395279689 * (596826194825000000000 : Int) = (2673753375331045342311 : Int) * 1304339391976398445000 * (119365238965000000 : Int) := rfl
  have hBridge8 : (q11EdgeS003G033082P00U / q11EdgeS003G033082Y) = N3.frac (2673753375331045342311) (596826194825000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS003G033082P00AtanArgument = N3.frac (2673753375331045342311) (596826194825000000000) := rfl
  have hInt10 : (596826194825000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (596826194825000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (2673753375331045342311 : Int) * 596826194825000000000 = (2673753375331045342311 : Int) * 596826194825000000000 := rfl
  have hBridge13 : (q11EdgeS003G033082P00U / q11EdgeS003G033082Y) = q11EdgeS003G033082P00AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS003G033082P00LogK : Int := 2
def q11EdgeS003G033082P00LogDown : Rat := ((1212602584701 : Rat) / 1099511627776)
def q11EdgeS003G033082P00LogUp : Rat := ((606301292351 : Rat) / 549755813888)
def q11EdgeS003G033082P00LogY : Rat := ((113090956925 : Rat) / 2312114212477)
theorem q11EdgeS003G033082P00LogK_exact : logRed q11EdgeS003G033082P00LogArgument = q11EdgeS003G033082P00LogK := by
  have hBridge1 : q11EdgeS003G033082P00LogArgument = N3.frac (7505158618923446684454349117915807166820721) (1701301249461360788202647913398418025000000) := rfl
  have hInt2 : (1701301249461360788202647913398418025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (782603478118136645332025086929439606609681 : Int) * 7505158618923446684454349117915807166820721 + (-3452394595523511992171942073067584891477534 : Int) * 1701301249461360788202647913398418025000000 = 1 := rfl
  have hBridge4 : q11EdgeS003G033082P00LogArgument.num = (7505158618923446684454349117915807166820721 : Int) ∧ q11EdgeS003G033082P00LogArgument.den = (1701301249461360788202647913398418025000000 : Nat) := N3.canonical hInt2 (782603478118136645332025086929439606609681) (-3452394595523511992171942073067584891477534) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 142 ≤ 7505158618923446684454349117915807166820721 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (7505158618923446684454349117915807166820721 : Nat) < 2 ^ (142 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 7505158618923446684454349117915807166820721 = 142 := N3.log2 hInt5 hInt6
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
  have hInt21 : (7505158618923446684454349117915807166820721 : Int) * 1 * (6805204997845443152810591653593672100000000 : Int) = (7505158618923446684454349117915807166820721 : Int) * 1701301249461360788202647913398418025000000 * (4 : Int) := rfl
  have hBridge22 : (q11EdgeS003G033082P00LogArgument / pow2z (2 : Int)) = N3.frac (7505158618923446684454349117915807166820721) (6805204997845443152810591653593672100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (6805204997845443152810591653593672100000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6805204997845443152810591653593672099999999 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (7505158618923446684454349117915807166820721 : Int) * 3 ≤ (4 : Int) * 6805204997845443152810591653593672100000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4705344134611432557879319260627266899537837 rfl
  have hBridge42 : (q11EdgeS003G033082P00LogArgument / pow2z (2 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (6805204997845443152810591653593672100000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6805204997845443152810591653593672099999999 rfl
  have hInt45 : (2 : Int) * 6805204997845443152810591653593672100000000 ≤ (7505158618923446684454349117915807166820721 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 8905065861079453747741864046560077300462163 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS003G033082P00LogArgument / pow2z (2 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (142 : Int) - 140 = 2 := rfl
  have he : (Nat.log2 q11EdgeS003G033082P00LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS003G033082P00LogArgument.den : Int) = 2 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 7505158618923446684454349117915807166820721 : Int) - (Nat.log2 1701301249461360788202647913398418025000000 : Int)) = 2
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS003G033082P00LogArgument (2) he hBridge42 hBridge46
theorem q11EdgeS003G033082P00LogDown_exact : rdn (q11EdgeS003G033082P00LogArgument / pow2z q11EdgeS003G033082P00LogK) = q11EdgeS003G033082P00LogDown := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS003G033082P00LogK = pow2z (2 : Int) := by simp only [q11EdgeS003G033082P00LogK]
  have hBridge8 : pow2z q11EdgeS003G033082P00LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G033082P00LogArgument = N3.frac (7505158618923446684454349117915807166820721) (1701301249461360788202647913398418025000000) := rfl
  have hInt10 : (1701301249461360788202647913398418025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (6805204997845443152810591653593672100000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7505158618923446684454349117915807166820721 : Int) * 1 * (6805204997845443152810591653593672100000000 : Int) = (7505158618923446684454349117915807166820721 : Int) * 1701301249461360788202647913398418025000000 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS003G033082P00LogArgument / pow2z q11EdgeS003G033082P00LogK) = N3.frac (7505158618923446684454349117915807166820721) (6805204997845443152810591653593672100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (6805204997845443152810591653593672100000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (1212602584701 : Int) * 6805204997845443152810591653593672100000000 ≤ (7505158618923446684454349117915807166820721 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2047437543865681165454478834107183375946496 rfl
  have hInt18 : (7505158618923446684454349117915807166820721 : Int) * 1099511627776 < ((1212602584701 : Int)+1) * 6805204997845443152810591653593672100000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4757767453979761987356112819486488724053503 rfl
  have hBridge19 : (rdn (q11EdgeS003G033082P00LogArgument / pow2z q11EdgeS003G033082P00LogK)) = N3.frac (1212602584701) 1099511627776 := root129_rdn_cert (1212602584701 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS003G033082P00LogDown = N3.frac (1212602584701) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1212602584701 : Int) * 1099511627776 = (1212602584701 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS003G033082P00LogArgument / pow2z q11EdgeS003G033082P00LogK)) = q11EdgeS003G033082P00LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS003G033082P00LogUp_exact : rup (q11EdgeS003G033082P00LogArgument / pow2z q11EdgeS003G033082P00LogK) = q11EdgeS003G033082P00LogUp := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS003G033082P00LogK = pow2z (2 : Int) := by simp only [q11EdgeS003G033082P00LogK]
  have hBridge8 : pow2z q11EdgeS003G033082P00LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G033082P00LogArgument = N3.frac (7505158618923446684454349117915807166820721) (1701301249461360788202647913398418025000000) := rfl
  have hInt10 : (1701301249461360788202647913398418025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (6805204997845443152810591653593672100000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7505158618923446684454349117915807166820721 : Int) * 1 * (6805204997845443152810591653593672100000000 : Int) = (7505158618923446684454349117915807166820721 : Int) * 1701301249461360788202647913398418025000000 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS003G033082P00LogArgument / pow2z q11EdgeS003G033082P00LogK) = N3.frac (7505158618923446684454349117915807166820721) (6805204997845443152810591653593672100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (6805204997845443152810591653593672100000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((1212602584702 : Int)-1) * 6805204997845443152810591653593672100000000 < (7505158618923446684454349117915807166820721 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2047437543865681165454478834107183375946495 rfl
  have hInt18 : (7505158618923446684454349117915807166820721 : Int) * 1099511627776 ≤ (1212602584702 : Int) * 6805204997845443152810591653593672100000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4757767453979761987356112819486488724053504 rfl
  have hBridge19 : (rup (q11EdgeS003G033082P00LogArgument / pow2z q11EdgeS003G033082P00LogK)) = N3.frac (1212602584702) 1099511627776 := root129_rup_cert (1212602584702 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS003G033082P00LogUp = N3.frac (606301292351) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1212602584702 : Int) * 549755813888 = (606301292351 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS003G033082P00LogArgument / pow2z q11EdgeS003G033082P00LogK)) = q11EdgeS003G033082P00LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS003G033082P00LogY_exact : logCoordinate q11EdgeS003G033082P00LogDown = q11EdgeS003G033082P00LogY := by
  have hBridge1 : q11EdgeS003G033082P00LogDown = N3.frac (1212602584701) (1099511627776) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((1212602584701 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (113090956925 : Int) * 1099511627776 * 1 := rfl
  have hBridge7 : (q11EdgeS003G033082P00LogDown - (1 : Rat)) = N3.frac (113090956925) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((1212602584701 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (2312114212477 : Int) * 1099511627776 * 1 := rfl
  have hBridge13 : (q11EdgeS003G033082P00LogDown + (1 : Rat)) = N3.frac (2312114212477) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (2312114212477 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2312114212477 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (113090956925 : Int) * 1099511627776 * (2312114212477 : Int) = (113090956925 : Int) * 1099511627776 * (2312114212477 : Int) := rfl
  have hBridge19 : ((q11EdgeS003G033082P00LogDown - (1 : Rat)) / (q11EdgeS003G033082P00LogDown + (1 : Rat))) = N3.frac (113090956925) (2312114212477) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS003G033082P00LogDown = ((q11EdgeS003G033082P00LogDown - (1 : Rat)) / (q11EdgeS003G033082P00LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS003G033082P00LogDown = N3.frac (113090956925) (2312114212477) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS003G033082P00LogY = N3.frac (113090956925) (2312114212477) := rfl
  have hInt23 : (2312114212477 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (2312114212477 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (113090956925 : Int) * 2312114212477 = (113090956925 : Int) * 2312114212477 := rfl
  have hBridge26 : logCoordinate q11EdgeS003G033082P00LogDown = q11EdgeS003G033082P00LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS003G033082P00LogH0 : Rat := ((3028117794594490148199273526791402150217748199777590332384222124960471612878278799003701301053327312938872640262786176121383132 : Rat) / 3025701410149195517202418989387689734406143622675394420869493833243975828630013312337626587882893117760335664255094603716933757)
def q11EdgeS003G033082P00LogH1 : Rat := ((188934067150999833130649716765878781971239355249906213163483247031636262987289822931907473359434575911 : Rat) / 565988361805172351840344220069986042388107392243519198066299767762568351256718093655497291215125099733)
def q11EdgeS003G033082P00LogH2 : Rat := ((106055167788758097131981581753395299639823312310723929241352906615212282617952 : Rat) / 529369528375086372144933013272701541313338111534885757097111356036444626980385)
def q11EdgeS003G033082P00LogH3 : Rat := ((2834531436926632096091106011145921745418898178361759 : Rat) / 19804795750801986996627202311989034452991325574079813)
def q11EdgeS003G033082P00LogH4 : Rat := ((58919699527763426776331444 : Rat) / 529241341022275652345077371)
def q11EdgeS003G033082P00LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS003G033082P00LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS003G033082P00LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS003G033082P00LogP1 : Rat := ((12789564538212205455625 : Rat) / 5345872131538137902475529)
def q11EdgeS003G033082P00LogP2 : Rat := ((163572961077095184184108296407897013844140625 : Rat) / 28578348846756113992247045183245359961026443829841)
def q11EdgeS003G033082P00LogP3 : Rat := ((2092026942401981926424945305201314426340696333256029044064697265625 : Rat) / 152776198665248592249619917250418915241944620933588963087189424541542460889)
def q11EdgeS003G033082P00LogP4 : Rat := ((26756113595528896117613593800592338683970732540228452103546254009217048691479644775390625 : Rat) / 816722022806886510592127301688291547457586424593822796632467197348583479446923656068538659762085281)
def q11EdgeS003G033082P00LogP5 : Rat := ((342199041621753838416410162822283904487146042551704791625010866639244213599855254335266160672631168365478515625 : Rat) / 4366091500936790068113158714845151131899197146717740867055546656917714038427147636850832017147031915960080323600425113588649)
def q11EdgeS003G033082P00LogP6 : Rat := ((4376576727735785404717684107887435168075565294501121442327518526761206148479163013631892957010359230211811600388951361179351806640625 : Rat) / 23340566878603505740054085295288292590202591263417848125091987478545099230442021091155927732747219766164498589520683075544462980177112817714094670321)
theorem q11EdgeS003G033082P00LogH6_exact : hsum (q11EdgeS003G033082P00LogY ^ 2) 6 0 = q11EdgeS003G033082P00LogH6 := by
  have hBridge1 : q11EdgeS003G033082P00LogY = N3.frac (113090956925) (2312114212477) := rfl
  have hInt2 : (2312114212477 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2312114212477 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5345872131538137902475529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (113090956925 : Int) * (113090956925 : Int) * (5345872131538137902475529 : Int) = (12789564538212205455625 : Int) * 2312114212477 * 2312114212477 := rfl
  have hBridge6 : (q11EdgeS003G033082P00LogY * q11EdgeS003G033082P00LogY) = N3.frac (12789564538212205455625) (5345872131538137902475529) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G033082P00LogY ^ 2) = (q11EdgeS003G033082P00LogY * q11EdgeS003G033082P00LogY) := pow_two q11EdgeS003G033082P00LogY
  have hBridge8 : (q11EdgeS003G033082P00LogY ^ 2) = N3.frac (12789564538212205455625) (5345872131538137902475529) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G033082P00LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS003G033082P00LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS003G033082P00LogH5_exact : hsum (q11EdgeS003G033082P00LogY ^ 2) 5 1 = q11EdgeS003G033082P00LogH5 := by
  have hBridge1 : q11EdgeS003G033082P00LogY = N3.frac (113090956925) (2312114212477) := rfl
  have hInt2 : (2312114212477 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2312114212477 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5345872131538137902475529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (113090956925 : Int) * (113090956925 : Int) * (5345872131538137902475529 : Int) = (12789564538212205455625 : Int) * 2312114212477 * 2312114212477 := rfl
  have hBridge6 : (q11EdgeS003G033082P00LogY * q11EdgeS003G033082P00LogY) = N3.frac (12789564538212205455625) (5345872131538137902475529) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G033082P00LogY ^ 2) = (q11EdgeS003G033082P00LogY * q11EdgeS003G033082P00LogY) := pow_two q11EdgeS003G033082P00LogY
  have hBridge8 : (q11EdgeS003G033082P00LogY ^ 2) = N3.frac (12789564538212205455625) (5345872131538137902475529) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G033082P00LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G033082P00LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (5345872131538137902475529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (12789564538212205455625 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 5345872131538137902475529 * 1 := rfl
  have hBridge23 : ((q11EdgeS003G033082P00LogY ^ 2) * q11EdgeS003G033082P00LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS003G033082P00LogY ^ 2) * q11EdgeS003G033082P00LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS003G033082P00LogY ^ 2) * q11EdgeS003G033082P00LogH6)) = q11EdgeS003G033082P00LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G033082P00LogY ^ 2) 5 0 q11EdgeS003G033082P00LogH6 q11EdgeS003G033082P00LogH5 q11EdgeS003G033082P00LogH6_exact hBridge32
theorem q11EdgeS003G033082P00LogH4_exact : hsum (q11EdgeS003G033082P00LogY ^ 2) 4 2 = q11EdgeS003G033082P00LogH4 := by
  have hBridge1 : q11EdgeS003G033082P00LogY = N3.frac (113090956925) (2312114212477) := rfl
  have hInt2 : (2312114212477 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2312114212477 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5345872131538137902475529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (113090956925 : Int) * (113090956925 : Int) * (5345872131538137902475529 : Int) = (12789564538212205455625 : Int) * 2312114212477 * 2312114212477 := rfl
  have hBridge6 : (q11EdgeS003G033082P00LogY * q11EdgeS003G033082P00LogY) = N3.frac (12789564538212205455625) (5345872131538137902475529) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G033082P00LogY ^ 2) = (q11EdgeS003G033082P00LogY * q11EdgeS003G033082P00LogY) := pow_two q11EdgeS003G033082P00LogY
  have hBridge8 : (q11EdgeS003G033082P00LogY ^ 2) = N3.frac (12789564538212205455625) (5345872131538137902475529) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G033082P00LogH4 = N3.frac (58919699527763426776331444) (529241341022275652345077371) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G033082P00LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (5345872131538137902475529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (58804593446919516927230819 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (12789564538212205455625 : Int) * (1 : Int) * (58804593446919516927230819 : Int) = (12789564538212205455625 : Int) * 5345872131538137902475529 * 11 := rfl
  have hBridge23 : ((q11EdgeS003G033082P00LogY ^ 2) * q11EdgeS003G033082P00LogH5) = N3.frac (12789564538212205455625) (58804593446919516927230819) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (58804593446919516927230819 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (529241341022275652345077371 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 58804593446919516927230819 + (12789564538212205455625 : Int) * 9) * (529241341022275652345077371 : Int) = (58919699527763426776331444 : Int) * 9 * 58804593446919516927230819 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS003G033082P00LogY ^ 2) * q11EdgeS003G033082P00LogH5)) = N3.frac (58919699527763426776331444) (529241341022275652345077371) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (529241341022275652345077371 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (529241341022275652345077371 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (58919699527763426776331444 : Int) * 529241341022275652345077371 = (58919699527763426776331444 : Int) * 529241341022275652345077371 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS003G033082P00LogY ^ 2) * q11EdgeS003G033082P00LogH5)) = q11EdgeS003G033082P00LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G033082P00LogY ^ 2) 4 1 q11EdgeS003G033082P00LogH5 q11EdgeS003G033082P00LogH4 q11EdgeS003G033082P00LogH5_exact hBridge32
theorem q11EdgeS003G033082P00LogH3_exact : hsum (q11EdgeS003G033082P00LogY ^ 2) 3 3 = q11EdgeS003G033082P00LogH3 := by
  have hBridge1 : q11EdgeS003G033082P00LogY = N3.frac (113090956925) (2312114212477) := rfl
  have hInt2 : (2312114212477 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2312114212477 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5345872131538137902475529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (113090956925 : Int) * (113090956925 : Int) * (5345872131538137902475529 : Int) = (12789564538212205455625 : Int) * 2312114212477 * 2312114212477 := rfl
  have hBridge6 : (q11EdgeS003G033082P00LogY * q11EdgeS003G033082P00LogY) = N3.frac (12789564538212205455625) (5345872131538137902475529) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G033082P00LogY ^ 2) = (q11EdgeS003G033082P00LogY * q11EdgeS003G033082P00LogY) := pow_two q11EdgeS003G033082P00LogY
  have hBridge8 : (q11EdgeS003G033082P00LogY ^ 2) = N3.frac (12789564538212205455625) (5345872131538137902475529) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G033082P00LogH3 = N3.frac (2834531436926632096091106011145921745418898178361759) (19804795750801986996627202311989034452991325574079813) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G033082P00LogH4 = N3.frac (58919699527763426776331444) (529241341022275652345077371) := rfl
  have hInt19 : (5345872131538137902475529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (529241341022275652345077371 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (2829256535828855285232457473141290636141617939154259 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (12789564538212205455625 : Int) * (58919699527763426776331444 : Int) * (2829256535828855285232457473141290636141617939154259 : Int) = (753557299682401551235505429233015611040034172500 : Int) * 5345872131538137902475529 * 529241341022275652345077371 := rfl
  have hBridge23 : ((q11EdgeS003G033082P00LogY ^ 2) * q11EdgeS003G033082P00LogH4) = N3.frac (753557299682401551235505429233015611040034172500) (2829256535828855285232457473141290636141617939154259) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2829256535828855285232457473141290636141617939154259 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (19804795750801986996627202311989034452991325574079813 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 2829256535828855285232457473141290636141617939154259 + (753557299682401551235505429233015611040034172500 : Int) * 7) * (19804795750801986996627202311989034452991325574079813 : Int) = (2834531436926632096091106011145921745418898178361759 : Int) * 7 * 2829256535828855285232457473141290636141617939154259 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS003G033082P00LogY ^ 2) * q11EdgeS003G033082P00LogH4)) = N3.frac (2834531436926632096091106011145921745418898178361759) (19804795750801986996627202311989034452991325574079813) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (19804795750801986996627202311989034452991325574079813 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (19804795750801986996627202311989034452991325574079813 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (2834531436926632096091106011145921745418898178361759 : Int) * 19804795750801986996627202311989034452991325574079813 = (2834531436926632096091106011145921745418898178361759 : Int) * 19804795750801986996627202311989034452991325574079813 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS003G033082P00LogY ^ 2) * q11EdgeS003G033082P00LogH4)) = q11EdgeS003G033082P00LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G033082P00LogY ^ 2) 3 2 q11EdgeS003G033082P00LogH4 q11EdgeS003G033082P00LogH3 q11EdgeS003G033082P00LogH4_exact hBridge32
theorem q11EdgeS003G033082P00LogH2_exact : hsum (q11EdgeS003G033082P00LogY ^ 2) 2 4 = q11EdgeS003G033082P00LogH2 := by
  have hBridge1 : q11EdgeS003G033082P00LogY = N3.frac (113090956925) (2312114212477) := rfl
  have hInt2 : (2312114212477 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2312114212477 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5345872131538137902475529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (113090956925 : Int) * (113090956925 : Int) * (5345872131538137902475529 : Int) = (12789564538212205455625 : Int) * 2312114212477 * 2312114212477 := rfl
  have hBridge6 : (q11EdgeS003G033082P00LogY * q11EdgeS003G033082P00LogY) = N3.frac (12789564538212205455625) (5345872131538137902475529) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G033082P00LogY ^ 2) = (q11EdgeS003G033082P00LogY * q11EdgeS003G033082P00LogY) := pow_two q11EdgeS003G033082P00LogY
  have hBridge8 : (q11EdgeS003G033082P00LogY ^ 2) = N3.frac (12789564538212205455625) (5345872131538137902475529) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G033082P00LogH2 = N3.frac (106055167788758097131981581753395299639823312310723929241352906615212282617952) (529369528375086372144933013272701541313338111534885757097111356036444626980385) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G033082P00LogH3 = N3.frac (2834531436926632096091106011145921745418898178361759) (19804795750801986996627202311989034452991325574079813) := rfl
  have hInt19 : (5345872131538137902475529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (19804795750801986996627202311989034452991325574079813 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (105873905675017274428986602654540308262667622306977151419422271207288925396077 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (12789564538212205455625 : Int) * (2834531436926632096091106011145921745418898178361759 : Int) * (105873905675017274428986602654540308262667622306977151419422271207288925396077 : Int) = (36252422748164540598995819770998275431138000749355564386127081584671444375 : Int) * 5345872131538137902475529 * 19804795750801986996627202311989034452991325574079813 := rfl
  have hBridge23 : ((q11EdgeS003G033082P00LogY ^ 2) * q11EdgeS003G033082P00LogH3) = N3.frac (36252422748164540598995819770998275431138000749355564386127081584671444375) (105873905675017274428986602654540308262667622306977151419422271207288925396077) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (105873905675017274428986602654540308262667622306977151419422271207288925396077 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (529369528375086372144933013272701541313338111534885757097111356036444626980385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 105873905675017274428986602654540308262667622306977151419422271207288925396077 + (36252422748164540598995819770998275431138000749355564386127081584671444375 : Int) * 5) * (529369528375086372144933013272701541313338111534885757097111356036444626980385 : Int) = (106055167788758097131981581753395299639823312310723929241352906615212282617952 : Int) * 5 * 105873905675017274428986602654540308262667622306977151419422271207288925396077 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS003G033082P00LogY ^ 2) * q11EdgeS003G033082P00LogH3)) = N3.frac (106055167788758097131981581753395299639823312310723929241352906615212282617952) (529369528375086372144933013272701541313338111534885757097111356036444626980385) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (529369528375086372144933013272701541313338111534885757097111356036444626980385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (529369528375086372144933013272701541313338111534885757097111356036444626980385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (106055167788758097131981581753395299639823312310723929241352906615212282617952 : Int) * 529369528375086372144933013272701541313338111534885757097111356036444626980385 = (106055167788758097131981581753395299639823312310723929241352906615212282617952 : Int) * 529369528375086372144933013272701541313338111534885757097111356036444626980385 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS003G033082P00LogY ^ 2) * q11EdgeS003G033082P00LogH3)) = q11EdgeS003G033082P00LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G033082P00LogY ^ 2) 2 3 q11EdgeS003G033082P00LogH3 q11EdgeS003G033082P00LogH2 q11EdgeS003G033082P00LogH3_exact hBridge32
theorem q11EdgeS003G033082P00LogH1_exact : hsum (q11EdgeS003G033082P00LogY ^ 2) 1 5 = q11EdgeS003G033082P00LogH1 := by
  have hBridge1 : q11EdgeS003G033082P00LogY = N3.frac (113090956925) (2312114212477) := rfl
  have hInt2 : (2312114212477 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2312114212477 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5345872131538137902475529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (113090956925 : Int) * (113090956925 : Int) * (5345872131538137902475529 : Int) = (12789564538212205455625 : Int) * 2312114212477 * 2312114212477 := rfl
  have hBridge6 : (q11EdgeS003G033082P00LogY * q11EdgeS003G033082P00LogY) = N3.frac (12789564538212205455625) (5345872131538137902475529) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G033082P00LogY ^ 2) = (q11EdgeS003G033082P00LogY * q11EdgeS003G033082P00LogY) := pow_two q11EdgeS003G033082P00LogY
  have hBridge8 : (q11EdgeS003G033082P00LogY ^ 2) = N3.frac (12789564538212205455625) (5345872131538137902475529) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G033082P00LogH1 = N3.frac (188934067150999833130649716765878781971239355249906213163483247031636262987289822931907473359434575911) (565988361805172351840344220069986042388107392243519198066299767762568351256718093655497291215125099733) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G033082P00LogH2 = N3.frac (106055167788758097131981581753395299639823312310723929241352906615212282617952) (529369528375086372144933013272701541313338111534885757097111356036444626980385) := rfl
  have hInt19 : (5345872131538137902475529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (529369528375086372144933013272701541313338111534885757097111356036444626980385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (565988361805172351840344220069986042388107392243519198066299767762568351256718093655497291215125099733 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (12789564538212205455625 : Int) * (106055167788758097131981581753395299639823312310723929241352906615212282617952 : Int) * (565988361805172351840344220069986042388107392243519198066299767762568351256718093655497291215125099733 : Int) = (271279882609049183868310075883434508536891168733147141383324444113479235050458380075042954392876000 : Int) * 5345872131538137902475529 * 529369528375086372144933013272701541313338111534885757097111356036444626980385 := rfl
  have hBridge23 : ((q11EdgeS003G033082P00LogY ^ 2) * q11EdgeS003G033082P00LogH2) = N3.frac (271279882609049183868310075883434508536891168733147141383324444113479235050458380075042954392876000) (565988361805172351840344220069986042388107392243519198066299767762568351256718093655497291215125099733) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (565988361805172351840344220069986042388107392243519198066299767762568351256718093655497291215125099733 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (565988361805172351840344220069986042388107392243519198066299767762568351256718093655497291215125099733 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 565988361805172351840344220069986042388107392243519198066299767762568351256718093655497291215125099733 + (271279882609049183868310075883434508536891168733147141383324444113479235050458380075042954392876000 : Int) * 3) * (565988361805172351840344220069986042388107392243519198066299767762568351256718093655497291215125099733 : Int) = (188934067150999833130649716765878781971239355249906213163483247031636262987289822931907473359434575911 : Int) * 3 * 565988361805172351840344220069986042388107392243519198066299767762568351256718093655497291215125099733 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS003G033082P00LogY ^ 2) * q11EdgeS003G033082P00LogH2)) = N3.frac (188934067150999833130649716765878781971239355249906213163483247031636262987289822931907473359434575911) (565988361805172351840344220069986042388107392243519198066299767762568351256718093655497291215125099733) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (565988361805172351840344220069986042388107392243519198066299767762568351256718093655497291215125099733 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (565988361805172351840344220069986042388107392243519198066299767762568351256718093655497291215125099733 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (188934067150999833130649716765878781971239355249906213163483247031636262987289822931907473359434575911 : Int) * 565988361805172351840344220069986042388107392243519198066299767762568351256718093655497291215125099733 = (188934067150999833130649716765878781971239355249906213163483247031636262987289822931907473359434575911 : Int) * 565988361805172351840344220069986042388107392243519198066299767762568351256718093655497291215125099733 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS003G033082P00LogY ^ 2) * q11EdgeS003G033082P00LogH2)) = q11EdgeS003G033082P00LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G033082P00LogY ^ 2) 1 4 q11EdgeS003G033082P00LogH2 q11EdgeS003G033082P00LogH1 q11EdgeS003G033082P00LogH2_exact hBridge32
theorem q11EdgeS003G033082P00LogH0_exact : hsum (q11EdgeS003G033082P00LogY ^ 2) 0 6 = q11EdgeS003G033082P00LogH0 := by
  have hBridge1 : q11EdgeS003G033082P00LogY = N3.frac (113090956925) (2312114212477) := rfl
  have hInt2 : (2312114212477 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2312114212477 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5345872131538137902475529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (113090956925 : Int) * (113090956925 : Int) * (5345872131538137902475529 : Int) = (12789564538212205455625 : Int) * 2312114212477 * 2312114212477 := rfl
  have hBridge6 : (q11EdgeS003G033082P00LogY * q11EdgeS003G033082P00LogY) = N3.frac (12789564538212205455625) (5345872131538137902475529) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G033082P00LogY ^ 2) = (q11EdgeS003G033082P00LogY * q11EdgeS003G033082P00LogY) := pow_two q11EdgeS003G033082P00LogY
  have hBridge8 : (q11EdgeS003G033082P00LogY ^ 2) = N3.frac (12789564538212205455625) (5345872131538137902475529) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G033082P00LogH0 = N3.frac (3028117794594490148199273526791402150217748199777590332384222124960471612878278799003701301053327312938872640262786176121383132) (3025701410149195517202418989387689734406143622675394420869493833243975828630013312337626587882893117760335664255094603716933757) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G033082P00LogH1 = N3.frac (188934067150999833130649716765878781971239355249906213163483247031636262987289822931907473359434575911) (565988361805172351840344220069986042388107392243519198066299767762568351256718093655497291215125099733) := rfl
  have hInt19 : (5345872131538137902475529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (565988361805172351840344220069986042388107392243519198066299767762568351256718093655497291215125099733 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (3025701410149195517202418989387689734406143622675394420869493833243975828630013312337626587882893117760335664255094603716933757 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (12789564538212205455625 : Int) * (188934067150999833130649716765878781971239355249906213163483247031636262987289822931907473359434575911 : Int) * (3025701410149195517202418989387689734406143622675394420869493833243975828630013312337626587882893117760335664255094603716933757 : Int) = (2416384445294630996854537403712415811604577102195911514728291716495784248265486666074713170434195178536976007691572404449375 : Int) * 5345872131538137902475529 * 565988361805172351840344220069986042388107392243519198066299767762568351256718093655497291215125099733 := rfl
  have hBridge23 : ((q11EdgeS003G033082P00LogY ^ 2) * q11EdgeS003G033082P00LogH1) = N3.frac (2416384445294630996854537403712415811604577102195911514728291716495784248265486666074713170434195178536976007691572404449375) (3025701410149195517202418989387689734406143622675394420869493833243975828630013312337626587882893117760335664255094603716933757) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (3025701410149195517202418989387689734406143622675394420869493833243975828630013312337626587882893117760335664255094603716933757 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (3025701410149195517202418989387689734406143622675394420869493833243975828630013312337626587882893117760335664255094603716933757 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 3025701410149195517202418989387689734406143622675394420869493833243975828630013312337626587882893117760335664255094603716933757 + (2416384445294630996854537403712415811604577102195911514728291716495784248265486666074713170434195178536976007691572404449375 : Int) * 1) * (3025701410149195517202418989387689734406143622675394420869493833243975828630013312337626587882893117760335664255094603716933757 : Int) = (3028117794594490148199273526791402150217748199777590332384222124960471612878278799003701301053327312938872640262786176121383132 : Int) * 1 * 3025701410149195517202418989387689734406143622675394420869493833243975828630013312337626587882893117760335664255094603716933757 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS003G033082P00LogY ^ 2) * q11EdgeS003G033082P00LogH1)) = N3.frac (3028117794594490148199273526791402150217748199777590332384222124960471612878278799003701301053327312938872640262786176121383132) (3025701410149195517202418989387689734406143622675394420869493833243975828630013312337626587882893117760335664255094603716933757) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (3025701410149195517202418989387689734406143622675394420869493833243975828630013312337626587882893117760335664255094603716933757 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (3025701410149195517202418989387689734406143622675394420869493833243975828630013312337626587882893117760335664255094603716933757 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (3028117794594490148199273526791402150217748199777590332384222124960471612878278799003701301053327312938872640262786176121383132 : Int) * 3025701410149195517202418989387689734406143622675394420869493833243975828630013312337626587882893117760335664255094603716933757 = (3028117794594490148199273526791402150217748199777590332384222124960471612878278799003701301053327312938872640262786176121383132 : Int) * 3025701410149195517202418989387689734406143622675394420869493833243975828630013312337626587882893117760335664255094603716933757 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS003G033082P00LogY ^ 2) * q11EdgeS003G033082P00LogH1)) = q11EdgeS003G033082P00LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G033082P00LogY ^ 2) 0 5 q11EdgeS003G033082P00LogH1 q11EdgeS003G033082P00LogH0 q11EdgeS003G033082P00LogH1_exact hBridge32
theorem q11EdgeS003G033082P00LogP0_exact : (q11EdgeS003G033082P00LogY ^ 2) ^ (0 : Nat) = q11EdgeS003G033082P00LogP0 := by
  have hBridge1 : q11EdgeS003G033082P00LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS003G033082P00LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS003G033082P00LogP1_exact : (q11EdgeS003G033082P00LogY ^ 2) ^ (1 : Nat) = q11EdgeS003G033082P00LogP1 := by
  have hBridge1 : q11EdgeS003G033082P00LogP1 = N3.frac (12789564538212205455625) (5345872131538137902475529) := rfl
  have hBridge2 : q11EdgeS003G033082P00LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS003G033082P00LogY = N3.frac (113090956925) (2312114212477) := rfl
  have hInt4 : (2312114212477 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2312114212477 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5345872131538137902475529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (113090956925 : Int) * (113090956925 : Int) * (5345872131538137902475529 : Int) = (12789564538212205455625 : Int) * 2312114212477 * 2312114212477 := rfl
  have hBridge8 : (q11EdgeS003G033082P00LogY * q11EdgeS003G033082P00LogY) = N3.frac (12789564538212205455625) (5345872131538137902475529) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G033082P00LogY ^ 2) = (q11EdgeS003G033082P00LogY * q11EdgeS003G033082P00LogY) := pow_two q11EdgeS003G033082P00LogY
  have hBridge10 : (q11EdgeS003G033082P00LogY ^ 2) = N3.frac (12789564538212205455625) (5345872131538137902475529) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5345872131538137902475529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (5345872131538137902475529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (12789564538212205455625 : Int) * (5345872131538137902475529 : Int) = (12789564538212205455625 : Int) * 1 * 5345872131538137902475529 := rfl
  have hBridge15 : (q11EdgeS003G033082P00LogP0 * (q11EdgeS003G033082P00LogY ^ 2)) = N3.frac (12789564538212205455625) (5345872131538137902475529) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (5345872131538137902475529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (5345872131538137902475529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (12789564538212205455625 : Int) * 5345872131538137902475529 = (12789564538212205455625 : Int) * 5345872131538137902475529 := rfl
  have hBridge19 : (q11EdgeS003G033082P00LogP0 * (q11EdgeS003G033082P00LogY ^ 2)) = q11EdgeS003G033082P00LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G033082P00LogY ^ 2) 0 q11EdgeS003G033082P00LogP0 q11EdgeS003G033082P00LogP1 q11EdgeS003G033082P00LogP0_exact hBridge19
theorem q11EdgeS003G033082P00LogP2_exact : (q11EdgeS003G033082P00LogY ^ 2) ^ (2 : Nat) = q11EdgeS003G033082P00LogP2 := by
  have hBridge1 : q11EdgeS003G033082P00LogP2 = N3.frac (163572961077095184184108296407897013844140625) (28578348846756113992247045183245359961026443829841) := rfl
  have hBridge2 : q11EdgeS003G033082P00LogP1 = N3.frac (12789564538212205455625) (5345872131538137902475529) := rfl
  have hBridge3 : q11EdgeS003G033082P00LogY = N3.frac (113090956925) (2312114212477) := rfl
  have hInt4 : (2312114212477 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2312114212477 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5345872131538137902475529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (113090956925 : Int) * (113090956925 : Int) * (5345872131538137902475529 : Int) = (12789564538212205455625 : Int) * 2312114212477 * 2312114212477 := rfl
  have hBridge8 : (q11EdgeS003G033082P00LogY * q11EdgeS003G033082P00LogY) = N3.frac (12789564538212205455625) (5345872131538137902475529) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G033082P00LogY ^ 2) = (q11EdgeS003G033082P00LogY * q11EdgeS003G033082P00LogY) := pow_two q11EdgeS003G033082P00LogY
  have hBridge10 : (q11EdgeS003G033082P00LogY ^ 2) = N3.frac (12789564538212205455625) (5345872131538137902475529) := hBridge9.trans hBridge8
  have hInt11 : (5345872131538137902475529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5345872131538137902475529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (28578348846756113992247045183245359961026443829841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (12789564538212205455625 : Int) * (12789564538212205455625 : Int) * (28578348846756113992247045183245359961026443829841 : Int) = (163572961077095184184108296407897013844140625 : Int) * 5345872131538137902475529 * 5345872131538137902475529 := rfl
  have hBridge15 : (q11EdgeS003G033082P00LogP1 * (q11EdgeS003G033082P00LogY ^ 2)) = N3.frac (163572961077095184184108296407897013844140625) (28578348846756113992247045183245359961026443829841) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (28578348846756113992247045183245359961026443829841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (28578348846756113992247045183245359961026443829841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (163572961077095184184108296407897013844140625 : Int) * 28578348846756113992247045183245359961026443829841 = (163572961077095184184108296407897013844140625 : Int) * 28578348846756113992247045183245359961026443829841 := rfl
  have hBridge19 : (q11EdgeS003G033082P00LogP1 * (q11EdgeS003G033082P00LogY ^ 2)) = q11EdgeS003G033082P00LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G033082P00LogY ^ 2) 1 q11EdgeS003G033082P00LogP1 q11EdgeS003G033082P00LogP2 q11EdgeS003G033082P00LogP1_exact hBridge19
theorem q11EdgeS003G033082P00LogP3_exact : (q11EdgeS003G033082P00LogY ^ 2) ^ (3 : Nat) = q11EdgeS003G033082P00LogP3 := by
  have hBridge1 : q11EdgeS003G033082P00LogP3 = N3.frac (2092026942401981926424945305201314426340696333256029044064697265625) (152776198665248592249619917250418915241944620933588963087189424541542460889) := rfl
  have hBridge2 : q11EdgeS003G033082P00LogP2 = N3.frac (163572961077095184184108296407897013844140625) (28578348846756113992247045183245359961026443829841) := rfl
  have hBridge3 : q11EdgeS003G033082P00LogY = N3.frac (113090956925) (2312114212477) := rfl
  have hInt4 : (2312114212477 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2312114212477 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5345872131538137902475529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (113090956925 : Int) * (113090956925 : Int) * (5345872131538137902475529 : Int) = (12789564538212205455625 : Int) * 2312114212477 * 2312114212477 := rfl
  have hBridge8 : (q11EdgeS003G033082P00LogY * q11EdgeS003G033082P00LogY) = N3.frac (12789564538212205455625) (5345872131538137902475529) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G033082P00LogY ^ 2) = (q11EdgeS003G033082P00LogY * q11EdgeS003G033082P00LogY) := pow_two q11EdgeS003G033082P00LogY
  have hBridge10 : (q11EdgeS003G033082P00LogY ^ 2) = N3.frac (12789564538212205455625) (5345872131538137902475529) := hBridge9.trans hBridge8
  have hInt11 : (28578348846756113992247045183245359961026443829841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5345872131538137902475529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (152776198665248592249619917250418915241944620933588963087189424541542460889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (163572961077095184184108296407897013844140625 : Int) * (12789564538212205455625 : Int) * (152776198665248592249619917250418915241944620933588963087189424541542460889 : Int) = (2092026942401981926424945305201314426340696333256029044064697265625 : Int) * 28578348846756113992247045183245359961026443829841 * 5345872131538137902475529 := rfl
  have hBridge15 : (q11EdgeS003G033082P00LogP2 * (q11EdgeS003G033082P00LogY ^ 2)) = N3.frac (2092026942401981926424945305201314426340696333256029044064697265625) (152776198665248592249619917250418915241944620933588963087189424541542460889) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (152776198665248592249619917250418915241944620933588963087189424541542460889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (152776198665248592249619917250418915241944620933588963087189424541542460889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (2092026942401981926424945305201314426340696333256029044064697265625 : Int) * 152776198665248592249619917250418915241944620933588963087189424541542460889 = (2092026942401981926424945305201314426340696333256029044064697265625 : Int) * 152776198665248592249619917250418915241944620933588963087189424541542460889 := rfl
  have hBridge19 : (q11EdgeS003G033082P00LogP2 * (q11EdgeS003G033082P00LogY ^ 2)) = q11EdgeS003G033082P00LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G033082P00LogY ^ 2) 2 q11EdgeS003G033082P00LogP2 q11EdgeS003G033082P00LogP3 q11EdgeS003G033082P00LogP2_exact hBridge19
theorem q11EdgeS003G033082P00LogP4_exact : (q11EdgeS003G033082P00LogY ^ 2) ^ (4 : Nat) = q11EdgeS003G033082P00LogP4 := by
  have hBridge1 : q11EdgeS003G033082P00LogP4 = N3.frac (26756113595528896117613593800592338683970732540228452103546254009217048691479644775390625) (816722022806886510592127301688291547457586424593822796632467197348583479446923656068538659762085281) := rfl
  have hBridge2 : q11EdgeS003G033082P00LogP3 = N3.frac (2092026942401981926424945305201314426340696333256029044064697265625) (152776198665248592249619917250418915241944620933588963087189424541542460889) := rfl
  have hBridge3 : q11EdgeS003G033082P00LogY = N3.frac (113090956925) (2312114212477) := rfl
  have hInt4 : (2312114212477 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2312114212477 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5345872131538137902475529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (113090956925 : Int) * (113090956925 : Int) * (5345872131538137902475529 : Int) = (12789564538212205455625 : Int) * 2312114212477 * 2312114212477 := rfl
  have hBridge8 : (q11EdgeS003G033082P00LogY * q11EdgeS003G033082P00LogY) = N3.frac (12789564538212205455625) (5345872131538137902475529) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G033082P00LogY ^ 2) = (q11EdgeS003G033082P00LogY * q11EdgeS003G033082P00LogY) := pow_two q11EdgeS003G033082P00LogY
  have hBridge10 : (q11EdgeS003G033082P00LogY ^ 2) = N3.frac (12789564538212205455625) (5345872131538137902475529) := hBridge9.trans hBridge8
  have hInt11 : (152776198665248592249619917250418915241944620933588963087189424541542460889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5345872131538137902475529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (816722022806886510592127301688291547457586424593822796632467197348583479446923656068538659762085281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (2092026942401981926424945305201314426340696333256029044064697265625 : Int) * (12789564538212205455625 : Int) * (816722022806886510592127301688291547457586424593822796632467197348583479446923656068538659762085281 : Int) = (26756113595528896117613593800592338683970732540228452103546254009217048691479644775390625 : Int) * 152776198665248592249619917250418915241944620933588963087189424541542460889 * 5345872131538137902475529 := rfl
  have hBridge15 : (q11EdgeS003G033082P00LogP3 * (q11EdgeS003G033082P00LogY ^ 2)) = N3.frac (26756113595528896117613593800592338683970732540228452103546254009217048691479644775390625) (816722022806886510592127301688291547457586424593822796632467197348583479446923656068538659762085281) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (816722022806886510592127301688291547457586424593822796632467197348583479446923656068538659762085281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (816722022806886510592127301688291547457586424593822796632467197348583479446923656068538659762085281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (26756113595528896117613593800592338683970732540228452103546254009217048691479644775390625 : Int) * 816722022806886510592127301688291547457586424593822796632467197348583479446923656068538659762085281 = (26756113595528896117613593800592338683970732540228452103546254009217048691479644775390625 : Int) * 816722022806886510592127301688291547457586424593822796632467197348583479446923656068538659762085281 := rfl
  have hBridge19 : (q11EdgeS003G033082P00LogP3 * (q11EdgeS003G033082P00LogY ^ 2)) = q11EdgeS003G033082P00LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G033082P00LogY ^ 2) 3 q11EdgeS003G033082P00LogP3 q11EdgeS003G033082P00LogP4 q11EdgeS003G033082P00LogP3_exact hBridge19
theorem q11EdgeS003G033082P00LogP5_exact : (q11EdgeS003G033082P00LogY ^ 2) ^ (5 : Nat) = q11EdgeS003G033082P00LogP5 := by
  have hBridge1 : q11EdgeS003G033082P00LogP5 = N3.frac (342199041621753838416410162822283904487146042551704791625010866639244213599855254335266160672631168365478515625) (4366091500936790068113158714845151131899197146717740867055546656917714038427147636850832017147031915960080323600425113588649) := rfl
  have hBridge2 : q11EdgeS003G033082P00LogP4 = N3.frac (26756113595528896117613593800592338683970732540228452103546254009217048691479644775390625) (816722022806886510592127301688291547457586424593822796632467197348583479446923656068538659762085281) := rfl
  have hBridge3 : q11EdgeS003G033082P00LogY = N3.frac (113090956925) (2312114212477) := rfl
  have hInt4 : (2312114212477 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2312114212477 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5345872131538137902475529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (113090956925 : Int) * (113090956925 : Int) * (5345872131538137902475529 : Int) = (12789564538212205455625 : Int) * 2312114212477 * 2312114212477 := rfl
  have hBridge8 : (q11EdgeS003G033082P00LogY * q11EdgeS003G033082P00LogY) = N3.frac (12789564538212205455625) (5345872131538137902475529) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G033082P00LogY ^ 2) = (q11EdgeS003G033082P00LogY * q11EdgeS003G033082P00LogY) := pow_two q11EdgeS003G033082P00LogY
  have hBridge10 : (q11EdgeS003G033082P00LogY ^ 2) = N3.frac (12789564538212205455625) (5345872131538137902475529) := hBridge9.trans hBridge8
  have hInt11 : (816722022806886510592127301688291547457586424593822796632467197348583479446923656068538659762085281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5345872131538137902475529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4366091500936790068113158714845151131899197146717740867055546656917714038427147636850832017147031915960080323600425113588649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (26756113595528896117613593800592338683970732540228452103546254009217048691479644775390625 : Int) * (12789564538212205455625 : Int) * (4366091500936790068113158714845151131899197146717740867055546656917714038427147636850832017147031915960080323600425113588649 : Int) = (342199041621753838416410162822283904487146042551704791625010866639244213599855254335266160672631168365478515625 : Int) * 816722022806886510592127301688291547457586424593822796632467197348583479446923656068538659762085281 * 5345872131538137902475529 := rfl
  have hBridge15 : (q11EdgeS003G033082P00LogP4 * (q11EdgeS003G033082P00LogY ^ 2)) = N3.frac (342199041621753838416410162822283904487146042551704791625010866639244213599855254335266160672631168365478515625) (4366091500936790068113158714845151131899197146717740867055546656917714038427147636850832017147031915960080323600425113588649) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (4366091500936790068113158714845151131899197146717740867055546656917714038427147636850832017147031915960080323600425113588649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (4366091500936790068113158714845151131899197146717740867055546656917714038427147636850832017147031915960080323600425113588649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (342199041621753838416410162822283904487146042551704791625010866639244213599855254335266160672631168365478515625 : Int) * 4366091500936790068113158714845151131899197146717740867055546656917714038427147636850832017147031915960080323600425113588649 = (342199041621753838416410162822283904487146042551704791625010866639244213599855254335266160672631168365478515625 : Int) * 4366091500936790068113158714845151131899197146717740867055546656917714038427147636850832017147031915960080323600425113588649 := rfl
  have hBridge19 : (q11EdgeS003G033082P00LogP4 * (q11EdgeS003G033082P00LogY ^ 2)) = q11EdgeS003G033082P00LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G033082P00LogY ^ 2) 4 q11EdgeS003G033082P00LogP4 q11EdgeS003G033082P00LogP5 q11EdgeS003G033082P00LogP4_exact hBridge19
theorem q11EdgeS003G033082P00LogP6_exact : (q11EdgeS003G033082P00LogY ^ 2) ^ (6 : Nat) = q11EdgeS003G033082P00LogP6 := by
  have hBridge1 : q11EdgeS003G033082P00LogP6 = N3.frac (4376576727735785404717684107887435168075565294501121442327518526761206148479163013631892957010359230211811600388951361179351806640625) (23340566878603505740054085295288292590202591263417848125091987478545099230442021091155927732747219766164498589520683075544462980177112817714094670321) := rfl
  have hBridge2 : q11EdgeS003G033082P00LogP5 = N3.frac (342199041621753838416410162822283904487146042551704791625010866639244213599855254335266160672631168365478515625) (4366091500936790068113158714845151131899197146717740867055546656917714038427147636850832017147031915960080323600425113588649) := rfl
  have hBridge3 : q11EdgeS003G033082P00LogY = N3.frac (113090956925) (2312114212477) := rfl
  have hInt4 : (2312114212477 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2312114212477 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5345872131538137902475529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (113090956925 : Int) * (113090956925 : Int) * (5345872131538137902475529 : Int) = (12789564538212205455625 : Int) * 2312114212477 * 2312114212477 := rfl
  have hBridge8 : (q11EdgeS003G033082P00LogY * q11EdgeS003G033082P00LogY) = N3.frac (12789564538212205455625) (5345872131538137902475529) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G033082P00LogY ^ 2) = (q11EdgeS003G033082P00LogY * q11EdgeS003G033082P00LogY) := pow_two q11EdgeS003G033082P00LogY
  have hBridge10 : (q11EdgeS003G033082P00LogY ^ 2) = N3.frac (12789564538212205455625) (5345872131538137902475529) := hBridge9.trans hBridge8
  have hInt11 : (4366091500936790068113158714845151131899197146717740867055546656917714038427147636850832017147031915960080323600425113588649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5345872131538137902475529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (23340566878603505740054085295288292590202591263417848125091987478545099230442021091155927732747219766164498589520683075544462980177112817714094670321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (342199041621753838416410162822283904487146042551704791625010866639244213599855254335266160672631168365478515625 : Int) * (12789564538212205455625 : Int) * (23340566878603505740054085295288292590202591263417848125091987478545099230442021091155927732747219766164498589520683075544462980177112817714094670321 : Int) = (4376576727735785404717684107887435168075565294501121442327518526761206148479163013631892957010359230211811600388951361179351806640625 : Int) * 4366091500936790068113158714845151131899197146717740867055546656917714038427147636850832017147031915960080323600425113588649 * 5345872131538137902475529 := rfl
  have hBridge15 : (q11EdgeS003G033082P00LogP5 * (q11EdgeS003G033082P00LogY ^ 2)) = N3.frac (4376576727735785404717684107887435168075565294501121442327518526761206148479163013631892957010359230211811600388951361179351806640625) (23340566878603505740054085295288292590202591263417848125091987478545099230442021091155927732747219766164498589520683075544462980177112817714094670321) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (23340566878603505740054085295288292590202591263417848125091987478545099230442021091155927732747219766164498589520683075544462980177112817714094670321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (23340566878603505740054085295288292590202591263417848125091987478545099230442021091155927732747219766164498589520683075544462980177112817714094670321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (4376576727735785404717684107887435168075565294501121442327518526761206148479163013631892957010359230211811600388951361179351806640625 : Int) * 23340566878603505740054085295288292590202591263417848125091987478545099230442021091155927732747219766164498589520683075544462980177112817714094670321 = (4376576727735785404717684107887435168075565294501121442327518526761206148479163013631892957010359230211811600388951361179351806640625 : Int) * 23340566878603505740054085295288292590202591263417848125091987478545099230442021091155927732747219766164498589520683075544462980177112817714094670321 := rfl
  have hBridge19 : (q11EdgeS003G033082P00LogP5 * (q11EdgeS003G033082P00LogY ^ 2)) = q11EdgeS003G033082P00LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G033082P00LogY ^ 2) 5 q11EdgeS003G033082P00LogP5 q11EdgeS003G033082P00LogP6 q11EdgeS003G033082P00LogP5_exact hBridge19
def q11EdgeS003G033082P00LogPositive : QI := ⟨((407973020059 : Rat) / 274877906944), ((815946040119 : Rat) / 549755813888)⟩
theorem q11EdgeS003G033082P00LogPositive_exact : logPos q11EdgeS003G033082P00LogArgument q11EdgeS003G033082P00LogK = q11EdgeS003G033082P00LogPositive := by
  refine q11LogPos082_exact q11EdgeS003G033082P00LogArgument q11EdgeS003G033082P00LogK q11EdgeS003G033082P00LogDown q11EdgeS003G033082P00LogUp q11EdgeS003G033082P00LogY q11EdgeS003G033082P00LogH0 q11EdgeS003G033082P00LogP6 q11EdgeS003G033082P00LogPositive
    q11EdgeS003G033082P00LogDown_exact q11EdgeS003G033082P00LogUp_exact q11EdgeS003G033082P00LogY_exact q11EdgeS003G033082P00LogH0_exact q11EdgeS003G033082P00LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G033082P00LogDown = N3.frac (1212602584701) (1099511627776) := rfl
  have hBridge5 : q11EdgeS003G033082P00LogUp = N3.frac (606301292351) (549755813888) := rfl
  have hBridge6 : q11EdgeS003G033082P00LogY = N3.frac (113090956925) (2312114212477) := rfl
  have hBridge7 : q11EdgeS003G033082P00LogH0 = N3.frac (3028117794594490148199273526791402150217748199777590332384222124960471612878278799003701301053327312938872640262786176121383132) (3025701410149195517202418989387689734406143622675394420869493833243975828630013312337626587882893117760335664255094603716933757) := rfl
  have hBridge8 : q11EdgeS003G033082P00LogP6 = N3.frac (4376576727735785404717684107887435168075565294501121442327518526761206148479163013631892957010359230211811600388951361179351806640625) (23340566878603505740054085295288292590202591263417848125091987478545099230442021091155927732747219766164498589520683075544462980177112817714094670321) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt11 : (0 : Int) * 1099511627776 < (1212602584701 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1212602584700 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS003G033082P00LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt14 : 0 < (2312114212477 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2312114212476 rfl
  have hInt15 : (0 : Int) * 2312114212477 ≤ (113090956925 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 113090956925 rfl
  have hBridge16 : (0 : Rat) ≤ q11EdgeS003G033082P00LogY := by simpa only [hBridge1, hBridge6] using N3.le hInt13 hInt14 hInt15
  have hInt17 : (2312114212477 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (3025701410149195517202418989387689734406143622675394420869493833243975828630013312337626587882893117760335664255094603716933757 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (6995767233117655568331569687847508470704878053412675411214029227844503135217306739461537726178152051670801716386344738508110690595231886089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (113090956925 : Int) * (3028117794594490148199273526791402150217748199777590332384222124960471612878278799003701301053327312938872640262786176121383132 : Int) * (6995767233117655568331569687847508470704878053412675411214029227844503135217306739461537726178152051670801716386344738508110690595231886089 : Int) = (342452739072311483192340908734659294030627741031543762859960496883536662499702702926268316752988296275496040918019772124228803352433589100 : Int) * 2312114212477 * 3025701410149195517202418989387689734406143622675394420869493833243975828630013312337626587882893117760335664255094603716933757 := rfl
  have hBridge21 : (q11EdgeS003G033082P00LogY * q11EdgeS003G033082P00LogH0) = N3.frac (342452739072311483192340908734659294030627741031543762859960496883536662499702702926268316752988296275496040918019772124228803352433589100) (6995767233117655568331569687847508470704878053412675411214029227844503135217306739461537726178152051670801716386344738508110690595231886089) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (6995767233117655568331569687847508470704878053412675411214029227844503135217306739461537726178152051670801716386344738508110690595231886089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (6995767233117655568331569687847508470704878053412675411214029227844503135217306739461537726178152051670801716386344738508110690595231886089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2 : Int) * (342452739072311483192340908734659294030627741031543762859960496883536662499702702926268316752988296275496040918019772124228803352433589100 : Int) * (6995767233117655568331569687847508470704878053412675411214029227844503135217306739461537726178152051670801716386344738508110690595231886089 : Int) = (684905478144622966384681817469318588061255482063087525719920993767073324999405405852536633505976592550992081836039544248457606704867178200 : Int) * 1 * 6995767233117655568331569687847508470704878053412675411214029227844503135217306739461537726178152051670801716386344738508110690595231886089 := rfl
  have hBridge26 : ((2 : Rat) * (q11EdgeS003G033082P00LogY * q11EdgeS003G033082P00LogH0)) = N3.frac (684905478144622966384681817469318588061255482063087525719920993767073324999405405852536633505976592550992081836039544248457606704867178200) (6995767233117655568331569687847508470704878053412675411214029227844503135217306739461537726178152051670801716386344738508110690595231886089) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge21).trans (N3.mul hInt22 hInt23 hInt24 hInt25)
  have hInt27 : (2312114212477 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (23340566878603505740054085295288292590202591263417848125091987478545099230442021091155927732747219766164498589520683075544462980177112817714094670321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (53966056407289094735696500497902076620874218784902078377133051612139047040921272339786212079411162153356677747145191434115588321410085664508606454012261859795117 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (113090956925 : Int) * (4376576727735785404717684107887435168075565294501121442327518526761206148479163013631892957010359230211811600388951361179351806640625 : Int) * (53966056407289094735696500497902076620874218784902078377133051612139047040921272339786212079411162153356677747145191434115588321410085664508606454012261859795117 : Int) = (494951250195325159985971305230854983341563889865451264398455269452091024298702178634697594207469412482660144325802211633054192364215850830078125 : Int) * 2312114212477 * 23340566878603505740054085295288292590202591263417848125091987478545099230442021091155927732747219766164498589520683075544462980177112817714094670321 := rfl
  have hBridge31 : (q11EdgeS003G033082P00LogY * q11EdgeS003G033082P00LogP6) = N3.frac (494951250195325159985971305230854983341563889865451264398455269452091024298702178634697594207469412482660144325802211633054192364215850830078125) (53966056407289094735696500497902076620874218784902078377133051612139047040921272339786212079411162153356677747145191434115588321410085664508606454012261859795117) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge8).trans (N3.mul hInt27 hInt28 hInt29 hInt30)
  have hInt32 : (2312114212477 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2312114212477 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (5345872131538137902475529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (113090956925 : Int) * (113090956925 : Int) * (5345872131538137902475529 : Int) = (12789564538212205455625 : Int) * 2312114212477 * 2312114212477 := rfl
  have hBridge36 : (q11EdgeS003G033082P00LogY * q11EdgeS003G033082P00LogY) = N3.frac (12789564538212205455625) (5345872131538137902475529) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt32 hInt33 hInt34 hInt35)
  have hBridge37 : (q11EdgeS003G033082P00LogY ^ 2) = (q11EdgeS003G033082P00LogY * q11EdgeS003G033082P00LogY) := pow_two q11EdgeS003G033082P00LogY
  have hBridge38 : (q11EdgeS003G033082P00LogY ^ 2) = N3.frac (12789564538212205455625) (5345872131538137902475529) := hBridge37.trans hBridge36
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (5345872131538137902475529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (5345872131538137902475529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((1 : Int) * 5345872131538137902475529 - (12789564538212205455625 : Int) * 1) * (5345872131538137902475529 : Int) = (5333082566999925697019904 : Int) * 1 * 5345872131538137902475529 := rfl
  have hBridge43 : ((1 : Rat) - (q11EdgeS003G033082P00LogY ^ 2)) = N3.frac (5333082566999925697019904) (5345872131538137902475529) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge38).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (53966056407289094735696500497902076620874218784902078377133051612139047040921272339786212079411162153356677747145191434115588321410085664508606454012261859795117 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (5345872131538137902475529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (53836947003938057958190610372080027785440939073825472029468979439538293091739321553461037162127309243499870257205841276545889891644459541919766014623052560596992 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (5333082566999925697019904 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (494951250195325159985971305230854983341563889865451264398455269452091024298702178634697594207469412482660144325802211633054192364215850830078125 : Int) * 5345872131538137902475529 * (53836947003938057958190610372080027785440939073825472029468979439538293091739321553461037162127309243499870257205841276545889891644459541919766014623052560596992 : Int) = (494951250195325159985971305230854983341563889865451264398455269452091024298702178634697594207469412482660144325802211633054192364215850830078125 : Int) * 53966056407289094735696500497902076620874218784902078377133051612139047040921272339786212079411162153356677747145191434115588321410085664508606454012261859795117 * (5333082566999925697019904 : Int) := rfl
  have hBridge49 : ((q11EdgeS003G033082P00LogY * q11EdgeS003G033082P00LogP6) / ((1 : Rat) - (q11EdgeS003G033082P00LogY ^ 2))) = N3.frac (494951250195325159985971305230854983341563889865451264398455269452091024298702178634697594207469412482660144325802211633054192364215850830078125) (53836947003938057958190610372080027785440939073825472029468979439538293091739321553461037162127309243499870257205841276545889891644459541919766014623052560596992) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge31 hBridge43).trans (N3.div hInt44 hInt47 hInt45 hInt46 hInt48)
  have hInt50 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (53836947003938057958190610372080027785440939073825472029468979439538293091739321553461037162127309243499870257205841276545889891644459541919766014623052560596992 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (26918473501969028979095305186040013892720469536912736014734489719769146545869660776730518581063654621749935128602920638272944945822229770959883007311526280298496 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (2 : Int) * (494951250195325159985971305230854983341563889865451264398455269452091024298702178634697594207469412482660144325802211633054192364215850830078125 : Int) * (26918473501969028979095305186040013892720469536912736014734489719769146545869660776730518581063654621749935128602920638272944945822229770959883007311526280298496 : Int) = (494951250195325159985971305230854983341563889865451264398455269452091024298702178634697594207469412482660144325802211633054192364215850830078125 : Int) * 1 * 53836947003938057958190610372080027785440939073825472029468979439538293091739321553461037162127309243499870257205841276545889891644459541919766014623052560596992 := rfl
  have hBridge54 : ((2 : Rat) * ((q11EdgeS003G033082P00LogY * q11EdgeS003G033082P00LogP6) / ((1 : Rat) - (q11EdgeS003G033082P00LogY ^ 2)))) = N3.frac (494951250195325159985971305230854983341563889865451264398455269452091024298702178634697594207469412482660144325802211633054192364215850830078125) (26918473501969028979095305186040013892720469536912736014734489719769146545869660776730518581063654621749935128602920638272944945822229770959883007311526280298496) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge49).trans (N3.mul hInt50 hInt51 hInt52 hInt53)
  have hInt55 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge56 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt55
  have hBridge57 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge58 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge60 : (q11EdgeS003G033082P00LogK : Rat) = (2 : Rat) := by simp only [q11EdgeS003G033082P00LogK, Int.cast_ofNat]
  have hBridge61 : (q11EdgeS003G033082P00LogK : Rat) = N3.frac (2) (1) := hBridge60.trans hBridge59
  have hInt62 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : (0 : Int) * 1 ≤ (2 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hBridge65 : (0 : Rat) ≤ (q11EdgeS003G033082P00LogK : Rat) := by simpa only [hBridge1, hBridge61] using N3.le hInt62 hInt63 hInt64
  have hInt66 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt67 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : ((606301292351 : Int) * 1099511627776 - (1212602584701 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := rfl
  have hBridge70 : (q11EdgeS003G033082P00LogUp - q11EdgeS003G033082P00LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt66 hInt67 hInt68 hInt69)
  have hInt71 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1212602584701 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (1212602584701 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (1 : Int) * 1099511627776 * (1212602584701 : Int) = (1 : Int) * 1099511627776 * (1212602584701 : Int) := rfl
  have hBridge76 : ((q11EdgeS003G033082P00LogUp - q11EdgeS003G033082P00LogDown) / q11EdgeS003G033082P00LogDown) = N3.frac (1) (1212602584701) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge70 hBridge4).trans (N3.div hInt71 hInt74 hInt72 hInt73 hInt75)
  have hInt77 : (6995767233117655568331569687847508470704878053412675411214029227844503135217306739461537726178152051670801716386344738508110690595231886089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt78 : (26918473501969028979095305186040013892720469536912736014734489719769146545869660776730518581063654621749935128602920638272944945822229770959883007311526280298496 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (6218167378954845694171015497975243209218428463026842019403667125266672852095891639424749792225704217624235014707274667441050282484935077091732974688962570748952576 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : ((684905478144622966384681817469318588061255482063087525719920993767073324999405405852536633505976592550992081836039544248457606704867178200 : Int) * 26918473501969028979095305186040013892720469536912736014734489719769146545869660776730518581063654621749935128602920638272944945822229770959883007311526280298496 - (494951250195325159985971305230854983341563889865451264398455269452091024298702178634697594207469412482660144325802211633054192364215850830078125 : Int) * 6995767233117655568331569687847508470704878053412675411214029227844503135217306739461537726178152051670801716386344738508110690595231886089) * (6218167378954845694171015497975243209218428463026842019403667125266672852095891639424749792225704217624235014707274667441050282484935077091732974688962570748952576 : Int) = (608776244255972778382238437430591095552024028945781161319201819747267013121396704555039268586548228753583642202793464420098771090835396106493688509123771871101925 : Int) * 6995767233117655568331569687847508470704878053412675411214029227844503135217306739461537726178152051670801716386344738508110690595231886089 * 26918473501969028979095305186040013892720469536912736014734489719769146545869660776730518581063654621749935128602920638272944945822229770959883007311526280298496 := rfl
  have hBridge81 : (((2 : Rat) * (q11EdgeS003G033082P00LogY * q11EdgeS003G033082P00LogH0)) - ((2 : Rat) * ((q11EdgeS003G033082P00LogY * q11EdgeS003G033082P00LogP6) / ((1 : Rat) - (q11EdgeS003G033082P00LogY ^ 2))))) = N3.frac (608776244255972778382238437430591095552024028945781161319201819747267013121396704555039268586548228753583642202793464420098771090835396106493688509123771871101925) (6218167378954845694171015497975243209218428463026842019403667125266672852095891639424749792225704217624235014707274667441050282484935077091732974688962570748952576) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge26 hBridge54).trans (N3.sub hInt77 hInt78 hInt79 hInt80)
  have hInt82 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt83 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (2 : Int) * (693147180559945309417 : Int) * (500000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge86 : ((q11EdgeS003G033082P00LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge57).trans (N3.mul hInt82 hInt83 hInt84 hInt85)
  have hInt87 : (6218167378954845694171015497975243209218428463026842019403667125266672852095891639424749792225704217624235014707274667441050282484935077091732974688962570748952576 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (2965053262212202879987247227656957249268736106408520707799752771981560159728952235901236435044147595226399905542027791710400716059176958604685294479829106688000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : ((608776244255972778382238437430591095552024028945781161319201819747267013121396704555039268586548228753583642202793464420098771090835396106493688509123771871101925 : Int) * 500000000000000000000 + (693147180559945309417 : Int) * 6218167378954845694171015497975243209218428463026842019403667125266672852095891639424749792225704217624235014707274667441050282484935077091732974688962570748952576) * (2965053262212202879987247227656957249268736106408520707799752771981560159728952235901236435044147595226399905542027791710400716059176958604685294479829106688000000000000000000000 : Int) = (4400723752117502867180316939513407244097486117785760291273882730810449646239701042685804077122022471077694921914412377720300354413164630180307754856600606899920372506036456677417 : Int) * 6218167378954845694171015497975243209218428463026842019403667125266672852095891639424749792225704217624235014707274667441050282484935077091732974688962570748952576 * 500000000000000000000 := rfl
  have hBridge91 : ((((2 : Rat) * (q11EdgeS003G033082P00LogY * q11EdgeS003G033082P00LogH0)) - ((2 : Rat) * ((q11EdgeS003G033082P00LogY * q11EdgeS003G033082P00LogP6) / ((1 : Rat) - (q11EdgeS003G033082P00LogY ^ 2))))) + ((q11EdgeS003G033082P00LogK : Rat) * L2.lo)) = N3.frac (4400723752117502867180316939513407244097486117785760291273882730810449646239701042685804077122022471077694921914412377720300354413164630180307754856600606899920372506036456677417) (2965053262212202879987247227656957249268736106408520707799752771981560159728952235901236435044147595226399905542027791710400716059176958604685294479829106688000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge81 hBridge86).trans (N3.add hInt87 hInt88 hInt89 hInt90)
  have hInt92 : (6995767233117655568331569687847508470704878053412675411214029227844503135217306739461537726178152051670801716386344738508110690595231886089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (26918473501969028979095305186040013892720469536912736014734489719769146545869660776730518581063654621749935128602920638272944945822229770959883007311526280298496 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (6218167378954845694171015497975243209218428463026842019403667125266672852095891639424749792225704217624235014707274667441050282484935077091732974688962570748952576 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : ((684905478144622966384681817469318588061255482063087525719920993767073324999405405852536633505976592550992081836039544248457606704867178200 : Int) * 26918473501969028979095305186040013892720469536912736014734489719769146545869660776730518581063654621749935128602920638272944945822229770959883007311526280298496 + (494951250195325159985971305230854983341563889865451264398455269452091024298702178634697594207469412482660144325802211633054192364215850830078125 : Int) * 6995767233117655568331569687847508470704878053412675411214029227844503135217306739461537726178152051670801716386344738508110690595231886089) * (6218167378954845694171015497975243209218428463026842019403667125266672852095891639424749792225704217624235014707274667441050282484935077091732974688962570748952576 : Int) = (608776244255973007049716027670815009070767045600783465121718937585751165207731191421092494586954757983872166053662031409085449611457170577530560776846855367195675 : Int) * 6995767233117655568331569687847508470704878053412675411214029227844503135217306739461537726178152051670801716386344738508110690595231886089 * 26918473501969028979095305186040013892720469536912736014734489719769146545869660776730518581063654621749935128602920638272944945822229770959883007311526280298496 := rfl
  have hBridge96 : (((2 : Rat) * (q11EdgeS003G033082P00LogY * q11EdgeS003G033082P00LogH0)) + ((2 : Rat) * ((q11EdgeS003G033082P00LogY * q11EdgeS003G033082P00LogP6) / ((1 : Rat) - (q11EdgeS003G033082P00LogY ^ 2))))) = N3.frac (608776244255973007049716027670815009070767045600783465121718937585751165207731191421092494586954757983872166053662031409085449611457170577530560776846855367195675) (6218167378954845694171015497975243209218428463026842019403667125266672852095891639424749792225704217624235014707274667441050282484935077091732974688962570748952576) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge26 hBridge54).trans (N3.add hInt92 hInt93 hInt94 hInt95)
  have hInt97 : (6218167378954845694171015497975243209218428463026842019403667125266672852095891639424749792225704217624235014707274667441050282484935077091732974688962570748952576 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1212602584701 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (6218167378954845694171015497975243209218428463026842019403667125266672852095891639424749792225704217624235014707274667441050282484935077091732974688962570748952576 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : ((608776244255973007049716027670815009070767045600783465121718937585751165207731191421092494586954757983872166053662031409085449611457170577530560776846855367195675 : Int) * 1212602584701 + (1 : Int) * 6218167378954845694171015497975243209218428463026842019403667125266672852095891639424749792225704217624235014707274667441050282484935077091732974688962570748952576) * (6218167378954845694171015497975243209218428463026842019403667125266672852095891639424749792225704217624235014707274667441050282484935077091732974688962570748952576 : Int) = (608776244261100958661734159090322445460083308430310577707459836927921210168154491438436972163349458303241615206795496246202039342081001147660394713792118700801051 : Int) * 6218167378954845694171015497975243209218428463026842019403667125266672852095891639424749792225704217624235014707274667441050282484935077091732974688962570748952576 * 1212602584701 := rfl
  have hBridge101 : ((((2 : Rat) * (q11EdgeS003G033082P00LogY * q11EdgeS003G033082P00LogH0)) + ((2 : Rat) * ((q11EdgeS003G033082P00LogY * q11EdgeS003G033082P00LogP6) / ((1 : Rat) - (q11EdgeS003G033082P00LogY ^ 2))))) + ((q11EdgeS003G033082P00LogUp - q11EdgeS003G033082P00LogDown) / q11EdgeS003G033082P00LogDown)) = N3.frac (608776244261100958661734159090322445460083308430310577707459836927921210168154491438436972163349458303241615206795496246202039342081001147660394713792118700801051) (6218167378954845694171015497975243209218428463026842019403667125266672852095891639424749792225704217624235014707274667441050282484935077091732974688962570748952576) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge96 hBridge76).trans (N3.add hInt97 hInt98 hInt99 hInt100)
  have hInt102 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (2 : Int) * (693147180559945309418 : Int) * (250000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge106 : ((q11EdgeS003G033082P00LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (250000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge58).trans (N3.mul hInt102 hInt103 hInt104 hInt105)
  have hInt107 : (6218167378954845694171015497975243209218428463026842019403667125266672852095891639424749792225704217624235014707274667441050282484935077091732974688962570748952576 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (2965053262212202879987247227656957249268736106408520707799752771981560159728952235901236435044147595226399905542027791710400716059176958604685294479829106688000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : ((608776244261100958661734159090322445460083308430310577707459836927921210168154491438436972163349458303241615206795496246202039342081001147660394713792118700801051 : Int) * 250000000000000000000 + (346573590279972654709 : Int) * 6218167378954845694171015497975243209218428463026842019403667125266672852095891639424749792225704217624235014707274667441050282484935077091732974688962570748952576) * (2965053262212202879987247227656957249268736106408520707799752771981560159728952235901236435044147595226399905542027791710400716059176958604685294479829106688000000000000000000000 : Int) = (4400723752119948174097475093246489558253256090816079458795690818210269917295668908216738911259458867117899672256044000159375699586361496395083225003560968849785042281702657859543 : Int) * 6218167378954845694171015497975243209218428463026842019403667125266672852095891639424749792225704217624235014707274667441050282484935077091732974688962570748952576 * 250000000000000000000 := rfl
  have hBridge111 : (((((2 : Rat) * (q11EdgeS003G033082P00LogY * q11EdgeS003G033082P00LogH0)) + ((2 : Rat) * ((q11EdgeS003G033082P00LogY * q11EdgeS003G033082P00LogP6) / ((1 : Rat) - (q11EdgeS003G033082P00LogY ^ 2))))) + ((q11EdgeS003G033082P00LogUp - q11EdgeS003G033082P00LogDown) / q11EdgeS003G033082P00LogDown)) + ((q11EdgeS003G033082P00LogK : Rat) * L2.hi)) = N3.frac (4400723752119948174097475093246489558253256090816079458795690818210269917295668908216738911259458867117899672256044000159375699586361496395083225003560968849785042281702657859543) (2965053262212202879987247227656957249268736106408520707799752771981560159728952235901236435044147595226399905542027791710400716059176958604685294479829106688000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge101 hBridge106).trans (N3.add hInt107 hInt108 hInt109 hInt110)
  have hInt112 : 0 < (2965053262212202879987247227656957249268736106408520707799752771981560159728952235901236435044147595226399905542027791710400716059176958604685294479829106688000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt113 : (1631892080236 : Int) * 2965053262212202879987247227656957249268736106408520707799752771981560159728952235901236435044147595226399905542027791710400716059176958604685294479829106688000000000000000000000 ≤ (4400723752117502867180316939513407244097486117785760291273882730810449646239701042685804077122022471077694921914412377720300354413164630180307754856600606899920372506036456677417 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1212175227318273979637094626338974910660254005469028393637933354636752757520771535181658880459579319831129441758857713494088717579690738210334295579045680528420867386070209134592 rfl
  have hInt114 : (4400723752117502867180316939513407244097486117785760291273882730810449646239701042685804077122022471077694921914412377720300354413164630180307754856600606899920372506036456677417 : Int) * 1099511627776 < ((1631892080236 : Int)+1) * 2965053262212202879987247227656957249268736106408520707799752771981560159728952235901236435044147595226399905542027791710400716059176958604685294479829106688000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1752878034893928900350152601317982338608482100939492314161819417344807402208180700719577554584568275395270463783170078216311998479486220394350998900783426159579132613929790865407 rfl
  have hBridge115 : (rdn ((((2 : Rat) * (q11EdgeS003G033082P00LogY * q11EdgeS003G033082P00LogH0)) - ((2 : Rat) * ((q11EdgeS003G033082P00LogY * q11EdgeS003G033082P00LogP6) / ((1 : Rat) - (q11EdgeS003G033082P00LogY ^ 2))))) + ((q11EdgeS003G033082P00LogK : Rat) * L2.lo))) = N3.frac (1631892080236) 1099511627776 := root129_rdn_cert (1631892080236 : Int) hInt112 hBridge91 hInt113 hInt114
  have hInt116 : 0 < (2965053262212202879987247227656957249268736106408520707799752771981560159728952235901236435044147595226399905542027791710400716059176958604685294479829106688000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt117 : ((1631892080238 : Int)-1) * 2965053262212202879987247227656957249268736106408520707799752771981560159728952235901236435044147595226399905542027791710400716059176958604685294479829106688000000000000000000000 < (4400723752119948174097475093246489558253256090816079458795690818210269917295668908216738911259458867117899672256044000159375699586361496395083225003560968849785042281702657859543 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 935765354002545094742033657889667930581365181776949841495842141243958826858261264713687155247957513059806823960410081474439019030390583245730507145052941795874483971723905466367 rfl
  have hInt118 : (4400723752119948174097475093246489558253256090816079458795690818210269917295668908216738911259458867117899672256044000159375699586361496395083225003560968849785042281702657859543 : Int) * 1099511627776 ≤ (1631892080238 : Int) * 2965053262212202879987247227656957249268736106408520707799752771981560159728952235901236435044147595226399905542027791710400716059176958604685294479829106688000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2029287908209657785245213569767289318687370924631570866303910630737601332870690971187549279796190082166593081581617710235961697028786375358954787334776164892125516028276094533632 rfl
  have hBridge119 : (rup (((((2 : Rat) * (q11EdgeS003G033082P00LogY * q11EdgeS003G033082P00LogH0)) + ((2 : Rat) * ((q11EdgeS003G033082P00LogY * q11EdgeS003G033082P00LogP6) / ((1 : Rat) - (q11EdgeS003G033082P00LogY ^ 2))))) + ((q11EdgeS003G033082P00LogUp - q11EdgeS003G033082P00LogDown) / q11EdgeS003G033082P00LogDown)) + ((q11EdgeS003G033082P00LogK : Rat) * L2.hi))) = N3.frac (1631892080238) 1099511627776 := root129_rup_cert (1631892080238 : Int) hInt116 hBridge111 hInt117 hInt118
  have hBridge120 : q11EdgeS003G033082P00LogPositive.lo = N3.frac (407973020059) (274877906944) := rfl
  have hBridge121 : q11EdgeS003G033082P00LogPositive.hi = N3.frac (815946040119) (549755813888) := rfl
  have hInt122 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt123 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (1631892080236 : Int) * 274877906944 = (407973020059 : Int) * 1099511627776 := rfl
  have hBridge125 : (rdn ((((2 : Rat) * (q11EdgeS003G033082P00LogY * q11EdgeS003G033082P00LogH0)) - ((2 : Rat) * ((q11EdgeS003G033082P00LogY * q11EdgeS003G033082P00LogP6) / ((1 : Rat) - (q11EdgeS003G033082P00LogY ^ 2))))) + ((q11EdgeS003G033082P00LogK : Rat) * L2.lo))) = q11EdgeS003G033082P00LogPositive.lo := by simpa only [hBridge115, hBridge120] using N3.eq hInt122 hInt123 hInt124
  have hInt126 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt127 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (1631892080238 : Int) * 549755813888 = (815946040119 : Int) * 1099511627776 := rfl
  have hBridge129 : (rup (((((2 : Rat) * (q11EdgeS003G033082P00LogY * q11EdgeS003G033082P00LogH0)) + ((2 : Rat) * ((q11EdgeS003G033082P00LogY * q11EdgeS003G033082P00LogP6) / ((1 : Rat) - (q11EdgeS003G033082P00LogY ^ 2))))) + ((q11EdgeS003G033082P00LogUp - q11EdgeS003G033082P00LogDown) / q11EdgeS003G033082P00LogDown)) + ((q11EdgeS003G033082P00LogK : Rat) * L2.hi))) = q11EdgeS003G033082P00LogPositive.hi := by simpa only [hBridge119, hBridge121] using N3.eq hInt126 hInt127 hInt128
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge65, abs_of_nonneg hBridge16]
  exact ⟨hBridge125, hBridge129⟩
def q11EdgeS003G033082P00LogValue : QI := ⟨((407973020059 : Rat) / 274877906944), ((815946040119 : Rat) / 549755813888)⟩
theorem q11EdgeS003G033082P00LogValue_exact : logI q11EdgeS003G033082P00LogArgument = q11EdgeS003G033082P00LogValue := by
  refine q11LogI082_exact q11EdgeS003G033082P00LogArgument q11EdgeS003G033082P00LogK q11EdgeS003G033082P00LogPositive q11EdgeS003G033082P00LogValue q11EdgeS003G033082P00LogK_exact q11EdgeS003G033082P00LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G033082P00LogArgument = N3.frac (7505158618923446684454349117915807166820721) (1701301249461360788202647913398418025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (1701301249461360788202647913398418025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1701301249461360788202647913398418024999999 rfl
  have hInt7 : (0 : Int) * 1701301249461360788202647913398418025000000 < (7505158618923446684454349117915807166820721 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7505158618923446684454349117915807166820720 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS003G033082P00LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS003G033082P00LogPositive.lo = N3.frac (407973020059) (274877906944) := rfl
  have hBridge10 : q11EdgeS003G033082P00LogPositive.hi = N3.frac (815946040119) (549755813888) := rfl
  have hBridge11 : q11EdgeS003G033082P00LogValue.lo = N3.frac (407973020059) (274877906944) := rfl
  have hBridge12 : q11EdgeS003G033082P00LogValue.hi = N3.frac (815946040119) (549755813888) := rfl
  have hInt13 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (407973020059 : Int) * 274877906944 = (407973020059 : Int) * 274877906944 := rfl
  have hBridge16 : q11EdgeS003G033082P00LogPositive.lo = q11EdgeS003G033082P00LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (815946040119 : Int) * 549755813888 = (815946040119 : Int) * 549755813888 := rfl
  have hBridge20 : q11EdgeS003G033082P00LogPositive.hi = q11EdgeS003G033082P00LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS003G033082P00AtanMagnitude : Rat := ((2673753375331045342311 : Rat) / 596826194825000000000)
def q11EdgeS003G033082P00AtanReduced : Rat := ((596826194825000000000 : Rat) / 2673753375331045342311)
def q11EdgeS003G033082P00AtanRatio : Rat := ((-286448596031045342311 : Rat) / 11291839696149181369244)
def q11EdgeS003G033082P00AtanDown : Rat := ((-871629343 : Rat) / 34359738368)
def q11EdgeS003G033082P00AtanUp : Rat := ((-27892138975 : Rat) / 1099511627776)
def q11EdgeS003G033082P00AtanIndex : Nat := 1
theorem q11EdgeS003G033082P00AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS003G033082P00AtanArgument = q11EdgeS003G033082P00AtanMagnitude := by
  have hBridge1 : q11EdgeS003G033082P00AtanArgument = N3.frac (2673753375331045342311) (596826194825000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (596826194825000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 596826194824999999999 rfl
  have hInt5 : (0 : Int) * 596826194825000000000 ≤ (2673753375331045342311 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2673753375331045342311 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS003G033082P00AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS003G033082P00AtanMagnitude = N3.frac (2673753375331045342311) (596826194825000000000) := rfl
  have hInt8 : (596826194825000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (596826194825000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (2673753375331045342311 : Int) * 596826194825000000000 = (2673753375331045342311 : Int) * 596826194825000000000 := rfl
  have hBridge11 : q11EdgeS003G033082P00AtanArgument = q11EdgeS003G033082P00AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS003G033082P00AtanReduced_exact : q11AtanPArg082 q11EdgeS003G033082P00AtanMagnitude = q11EdgeS003G033082P00AtanReduced := by
  have hBridge1 : q11EdgeS003G033082P00AtanMagnitude = N3.frac (2673753375331045342311) (596826194825000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (596826194825000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 596826194824999999999 rfl
  have hInt5 : (1 : Int) * 596826194825000000000 < (2673753375331045342311 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2076927180506045342310 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS003G033082P00AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (596826194825000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (2673753375331045342311 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (2673753375331045342311 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 596826194825000000000 * (2673753375331045342311 : Int) = (596826194825000000000 : Int) * 1 * (2673753375331045342311 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS003G033082P00AtanMagnitude) = N3.frac (596826194825000000000) (2673753375331045342311) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS003G033082P00AtanReduced = N3.frac (596826194825000000000) (2673753375331045342311) := rfl
  have hInt14 : (2673753375331045342311 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (2673753375331045342311 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (596826194825000000000 : Int) * 2673753375331045342311 = (596826194825000000000 : Int) * 2673753375331045342311 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS003G033082P00AtanMagnitude) = q11EdgeS003G033082P00AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS003G033082P00AtanIndex_exact : atIdx q11EdgeS003G033082P00AtanReduced = q11EdgeS003G033082P00AtanIndex := by
  have hBridge1 : q11EdgeS003G033082P00AtanReduced = N3.frac (596826194825000000000) (2673753375331045342311) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt11 : 0 < (2673753375331045342311 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2673753375331045342310 rfl
  have hInt12 : (1 : Int) * 2673753375331045342311 ≤ (596826194825000000000 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2100856183268954657689 rfl
  have hBridge13 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS003G033082P00AtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt10 hInt11 hInt12
  have hBridge14 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge15 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3 : Int) * 1 * (8 : Int) = (3 : Int) * 1 * (8 : Int) := rfl
  have hBridge21 : ((3 : Rat) / (8 : Rat)) = N3.frac (3) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge14 hBridge15).trans (N3.div hInt16 hInt19 hInt17 hInt18 hInt20)
  have hInt22 : 0 < (2673753375331045342311 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2673753375331045342310 rfl
  have hInt23 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt24 : (596826194825000000000 : Int) * 8 < (3 : Int) * 2673753375331045342311 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3246650567393136026932 rfl
  have hBridge25 : q11EdgeS003G033082P00AtanReduced < ((3 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge21] using N3.lt hInt22 hInt23 hInt24
  simp only [atIdx, if_neg (not_lt_of_ge hBridge13), if_pos hBridge25, q11EdgeS003G033082P00AtanIndex]
theorem q11EdgeS003G033082P00AtanRatio_exact : (q11EdgeS003G033082P00AtanReduced - (q11EdgeS003G033082P00AtanIndex : Rat) / 4) / (1 + q11EdgeS003G033082P00AtanReduced * ((q11EdgeS003G033082P00AtanIndex : Rat) / 4)) = q11EdgeS003G033082P00AtanRatio := by
  have hBridge1 : q11EdgeS003G033082P00AtanReduced = N3.frac (596826194825000000000) (2673753375331045342311) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (q11EdgeS003G033082P00AtanIndex : Rat) = (1 : Rat) := by simp only [q11EdgeS003G033082P00AtanIndex, Nat.cast_one]
  have hBridge4 : (q11EdgeS003G033082P00AtanIndex : Rat) = N3.frac (1) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) * 1 * (4 : Int) = (1 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS003G033082P00AtanIndex : Rat) / (4 : Rat)) = N3.frac (1) (4) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (2673753375331045342311 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (10695013501324181369244 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((596826194825000000000 : Int) * 4 - (1 : Int) * 2673753375331045342311) * (10695013501324181369244 : Int) = (-286448596031045342311 : Int) * 2673753375331045342311 * 4 := rfl
  have hBridge16 : (q11EdgeS003G033082P00AtanReduced - ((q11EdgeS003G033082P00AtanIndex : Rat) / (4 : Rat))) = N3.frac (-286448596031045342311) (10695013501324181369244) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (2673753375331045342311 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (2673753375331045342311 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (596826194825000000000 : Int) * (1 : Int) * (2673753375331045342311 : Int) = (149206548706250000000 : Int) * 2673753375331045342311 * 4 := rfl
  have hBridge22 : (q11EdgeS003G033082P00AtanReduced * ((q11EdgeS003G033082P00AtanIndex : Rat) / (4 : Rat))) = N3.frac (149206548706250000000) (2673753375331045342311) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (2673753375331045342311 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2673753375331045342311 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 2673753375331045342311 + (149206548706250000000 : Int) * 1) * (2673753375331045342311 : Int) = (2822959924037295342311 : Int) * 1 * 2673753375331045342311 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS003G033082P00AtanReduced * ((q11EdgeS003G033082P00AtanIndex : Rat) / (4 : Rat)))) = N3.frac (2822959924037295342311) (2673753375331045342311) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (10695013501324181369244 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (2673753375331045342311 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11291839696149181369244 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (2822959924037295342311 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (-286448596031045342311 : Int) * 2673753375331045342311 * (11291839696149181369244 : Int) = (-286448596031045342311 : Int) * 10695013501324181369244 * (2822959924037295342311 : Int) := rfl
  have hBridge33 : ((q11EdgeS003G033082P00AtanReduced - ((q11EdgeS003G033082P00AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS003G033082P00AtanReduced * ((q11EdgeS003G033082P00AtanIndex : Rat) / (4 : Rat))))) = N3.frac (-286448596031045342311) (11291839696149181369244) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS003G033082P00AtanRatio = N3.frac (-286448596031045342311) (11291839696149181369244) := rfl
  have hInt35 : (11291839696149181369244 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (11291839696149181369244 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (-286448596031045342311 : Int) * 11291839696149181369244 = (-286448596031045342311 : Int) * 11291839696149181369244 := rfl
  have hBridge38 : ((q11EdgeS003G033082P00AtanReduced - ((q11EdgeS003G033082P00AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS003G033082P00AtanReduced * ((q11EdgeS003G033082P00AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS003G033082P00AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS003G033082P00AtanDown_exact : rdn q11EdgeS003G033082P00AtanRatio = q11EdgeS003G033082P00AtanDown := by
  have hBridge1 : q11EdgeS003G033082P00AtanRatio = N3.frac (-286448596031045342311) (11291839696149181369244) := rfl
  have hInt2 : 0 < (11291839696149181369244 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (-27892138976 : Int) * 11291839696149181369244 ≤ (-286448596031045342311 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3462061424352884423808 rfl
  have hInt4 : (-286448596031045342311 : Int) * 1099511627776 < ((-27892138976 : Int)+1) * 11291839696149181369244 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7829778271796296945435 rfl
  have hBridge5 : (rdn q11EdgeS003G033082P00AtanRatio) = N3.frac (-27892138976) 1099511627776 := root129_rdn_cert (-27892138976 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS003G033082P00AtanDown = N3.frac (-871629343) (34359738368) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (-27892138976 : Int) * 34359738368 = (-871629343 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS003G033082P00AtanRatio) = q11EdgeS003G033082P00AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS003G033082P00AtanUp_exact : rup q11EdgeS003G033082P00AtanRatio = q11EdgeS003G033082P00AtanUp := by
  have hBridge1 : q11EdgeS003G033082P00AtanRatio = N3.frac (-286448596031045342311) (11291839696149181369244) := rfl
  have hInt2 : 0 < (11291839696149181369244 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((-27892138975 : Int)-1) * 11291839696149181369244 < (-286448596031045342311 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3462061424352884423807 rfl
  have hInt4 : (-286448596031045342311 : Int) * 1099511627776 ≤ (-27892138975 : Int) * 11291839696149181369244 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 7829778271796296945436 rfl
  have hBridge5 : (rup q11EdgeS003G033082P00AtanRatio) = N3.frac (-27892138975) 1099511627776 := root129_rup_cert (-27892138975 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS003G033082P00AtanUp = N3.frac (-27892138975) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (-27892138975 : Int) * 1099511627776 = (-27892138975 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS003G033082P00AtanRatio) = q11EdgeS003G033082P00AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS003G033082P00AtanH0 : Rat := ((7945268676070543050345002631606298665558419596734253261051044502112190136357696833167258132138014157550987397 : Rat) / (3465 * 2 ^ 350))
def q11EdgeS003G033082P00AtanH1 : Rat := ((2242916613305983051692033779177514589037541080748410726269379932150841658238707841033787 : Rat) / (3465 * 2 ^ 280))
def q11EdgeS003G033082P00AtanH2 : Rat := ((1139810755128512291753119912724335360579007235033501983709922679557 : Rat) / (3465 * 2 ^ 210))
def q11EdgeS003G033082P00AtanH3 : Rat := ((137916832901425905321151894291737089604767935 : Rat) / (693 * 2 ^ 140))
def q11EdgeS003G033082P00AtanH4 : Rat := ((12979670188487316832823 : Rat) / (99 * 2 ^ 70))
def q11EdgeS003G033082P00AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS003G033082P00AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS003G033082P00AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS003G033082P00AtanP1 : Rat := ((759737711578611649 : Rat) / (1 * 2 ^ 70))
def q11EdgeS003G033082P00AtanP2 : Rat := ((577201390394705700873182318358499201 : Rat) / (1 * 2 ^ 140))
def q11EdgeS003G033082P00AtanP3 : Rat := ((438521663458466544001415662287292221466123106855792449 : Rat) / (1 * 2 ^ 210))
def q11EdgeS003G033082P00AtanP4 : Rat := ((333161445073581458525642686061686591415254697254214850789177513117638401 : Rat) / (1 * 2 ^ 280))
def q11EdgeS003G033082P00AtanP5 : Rat := ((253115313866426096989561103165744599128159648553884939974033294404082024720155997188333249 : Rat) / (1 * 2 ^ 350))
def q11EdgeS003G033082P00AtanP6 : Rat := ((192301249322380591820918513129541541041231209849281421038268285002987808173185105521374963570833903765417601 : Rat) / (1 * 2 ^ 420))
theorem q11EdgeS003G033082P00AtanH6_exact : hsum (-q11EdgeS003G033082P00AtanDown ^ 2) 6 0 = q11EdgeS003G033082P00AtanH6 := by
  have hBridge1 : q11EdgeS003G033082P00AtanDown = N3.frac (-871629343) (34359738368) := rfl
  have hInt2 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-871629343 : Int) * (-871629343 : Int) * (((1 * 2 ^ 70 : Nat) : Int) : Int) = (759737711578611649 : Int) * 34359738368 * 34359738368 := rfl
  have hBridge6 : (q11EdgeS003G033082P00AtanDown * q11EdgeS003G033082P00AtanDown) = N3.frac (759737711578611649) (((1 * 2 ^ 70 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G033082P00AtanDown ^ 2) = (q11EdgeS003G033082P00AtanDown * q11EdgeS003G033082P00AtanDown) := pow_two q11EdgeS003G033082P00AtanDown
  have hBridge8 : (q11EdgeS003G033082P00AtanDown ^ 2) = N3.frac (759737711578611649) (((1 * 2 ^ 70 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G033082P00AtanDown ^ 2)) = N3.frac (-759737711578611649) (((1 * 2 ^ 70 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (759737711578611649) (((1 * 2 ^ 70 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G033082P00AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS003G033082P00AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS003G033082P00AtanH5_exact : hsum (-q11EdgeS003G033082P00AtanDown ^ 2) 5 1 = q11EdgeS003G033082P00AtanH5 := by
  have hBridge1 : q11EdgeS003G033082P00AtanDown = N3.frac (-871629343) (34359738368) := rfl
  have hInt2 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-871629343 : Int) * (-871629343 : Int) * (((1 * 2 ^ 70 : Nat) : Int) : Int) = (759737711578611649 : Int) * 34359738368 * 34359738368 := rfl
  have hBridge6 : (q11EdgeS003G033082P00AtanDown * q11EdgeS003G033082P00AtanDown) = N3.frac (759737711578611649) (((1 * 2 ^ 70 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G033082P00AtanDown ^ 2) = (q11EdgeS003G033082P00AtanDown * q11EdgeS003G033082P00AtanDown) := pow_two q11EdgeS003G033082P00AtanDown
  have hBridge8 : (q11EdgeS003G033082P00AtanDown ^ 2) = N3.frac (759737711578611649) (((1 * 2 ^ 70 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G033082P00AtanDown ^ 2)) = N3.frac (-759737711578611649) (((1 * 2 ^ 70 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (759737711578611649) (((1 * 2 ^ 70 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G033082P00AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G033082P00AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-759737711578611649 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 70 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS003G033082P00AtanDown ^ 2)) * q11EdgeS003G033082P00AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS003G033082P00AtanDown ^ 2)) * q11EdgeS003G033082P00AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS003G033082P00AtanDown ^ 2)) * q11EdgeS003G033082P00AtanH6)) = q11EdgeS003G033082P00AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G033082P00AtanDown ^ 2) 5 0 q11EdgeS003G033082P00AtanH6 q11EdgeS003G033082P00AtanH5 q11EdgeS003G033082P00AtanH6_exact hBridge33
private theorem root158SharedFracBridge_6418804418dc92f8 : q11EdgeS003G033082P00AtanH4 = N3.frac (12979670188487316832823) (((99 * 2 ^ 70 : Nat) : Int)) := by simp only [q11EdgeS003G033082P00AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G033082P00AtanH4_exact : hsum (-q11EdgeS003G033082P00AtanDown ^ 2) 4 2 = q11EdgeS003G033082P00AtanH4 := by
  have hBridge1 : q11EdgeS003G033082P00AtanDown = N3.frac (-871629343) (34359738368) := rfl
  have hInt2 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-871629343 : Int) * (-871629343 : Int) * (((1 * 2 ^ 70 : Nat) : Int) : Int) = (759737711578611649 : Int) * 34359738368 * 34359738368 := rfl
  have hBridge6 : (q11EdgeS003G033082P00AtanDown * q11EdgeS003G033082P00AtanDown) = N3.frac (759737711578611649) (((1 * 2 ^ 70 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G033082P00AtanDown ^ 2) = (q11EdgeS003G033082P00AtanDown * q11EdgeS003G033082P00AtanDown) := pow_two q11EdgeS003G033082P00AtanDown
  have hBridge8 : (q11EdgeS003G033082P00AtanDown ^ 2) = N3.frac (759737711578611649) (((1 * 2 ^ 70 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G033082P00AtanDown ^ 2)) = N3.frac (-759737711578611649) (((1 * 2 ^ 70 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (759737711578611649) (((1 * 2 ^ 70 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G033082P00AtanH4 = N3.frac (12979670188487316832823) (((99 * 2 ^ 70 : Nat) : Int)) := root158SharedFracBridge_6418804418dc92f8
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G033082P00AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-759737711578611649 : Int) * (1 : Int) * (((11 * 2 ^ 70 : Nat) : Int) : Int) = (-759737711578611649 : Int) * ((1 * 2 ^ 70 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS003G033082P00AtanDown ^ 2)) * q11EdgeS003G033082P00AtanH5) = N3.frac (-759737711578611649) (((11 * 2 ^ 70 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 70 : Nat) : Int) + (-759737711578611649 : Int) * 9) * (((99 * 2 ^ 70 : Nat) : Int) : Int) = (12979670188487316832823 : Int) * 9 * ((11 * 2 ^ 70 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS003G033082P00AtanDown ^ 2)) * q11EdgeS003G033082P00AtanH5)) = N3.frac (12979670188487316832823) (((99 * 2 ^ 70 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (12979670188487316832823 : Int) * ((99 * 2 ^ 70 : Nat) : Int) = (12979670188487316832823 : Int) * ((99 * 2 ^ 70 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS003G033082P00AtanDown ^ 2)) * q11EdgeS003G033082P00AtanH5)) = q11EdgeS003G033082P00AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G033082P00AtanDown ^ 2) 4 1 q11EdgeS003G033082P00AtanH5 q11EdgeS003G033082P00AtanH4 q11EdgeS003G033082P00AtanH5_exact hBridge33
private theorem root158SharedFracBridge_df289f44fd664763 : q11EdgeS003G033082P00AtanH3 = N3.frac (137916832901425905321151894291737089604767935) (((693 * 2 ^ 140 : Nat) : Int)) := by simp only [q11EdgeS003G033082P00AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G033082P00AtanH3_exact : hsum (-q11EdgeS003G033082P00AtanDown ^ 2) 3 3 = q11EdgeS003G033082P00AtanH3 := by
  have hBridge1 : q11EdgeS003G033082P00AtanDown = N3.frac (-871629343) (34359738368) := rfl
  have hInt2 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-871629343 : Int) * (-871629343 : Int) * (((1 * 2 ^ 70 : Nat) : Int) : Int) = (759737711578611649 : Int) * 34359738368 * 34359738368 := rfl
  have hBridge6 : (q11EdgeS003G033082P00AtanDown * q11EdgeS003G033082P00AtanDown) = N3.frac (759737711578611649) (((1 * 2 ^ 70 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G033082P00AtanDown ^ 2) = (q11EdgeS003G033082P00AtanDown * q11EdgeS003G033082P00AtanDown) := pow_two q11EdgeS003G033082P00AtanDown
  have hBridge8 : (q11EdgeS003G033082P00AtanDown ^ 2) = N3.frac (759737711578611649) (((1 * 2 ^ 70 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G033082P00AtanDown ^ 2)) = N3.frac (-759737711578611649) (((1 * 2 ^ 70 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (759737711578611649) (((1 * 2 ^ 70 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G033082P00AtanH3 = N3.frac (137916832901425905321151894291737089604767935) (((693 * 2 ^ 140 : Nat) : Int)) := root158SharedFracBridge_df289f44fd664763
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G033082P00AtanH4 = N3.frac (12979670188487316832823) (((99 * 2 ^ 70 : Nat) : Int)) := root158SharedFracBridge_6418804418dc92f8
  have hInt20 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 140 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 140 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-759737711578611649 : Int) * (12979670188487316832823 : Int) * (((99 * 2 ^ 140 : Nat) : Int) : Int) = (-9861144926046481014337502896378173355127 : Int) * ((1 * 2 ^ 70 : Nat) : Int) * ((99 * 2 ^ 70 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G033082P00AtanDown ^ 2)) * q11EdgeS003G033082P00AtanH4) = N3.frac (-9861144926046481014337502896378173355127) (((99 * 2 ^ 140 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 140 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 140 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 140 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 140 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 140 : Nat) : Int) + (-9861144926046481014337502896378173355127 : Int) * 7) * (((693 * 2 ^ 140 : Nat) : Int) : Int) = (137916832901425905321151894291737089604767935 : Int) * 7 * ((99 * 2 ^ 140 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS003G033082P00AtanDown ^ 2)) * q11EdgeS003G033082P00AtanH4)) = N3.frac (137916832901425905321151894291737089604767935) (((693 * 2 ^ 140 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 140 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 140 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 140 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 140 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (137916832901425905321151894291737089604767935 : Int) * ((693 * 2 ^ 140 : Nat) : Int) = (137916832901425905321151894291737089604767935 : Int) * ((693 * 2 ^ 140 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS003G033082P00AtanDown ^ 2)) * q11EdgeS003G033082P00AtanH4)) = q11EdgeS003G033082P00AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G033082P00AtanDown ^ 2) 3 2 q11EdgeS003G033082P00AtanH4 q11EdgeS003G033082P00AtanH3 q11EdgeS003G033082P00AtanH4_exact hBridge33
private theorem root158SharedFracBridge_c58b93a8bfb02316 : q11EdgeS003G033082P00AtanH2 = N3.frac (1139810755128512291753119912724335360579007235033501983709922679557) (((3465 * 2 ^ 210 : Nat) : Int)) := by simp only [q11EdgeS003G033082P00AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G033082P00AtanH2_exact : hsum (-q11EdgeS003G033082P00AtanDown ^ 2) 2 4 = q11EdgeS003G033082P00AtanH2 := by
  have hBridge1 : q11EdgeS003G033082P00AtanDown = N3.frac (-871629343) (34359738368) := rfl
  have hInt2 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-871629343 : Int) * (-871629343 : Int) * (((1 * 2 ^ 70 : Nat) : Int) : Int) = (759737711578611649 : Int) * 34359738368 * 34359738368 := rfl
  have hBridge6 : (q11EdgeS003G033082P00AtanDown * q11EdgeS003G033082P00AtanDown) = N3.frac (759737711578611649) (((1 * 2 ^ 70 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G033082P00AtanDown ^ 2) = (q11EdgeS003G033082P00AtanDown * q11EdgeS003G033082P00AtanDown) := pow_two q11EdgeS003G033082P00AtanDown
  have hBridge8 : (q11EdgeS003G033082P00AtanDown ^ 2) = N3.frac (759737711578611649) (((1 * 2 ^ 70 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G033082P00AtanDown ^ 2)) = N3.frac (-759737711578611649) (((1 * 2 ^ 70 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (759737711578611649) (((1 * 2 ^ 70 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G033082P00AtanH2 = N3.frac (1139810755128512291753119912724335360579007235033501983709922679557) (((3465 * 2 ^ 210 : Nat) : Int)) := root158SharedFracBridge_c58b93a8bfb02316
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G033082P00AtanH3 = N3.frac (137916832901425905321151894291737089604767935) (((693 * 2 ^ 140 : Nat) : Int)) := root158SharedFracBridge_df289f44fd664763
  have hInt20 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 140 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 140 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 210 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 210 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-759737711578611649 : Int) * (137916832901425905321151894291737089604767935 : Int) * (((693 * 2 ^ 210 : Nat) : Int) : Int) = (-104780619016699092054746157581707874805743970113772318132674815 : Int) * ((1 * 2 ^ 70 : Nat) : Int) * ((693 * 2 ^ 140 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G033082P00AtanDown ^ 2)) * q11EdgeS003G033082P00AtanH3) = N3.frac (-104780619016699092054746157581707874805743970113772318132674815) (((693 * 2 ^ 210 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 210 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 210 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 210 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 210 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 210 : Nat) : Int) + (-104780619016699092054746157581707874805743970113772318132674815 : Int) * 5) * (((3465 * 2 ^ 210 : Nat) : Int) : Int) = (1139810755128512291753119912724335360579007235033501983709922679557 : Int) * 5 * ((693 * 2 ^ 210 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS003G033082P00AtanDown ^ 2)) * q11EdgeS003G033082P00AtanH3)) = N3.frac (1139810755128512291753119912724335360579007235033501983709922679557) (((3465 * 2 ^ 210 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 210 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 210 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 210 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 210 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (1139810755128512291753119912724335360579007235033501983709922679557 : Int) * ((3465 * 2 ^ 210 : Nat) : Int) = (1139810755128512291753119912724335360579007235033501983709922679557 : Int) * ((3465 * 2 ^ 210 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS003G033082P00AtanDown ^ 2)) * q11EdgeS003G033082P00AtanH3)) = q11EdgeS003G033082P00AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G033082P00AtanDown ^ 2) 2 3 q11EdgeS003G033082P00AtanH3 q11EdgeS003G033082P00AtanH2 q11EdgeS003G033082P00AtanH3_exact hBridge33
private theorem root158SharedFracBridge_8a72b3581c6c74fc : q11EdgeS003G033082P00AtanH1 = N3.frac (2242916613305983051692033779177514589037541080748410726269379932150841658238707841033787) (((3465 * 2 ^ 280 : Nat) : Int)) := by simp only [q11EdgeS003G033082P00AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G033082P00AtanH1_exact : hsum (-q11EdgeS003G033082P00AtanDown ^ 2) 1 5 = q11EdgeS003G033082P00AtanH1 := by
  have hBridge1 : q11EdgeS003G033082P00AtanDown = N3.frac (-871629343) (34359738368) := rfl
  have hInt2 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-871629343 : Int) * (-871629343 : Int) * (((1 * 2 ^ 70 : Nat) : Int) : Int) = (759737711578611649 : Int) * 34359738368 * 34359738368 := rfl
  have hBridge6 : (q11EdgeS003G033082P00AtanDown * q11EdgeS003G033082P00AtanDown) = N3.frac (759737711578611649) (((1 * 2 ^ 70 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G033082P00AtanDown ^ 2) = (q11EdgeS003G033082P00AtanDown * q11EdgeS003G033082P00AtanDown) := pow_two q11EdgeS003G033082P00AtanDown
  have hBridge8 : (q11EdgeS003G033082P00AtanDown ^ 2) = N3.frac (759737711578611649) (((1 * 2 ^ 70 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G033082P00AtanDown ^ 2)) = N3.frac (-759737711578611649) (((1 * 2 ^ 70 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (759737711578611649) (((1 * 2 ^ 70 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G033082P00AtanH1 = N3.frac (2242916613305983051692033779177514589037541080748410726269379932150841658238707841033787) (((3465 * 2 ^ 280 : Nat) : Int)) := root158SharedFracBridge_8a72b3581c6c74fc
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G033082P00AtanH2 = N3.frac (1139810755128512291753119912724335360579007235033501983709922679557) (((3465 * 2 ^ 210 : Nat) : Int)) := root158SharedFracBridge_c58b93a8bfb02316
  have hInt20 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 210 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 210 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 280 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 280 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-759737711578611649 : Int) * (1139810755128512291753119912724335360579007235033501983709922679557 : Int) * (((3465 * 2 ^ 280 : Nat) : Int) : Int) = (-865957214734025219944723203649748134438818356810420776463401097592791173307974359493 : Int) * ((1 * 2 ^ 70 : Nat) : Int) * ((3465 * 2 ^ 210 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G033082P00AtanDown ^ 2)) * q11EdgeS003G033082P00AtanH2) = N3.frac (-865957214734025219944723203649748134438818356810420776463401097592791173307974359493) (((3465 * 2 ^ 280 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 280 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 280 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 280 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 280 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 280 : Nat) : Int) + (-865957214734025219944723203649748134438818356810420776463401097592791173307974359493 : Int) * 3) * (((3465 * 2 ^ 280 : Nat) : Int) : Int) = (2242916613305983051692033779177514589037541080748410726269379932150841658238707841033787 : Int) * 3 * ((3465 * 2 ^ 280 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS003G033082P00AtanDown ^ 2)) * q11EdgeS003G033082P00AtanH2)) = N3.frac (2242916613305983051692033779177514589037541080748410726269379932150841658238707841033787) (((3465 * 2 ^ 280 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 280 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 280 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 280 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 280 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (2242916613305983051692033779177514589037541080748410726269379932150841658238707841033787 : Int) * ((3465 * 2 ^ 280 : Nat) : Int) = (2242916613305983051692033779177514589037541080748410726269379932150841658238707841033787 : Int) * ((3465 * 2 ^ 280 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS003G033082P00AtanDown ^ 2)) * q11EdgeS003G033082P00AtanH2)) = q11EdgeS003G033082P00AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G033082P00AtanDown ^ 2) 1 4 q11EdgeS003G033082P00AtanH2 q11EdgeS003G033082P00AtanH1 q11EdgeS003G033082P00AtanH2_exact hBridge33
private theorem root158SharedFracBridge_056ee0f367caa11a : q11EdgeS003G033082P00AtanH0 = N3.frac (7945268676070543050345002631606298665558419596734253261051044502112190136357696833167258132138014157550987397) (((3465 * 2 ^ 350 : Nat) : Int)) := by simp only [q11EdgeS003G033082P00AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G033082P00AtanH0_exact : hsum (-q11EdgeS003G033082P00AtanDown ^ 2) 0 6 = q11EdgeS003G033082P00AtanH0 := by
  have hBridge1 : q11EdgeS003G033082P00AtanDown = N3.frac (-871629343) (34359738368) := rfl
  have hInt2 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-871629343 : Int) * (-871629343 : Int) * (((1 * 2 ^ 70 : Nat) : Int) : Int) = (759737711578611649 : Int) * 34359738368 * 34359738368 := rfl
  have hBridge6 : (q11EdgeS003G033082P00AtanDown * q11EdgeS003G033082P00AtanDown) = N3.frac (759737711578611649) (((1 * 2 ^ 70 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G033082P00AtanDown ^ 2) = (q11EdgeS003G033082P00AtanDown * q11EdgeS003G033082P00AtanDown) := pow_two q11EdgeS003G033082P00AtanDown
  have hBridge8 : (q11EdgeS003G033082P00AtanDown ^ 2) = N3.frac (759737711578611649) (((1 * 2 ^ 70 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G033082P00AtanDown ^ 2)) = N3.frac (-759737711578611649) (((1 * 2 ^ 70 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (759737711578611649) (((1 * 2 ^ 70 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G033082P00AtanH0 = N3.frac (7945268676070543050345002631606298665558419596734253261051044502112190136357696833167258132138014157550987397) (((3465 * 2 ^ 350 : Nat) : Int)) := root158SharedFracBridge_056ee0f367caa11a
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G033082P00AtanH1 = N3.frac (2242916613305983051692033779177514589037541080748410726269379932150841658238707841033787) (((3465 * 2 ^ 280 : Nat) : Int)) := root158SharedFracBridge_8a72b3581c6c74fc
  have hInt20 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 280 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 280 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 350 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 350 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-759737711578611649 : Int) * (2242916613305983051692033779177514589037541080748410726269379932150841658238707841033787 : Int) * (((3465 * 2 ^ 350 : Nat) : Int) : Int) = (-1704028335054737386491770615432584301678090733840832699700826363497629288903026795356154388571346360784763 : Int) * ((1 * 2 ^ 70 : Nat) : Int) * ((3465 * 2 ^ 280 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G033082P00AtanDown ^ 2)) * q11EdgeS003G033082P00AtanH1) = N3.frac (-1704028335054737386491770615432584301678090733840832699700826363497629288903026795356154388571346360784763) (((3465 * 2 ^ 350 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 350 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 350 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 350 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 350 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 350 : Nat) : Int) + (-1704028335054737386491770615432584301678090733840832699700826363497629288903026795356154388571346360784763 : Int) * 1) * (((3465 * 2 ^ 350 : Nat) : Int) : Int) = (7945268676070543050345002631606298665558419596734253261051044502112190136357696833167258132138014157550987397 : Int) * 1 * ((3465 * 2 ^ 350 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS003G033082P00AtanDown ^ 2)) * q11EdgeS003G033082P00AtanH1)) = N3.frac (7945268676070543050345002631606298665558419596734253261051044502112190136357696833167258132138014157550987397) (((3465 * 2 ^ 350 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 350 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 350 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 350 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 350 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (7945268676070543050345002631606298665558419596734253261051044502112190136357696833167258132138014157550987397 : Int) * ((3465 * 2 ^ 350 : Nat) : Int) = (7945268676070543050345002631606298665558419596734253261051044502112190136357696833167258132138014157550987397 : Int) * ((3465 * 2 ^ 350 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS003G033082P00AtanDown ^ 2)) * q11EdgeS003G033082P00AtanH1)) = q11EdgeS003G033082P00AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G033082P00AtanDown ^ 2) 0 5 q11EdgeS003G033082P00AtanH1 q11EdgeS003G033082P00AtanH0 q11EdgeS003G033082P00AtanH1_exact hBridge33
theorem q11EdgeS003G033082P00AtanP0_exact : (q11EdgeS003G033082P00AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS003G033082P00AtanP0 := by
  have hBridge1 : q11EdgeS003G033082P00AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS003G033082P00AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_49f5a00a10c95f9e : q11EdgeS003G033082P00AtanP1 = N3.frac (759737711578611649) (((1 * 2 ^ 70 : Nat) : Int)) := by simp only [q11EdgeS003G033082P00AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G033082P00AtanP1_exact : (q11EdgeS003G033082P00AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS003G033082P00AtanP1 := by
  have hBridge1 : q11EdgeS003G033082P00AtanP1 = N3.frac (759737711578611649) (((1 * 2 ^ 70 : Nat) : Int)) := root158SharedFracBridge_49f5a00a10c95f9e
  have hBridge2 : q11EdgeS003G033082P00AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS003G033082P00AtanDown = N3.frac (-871629343) (34359738368) := rfl
  have hInt4 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-871629343 : Int) * (-871629343 : Int) * (((1 * 2 ^ 70 : Nat) : Int) : Int) = (759737711578611649 : Int) * 34359738368 * 34359738368 := rfl
  have hBridge8 : (q11EdgeS003G033082P00AtanDown * q11EdgeS003G033082P00AtanDown) = N3.frac (759737711578611649) (((1 * 2 ^ 70 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G033082P00AtanDown ^ 2) = (q11EdgeS003G033082P00AtanDown * q11EdgeS003G033082P00AtanDown) := pow_two q11EdgeS003G033082P00AtanDown
  have hBridge10 : (q11EdgeS003G033082P00AtanDown ^ 2) = N3.frac (759737711578611649) (((1 * 2 ^ 70 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (759737711578611649 : Int) * (((1 * 2 ^ 70 : Nat) : Int) : Int) = (759737711578611649 : Int) * 1 * ((1 * 2 ^ 70 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G033082P00AtanP0 * (q11EdgeS003G033082P00AtanDown ^ 2)) = N3.frac (759737711578611649) (((1 * 2 ^ 70 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (759737711578611649 : Int) * ((1 * 2 ^ 70 : Nat) : Int) = (759737711578611649 : Int) * ((1 * 2 ^ 70 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G033082P00AtanP0 * (q11EdgeS003G033082P00AtanDown ^ 2)) = q11EdgeS003G033082P00AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G033082P00AtanDown ^ 2) 0 q11EdgeS003G033082P00AtanP0 q11EdgeS003G033082P00AtanP1 q11EdgeS003G033082P00AtanP0_exact hBridge19
private theorem root158SharedFracBridge_71fd8233adaa9be4 : q11EdgeS003G033082P00AtanP2 = N3.frac (577201390394705700873182318358499201) (((1 * 2 ^ 140 : Nat) : Int)) := by simp only [q11EdgeS003G033082P00AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G033082P00AtanP2_exact : (q11EdgeS003G033082P00AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS003G033082P00AtanP2 := by
  have hBridge1 : q11EdgeS003G033082P00AtanP2 = N3.frac (577201390394705700873182318358499201) (((1 * 2 ^ 140 : Nat) : Int)) := root158SharedFracBridge_71fd8233adaa9be4
  have hBridge2 : q11EdgeS003G033082P00AtanP1 = N3.frac (759737711578611649) (((1 * 2 ^ 70 : Nat) : Int)) := root158SharedFracBridge_49f5a00a10c95f9e
  have hBridge3 : q11EdgeS003G033082P00AtanDown = N3.frac (-871629343) (34359738368) := rfl
  have hInt4 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-871629343 : Int) * (-871629343 : Int) * (((1 * 2 ^ 70 : Nat) : Int) : Int) = (759737711578611649 : Int) * 34359738368 * 34359738368 := rfl
  have hBridge8 : (q11EdgeS003G033082P00AtanDown * q11EdgeS003G033082P00AtanDown) = N3.frac (759737711578611649) (((1 * 2 ^ 70 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G033082P00AtanDown ^ 2) = (q11EdgeS003G033082P00AtanDown * q11EdgeS003G033082P00AtanDown) := pow_two q11EdgeS003G033082P00AtanDown
  have hBridge10 : (q11EdgeS003G033082P00AtanDown ^ 2) = N3.frac (759737711578611649) (((1 * 2 ^ 70 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 140 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 140 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (759737711578611649 : Int) * (759737711578611649 : Int) * (((1 * 2 ^ 140 : Nat) : Int) : Int) = (577201390394705700873182318358499201 : Int) * ((1 * 2 ^ 70 : Nat) : Int) * ((1 * 2 ^ 70 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G033082P00AtanP1 * (q11EdgeS003G033082P00AtanDown ^ 2)) = N3.frac (577201390394705700873182318358499201) (((1 * 2 ^ 140 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 140 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 140 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 140 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 140 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (577201390394705700873182318358499201 : Int) * ((1 * 2 ^ 140 : Nat) : Int) = (577201390394705700873182318358499201 : Int) * ((1 * 2 ^ 140 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G033082P00AtanP1 * (q11EdgeS003G033082P00AtanDown ^ 2)) = q11EdgeS003G033082P00AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G033082P00AtanDown ^ 2) 1 q11EdgeS003G033082P00AtanP1 q11EdgeS003G033082P00AtanP2 q11EdgeS003G033082P00AtanP1_exact hBridge19
private theorem root158SharedFracBridge_ed10b959d6f5b672 : q11EdgeS003G033082P00AtanP3 = N3.frac (438521663458466544001415662287292221466123106855792449) (((1 * 2 ^ 210 : Nat) : Int)) := by simp only [q11EdgeS003G033082P00AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G033082P00AtanP3_exact : (q11EdgeS003G033082P00AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS003G033082P00AtanP3 := by
  have hBridge1 : q11EdgeS003G033082P00AtanP3 = N3.frac (438521663458466544001415662287292221466123106855792449) (((1 * 2 ^ 210 : Nat) : Int)) := root158SharedFracBridge_ed10b959d6f5b672
  have hBridge2 : q11EdgeS003G033082P00AtanP2 = N3.frac (577201390394705700873182318358499201) (((1 * 2 ^ 140 : Nat) : Int)) := root158SharedFracBridge_71fd8233adaa9be4
  have hBridge3 : q11EdgeS003G033082P00AtanDown = N3.frac (-871629343) (34359738368) := rfl
  have hInt4 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-871629343 : Int) * (-871629343 : Int) * (((1 * 2 ^ 70 : Nat) : Int) : Int) = (759737711578611649 : Int) * 34359738368 * 34359738368 := rfl
  have hBridge8 : (q11EdgeS003G033082P00AtanDown * q11EdgeS003G033082P00AtanDown) = N3.frac (759737711578611649) (((1 * 2 ^ 70 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G033082P00AtanDown ^ 2) = (q11EdgeS003G033082P00AtanDown * q11EdgeS003G033082P00AtanDown) := pow_two q11EdgeS003G033082P00AtanDown
  have hBridge10 : (q11EdgeS003G033082P00AtanDown ^ 2) = N3.frac (759737711578611649) (((1 * 2 ^ 70 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 140 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 140 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 210 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 210 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (577201390394705700873182318358499201 : Int) * (759737711578611649 : Int) * (((1 * 2 ^ 210 : Nat) : Int) : Int) = (438521663458466544001415662287292221466123106855792449 : Int) * ((1 * 2 ^ 140 : Nat) : Int) * ((1 * 2 ^ 70 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G033082P00AtanP2 * (q11EdgeS003G033082P00AtanDown ^ 2)) = N3.frac (438521663458466544001415662287292221466123106855792449) (((1 * 2 ^ 210 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 210 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 210 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 210 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 210 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (438521663458466544001415662287292221466123106855792449 : Int) * ((1 * 2 ^ 210 : Nat) : Int) = (438521663458466544001415662287292221466123106855792449 : Int) * ((1 * 2 ^ 210 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G033082P00AtanP2 * (q11EdgeS003G033082P00AtanDown ^ 2)) = q11EdgeS003G033082P00AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G033082P00AtanDown ^ 2) 2 q11EdgeS003G033082P00AtanP2 q11EdgeS003G033082P00AtanP3 q11EdgeS003G033082P00AtanP2_exact hBridge19
private theorem root158SharedFracBridge_463a059608d9ca8f : q11EdgeS003G033082P00AtanP4 = N3.frac (333161445073581458525642686061686591415254697254214850789177513117638401) (((1 * 2 ^ 280 : Nat) : Int)) := by simp only [q11EdgeS003G033082P00AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G033082P00AtanP4_exact : (q11EdgeS003G033082P00AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS003G033082P00AtanP4 := by
  have hBridge1 : q11EdgeS003G033082P00AtanP4 = N3.frac (333161445073581458525642686061686591415254697254214850789177513117638401) (((1 * 2 ^ 280 : Nat) : Int)) := root158SharedFracBridge_463a059608d9ca8f
  have hBridge2 : q11EdgeS003G033082P00AtanP3 = N3.frac (438521663458466544001415662287292221466123106855792449) (((1 * 2 ^ 210 : Nat) : Int)) := root158SharedFracBridge_ed10b959d6f5b672
  have hBridge3 : q11EdgeS003G033082P00AtanDown = N3.frac (-871629343) (34359738368) := rfl
  have hInt4 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-871629343 : Int) * (-871629343 : Int) * (((1 * 2 ^ 70 : Nat) : Int) : Int) = (759737711578611649 : Int) * 34359738368 * 34359738368 := rfl
  have hBridge8 : (q11EdgeS003G033082P00AtanDown * q11EdgeS003G033082P00AtanDown) = N3.frac (759737711578611649) (((1 * 2 ^ 70 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G033082P00AtanDown ^ 2) = (q11EdgeS003G033082P00AtanDown * q11EdgeS003G033082P00AtanDown) := pow_two q11EdgeS003G033082P00AtanDown
  have hBridge10 : (q11EdgeS003G033082P00AtanDown ^ 2) = N3.frac (759737711578611649) (((1 * 2 ^ 70 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 210 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 210 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 280 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 280 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (438521663458466544001415662287292221466123106855792449 : Int) * (759737711578611649 : Int) * (((1 * 2 ^ 280 : Nat) : Int) : Int) = (333161445073581458525642686061686591415254697254214850789177513117638401 : Int) * ((1 * 2 ^ 210 : Nat) : Int) * ((1 * 2 ^ 70 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G033082P00AtanP3 * (q11EdgeS003G033082P00AtanDown ^ 2)) = N3.frac (333161445073581458525642686061686591415254697254214850789177513117638401) (((1 * 2 ^ 280 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 280 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 280 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 280 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 280 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (333161445073581458525642686061686591415254697254214850789177513117638401 : Int) * ((1 * 2 ^ 280 : Nat) : Int) = (333161445073581458525642686061686591415254697254214850789177513117638401 : Int) * ((1 * 2 ^ 280 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G033082P00AtanP3 * (q11EdgeS003G033082P00AtanDown ^ 2)) = q11EdgeS003G033082P00AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G033082P00AtanDown ^ 2) 3 q11EdgeS003G033082P00AtanP3 q11EdgeS003G033082P00AtanP4 q11EdgeS003G033082P00AtanP3_exact hBridge19
private theorem root158SharedFracBridge_a891dbcc4d125dc0 : q11EdgeS003G033082P00AtanP5 = N3.frac (253115313866426096989561103165744599128159648553884939974033294404082024720155997188333249) (((1 * 2 ^ 350 : Nat) : Int)) := by simp only [q11EdgeS003G033082P00AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G033082P00AtanP5_exact : (q11EdgeS003G033082P00AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS003G033082P00AtanP5 := by
  have hBridge1 : q11EdgeS003G033082P00AtanP5 = N3.frac (253115313866426096989561103165744599128159648553884939974033294404082024720155997188333249) (((1 * 2 ^ 350 : Nat) : Int)) := root158SharedFracBridge_a891dbcc4d125dc0
  have hBridge2 : q11EdgeS003G033082P00AtanP4 = N3.frac (333161445073581458525642686061686591415254697254214850789177513117638401) (((1 * 2 ^ 280 : Nat) : Int)) := root158SharedFracBridge_463a059608d9ca8f
  have hBridge3 : q11EdgeS003G033082P00AtanDown = N3.frac (-871629343) (34359738368) := rfl
  have hInt4 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-871629343 : Int) * (-871629343 : Int) * (((1 * 2 ^ 70 : Nat) : Int) : Int) = (759737711578611649 : Int) * 34359738368 * 34359738368 := rfl
  have hBridge8 : (q11EdgeS003G033082P00AtanDown * q11EdgeS003G033082P00AtanDown) = N3.frac (759737711578611649) (((1 * 2 ^ 70 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G033082P00AtanDown ^ 2) = (q11EdgeS003G033082P00AtanDown * q11EdgeS003G033082P00AtanDown) := pow_two q11EdgeS003G033082P00AtanDown
  have hBridge10 : (q11EdgeS003G033082P00AtanDown ^ 2) = N3.frac (759737711578611649) (((1 * 2 ^ 70 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 280 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 280 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 350 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 350 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (333161445073581458525642686061686591415254697254214850789177513117638401 : Int) * (759737711578611649 : Int) * (((1 * 2 ^ 350 : Nat) : Int) : Int) = (253115313866426096989561103165744599128159648553884939974033294404082024720155997188333249 : Int) * ((1 * 2 ^ 280 : Nat) : Int) * ((1 * 2 ^ 70 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G033082P00AtanP4 * (q11EdgeS003G033082P00AtanDown ^ 2)) = N3.frac (253115313866426096989561103165744599128159648553884939974033294404082024720155997188333249) (((1 * 2 ^ 350 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 350 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 350 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 350 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 350 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (253115313866426096989561103165744599128159648553884939974033294404082024720155997188333249 : Int) * ((1 * 2 ^ 350 : Nat) : Int) = (253115313866426096989561103165744599128159648553884939974033294404082024720155997188333249 : Int) * ((1 * 2 ^ 350 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G033082P00AtanP4 * (q11EdgeS003G033082P00AtanDown ^ 2)) = q11EdgeS003G033082P00AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G033082P00AtanDown ^ 2) 4 q11EdgeS003G033082P00AtanP4 q11EdgeS003G033082P00AtanP5 q11EdgeS003G033082P00AtanP4_exact hBridge19
private theorem root158SharedFracBridge_95ce51f27c86db68 : q11EdgeS003G033082P00AtanP6 = N3.frac (192301249322380591820918513129541541041231209849281421038268285002987808173185105521374963570833903765417601) (((1 * 2 ^ 420 : Nat) : Int)) := by simp only [q11EdgeS003G033082P00AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G033082P00AtanP6_exact : (q11EdgeS003G033082P00AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS003G033082P00AtanP6 := by
  have hBridge1 : q11EdgeS003G033082P00AtanP6 = N3.frac (192301249322380591820918513129541541041231209849281421038268285002987808173185105521374963570833903765417601) (((1 * 2 ^ 420 : Nat) : Int)) := root158SharedFracBridge_95ce51f27c86db68
  have hBridge2 : q11EdgeS003G033082P00AtanP5 = N3.frac (253115313866426096989561103165744599128159648553884939974033294404082024720155997188333249) (((1 * 2 ^ 350 : Nat) : Int)) := root158SharedFracBridge_a891dbcc4d125dc0
  have hBridge3 : q11EdgeS003G033082P00AtanDown = N3.frac (-871629343) (34359738368) := rfl
  have hInt4 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-871629343 : Int) * (-871629343 : Int) * (((1 * 2 ^ 70 : Nat) : Int) : Int) = (759737711578611649 : Int) * 34359738368 * 34359738368 := rfl
  have hBridge8 : (q11EdgeS003G033082P00AtanDown * q11EdgeS003G033082P00AtanDown) = N3.frac (759737711578611649) (((1 * 2 ^ 70 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G033082P00AtanDown ^ 2) = (q11EdgeS003G033082P00AtanDown * q11EdgeS003G033082P00AtanDown) := pow_two q11EdgeS003G033082P00AtanDown
  have hBridge10 : (q11EdgeS003G033082P00AtanDown ^ 2) = N3.frac (759737711578611649) (((1 * 2 ^ 70 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 350 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 350 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 420 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 420 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (253115313866426096989561103165744599128159648553884939974033294404082024720155997188333249 : Int) * (759737711578611649 : Int) * (((1 * 2 ^ 420 : Nat) : Int) : Int) = (192301249322380591820918513129541541041231209849281421038268285002987808173185105521374963570833903765417601 : Int) * ((1 * 2 ^ 350 : Nat) : Int) * ((1 * 2 ^ 70 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G033082P00AtanP5 * (q11EdgeS003G033082P00AtanDown ^ 2)) = N3.frac (192301249322380591820918513129541541041231209849281421038268285002987808173185105521374963570833903765417601) (((1 * 2 ^ 420 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 420 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 420 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 420 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 420 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (192301249322380591820918513129541541041231209849281421038268285002987808173185105521374963570833903765417601 : Int) * ((1 * 2 ^ 420 : Nat) : Int) = (192301249322380591820918513129541541041231209849281421038268285002987808173185105521374963570833903765417601 : Int) * ((1 * 2 ^ 420 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G033082P00AtanP5 * (q11EdgeS003G033082P00AtanDown ^ 2)) = q11EdgeS003G033082P00AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G033082P00AtanDown ^ 2) 5 q11EdgeS003G033082P00AtanP5 q11EdgeS003G033082P00AtanP6 q11EdgeS003G033082P00AtanP5_exact hBridge19
def q11EdgeS003G033082P00AtanSeries : QI := ⟨((-8175985761274869641349731768284329499420638376310492583578906358788723236865814244620251548938027189828813859856474834351368194084460413619 : Rat) / (3465 * 2 ^ 455)), ((-8175985760981678097982528801798539535249436737465677044017418894350862852592715427292184683700272093465447998071602596590710537602876456269 : Rat) / (3465 * 2 ^ 455))⟩
def q11EdgeS003G033082P00AtanShifted : QI := ⟨((6751744853872181697638723467292892458286792565009468075988269159377355694079281147211875405656553536814662463810514644183682716692227088485304187247008189 : Rat) / (330448150634765625 * 2 ^ 455)), ((6751744853900142622169891259468658935906352218233821015757493469014610313340564247684255198763191833921465439599585638651959355071057646100981308698256963 : Rat) / (330448150634765625 * 2 ^ 455))⟩
def q11EdgeS003G033082P00AtanPositive : QI := ⟨((41539814571088182890174338243700001331386644200717879950463407272592077538427705891542266014333817189191566697012563353056175547839619100188178674907748797 : Rat) / (330448150634765625 * 2 ^ 455)), ((41539814571116143814859222843717825784821231136311125450751147653688167428616440379963920412745199370839705853876047845734171554954149871826054123668760131 : Rat) / (330448150634765625 * 2 ^ 455))⟩
def q11EdgeS003G033082P00AtanValue : QI := ⟨((1485638095721 : Rat) / 1099511627776), ((1485638095723 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_1b22b562bd0948e3 : q11EdgeS003G033082P00AtanSeries.lo = N3.frac (-8175985761274869641349731768284329499420638376310492583578906358788723236865814244620251548938027189828813859856474834351368194084460413619) (((3465 * 2 ^ 455 : Nat) : Int)) := by simp only [q11EdgeS003G033082P00AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_9e6106ec02683f92 : q11EdgeS003G033082P00AtanSeries.hi = N3.frac (-8175985760981678097982528801798539535249436737465677044017418894350862852592715427292184683700272093465447998071602596590710537602876456269) (((3465 * 2 ^ 455 : Nat) : Int)) := by simp only [q11EdgeS003G033082P00AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G033082P00AtanSeries_exact : atser q11EdgeS003G033082P00AtanRatio = q11EdgeS003G033082P00AtanSeries := by
  refine q11Atser082_exact q11EdgeS003G033082P00AtanRatio q11EdgeS003G033082P00AtanDown q11EdgeS003G033082P00AtanUp q11EdgeS003G033082P00AtanH0 q11EdgeS003G033082P00AtanP6 q11EdgeS003G033082P00AtanSeries
    q11EdgeS003G033082P00AtanDown_exact q11EdgeS003G033082P00AtanUp_exact q11EdgeS003G033082P00AtanH0_exact q11EdgeS003G033082P00AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G033082P00AtanDown = N3.frac (-871629343) (34359738368) := rfl
  have hBridge5 : q11EdgeS003G033082P00AtanUp = N3.frac (-27892138975) (1099511627776) := rfl
  have hBridge6 : q11EdgeS003G033082P00AtanH0 = N3.frac (7945268676070543050345002631606298665558419596734253261051044502112190136357696833167258132138014157550987397) (((3465 * 2 ^ 350 : Nat) : Int)) := root158SharedFracBridge_056ee0f367caa11a
  have hBridge7 : q11EdgeS003G033082P00AtanP6 = N3.frac (192301249322380591820918513129541541041231209849281421038268285002987808173185105521374963570833903765417601) (((1 * 2 ^ 420 : Nat) : Int)) := root158SharedFracBridge_95ce51f27c86db68
  have hInt8 : 0 < (34359738368 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 34359738367 rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : (-871629343 : Int) * 1 < (0 : Int) * 34359738368 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 871629342 rfl
  have hBridge11 : q11EdgeS003G033082P00AtanDown < (0 : Rat) := by simpa only [hBridge4, hBridge1] using N3.lt hInt8 hInt9 hInt10
  have hInt12 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((3465 * 2 ^ 350 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 350 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt14 : (((3465 * 2 ^ 385 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 385 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt15 : (-871629343 : Int) * (7945268676070543050345002631606298665558419596734253261051044502112190136357696833167258132138014157550987397 : Int) * (((3465 * 2 ^ 385 : Nat) : Int) : Int) = (-6925329316081847260625430567120269140522462001219802115525529408839810400844539703686757814826864465470865633848390171 : Int) * 34359738368 * ((3465 * 2 ^ 350 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS003G033082P00AtanDown * q11EdgeS003G033082P00AtanH0) = N3.frac (-6925329316081847260625430567120269140522462001219802115525529408839810400844539703686757814826864465470865633848390171) (((3465 * 2 ^ 385 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (-q11EdgeS003G033082P00AtanDown) = N3.frac (871629343) (34359738368) := (congrArg (fun a : Rat => -a) hBridge4).trans (N3.neg (-871629343) (34359738368))
  have hInt18 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (((1 * 2 ^ 420 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 420 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (((1 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (871629343 : Int) * (192301249322380591820918513129541541041231209849281421038268285002987808173185105521374963570833903765417601 : Int) * (((1 * 2 ^ 455 : Nat) : Int) : Int) = (167615411604945790444818377255639167308975895352024294041692163114891016275003363742981731953894889501176169680266143 : Int) * 34359738368 * ((1 * 2 ^ 420 : Nat) : Int) := rfl
  have hBridge22 : ((-q11EdgeS003G033082P00AtanDown) * q11EdgeS003G033082P00AtanP6) = N3.frac (167615411604945790444818377255639167308975895352024294041692163114891016275003363742981731953894889501176169680266143) (((1 * 2 ^ 455 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hBridge23 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt24 : (((1 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((1 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt27 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (167615411604945790444818377255639167308975895352024294041692163114891016275003363742981731953894889501176169680266143 : Int) * 1 * (((1 * 2 ^ 455 : Nat) : Int) : Int) = (12893493200380445418832182865818397485305838104001868772437858701145462790384874134075517842607299192398166898482011 : Int) * ((1 * 2 ^ 455 : Nat) : Int) * (13 : Int) := rfl
  have hBridge29 : (((-q11EdgeS003G033082P00AtanDown) * q11EdgeS003G033082P00AtanP6) / (13 : Rat)) = N3.frac (12893493200380445418832182865818397485305838104001868772437858701145462790384874134075517842607299192398166898482011) (((1 * 2 ^ 455 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge22 hBridge23).trans (N3.div hInt24 hInt27 hInt25 hInt26 hInt28)
  have hInt30 : (((3465 * 2 ^ 385 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 385 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((1 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt32 : (((3465 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt33 : ((-6925329316081847260625430567120269140522462001219802115525529408839810400844539703686757814826864465470865633848390171 : Int) * ((1 * 2 ^ 455 : Nat) : Int) - (12893493200380445418832182865818397485305838104001868772437858701145462790384874134075517842607299192398166898482011 : Int) * ((3465 * 2 ^ 385 : Nat) : Int)) * (((3465 * 2 ^ 455 : Nat) : Int) : Int) = (-8175985761274869641349731768284329499420638376310492583578906358788723236865814244620251548938027189828813859856474834351368194084460413619 : Int) * ((3465 * 2 ^ 385 : Nat) : Int) * ((1 * 2 ^ 455 : Nat) : Int) := rfl
  have hBridge34 : ((q11EdgeS003G033082P00AtanDown * q11EdgeS003G033082P00AtanH0) - (((-q11EdgeS003G033082P00AtanDown) * q11EdgeS003G033082P00AtanP6) / (13 : Rat))) = N3.frac (-8175985761274869641349731768284329499420638376310492583578906358788723236865814244620251548938027189828813859856474834351368194084460413619) (((3465 * 2 ^ 455 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge29).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (((3465 * 2 ^ 385 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 385 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt36 : (((1 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt37 : (((3465 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt38 : ((-6925329316081847260625430567120269140522462001219802115525529408839810400844539703686757814826864465470865633848390171 : Int) * ((1 * 2 ^ 455 : Nat) : Int) + (12893493200380445418832182865818397485305838104001868772437858701145462790384874134075517842607299192398166898482011 : Int) * ((3465 * 2 ^ 385 : Nat) : Int)) * (((3465 * 2 ^ 455 : Nat) : Int) : Int) = (-8175985761274869641260379860405693012668131349050371089005736900727990286272819883821313491800660012079670521207206250948048897477980077389 : Int) * ((3465 * 2 ^ 385 : Nat) : Int) * ((1 * 2 ^ 455 : Nat) : Int) := rfl
  have hBridge39 : ((q11EdgeS003G033082P00AtanDown * q11EdgeS003G033082P00AtanH0) + (((-q11EdgeS003G033082P00AtanDown) * q11EdgeS003G033082P00AtanP6) / (13 : Rat))) = N3.frac (-8175985761274869641260379860405693012668131349050371089005736900727990286272819883821313491800660012079670521207206250948048897477980077389) (((3465 * 2 ^ 455 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge29).trans (N3.add hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((-27892138975 : Int) * 34359738368 - (-871629343 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 34359738368 := rfl
  have hBridge44 : (q11EdgeS003G033082P00AtanUp - q11EdgeS003G033082P00AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (((3465 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt46 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (((3465 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt48 : ((-8175985761274869641260379860405693012668131349050371089005736900727990286272819883821313491800660012079670521207206250948048897477980077389 : Int) * 1099511627776 + (1 : Int) * ((3465 * 2 ^ 455 : Nat) : Int)) * (((3465 * 2 ^ 455 : Nat) : Int) : Int) = (-8175985760981678097982528801798539535249436737465677044017418894350862852592715427292184683700272093465447998071602596590710537602876456269 : Int) * ((3465 * 2 ^ 455 : Nat) : Int) * 1099511627776 := rfl
  have hBridge49 : (((q11EdgeS003G033082P00AtanDown * q11EdgeS003G033082P00AtanH0) + (((-q11EdgeS003G033082P00AtanDown) * q11EdgeS003G033082P00AtanP6) / (13 : Rat))) + (q11EdgeS003G033082P00AtanUp - q11EdgeS003G033082P00AtanDown)) = N3.frac (-8175985760981678097982528801798539535249436737465677044017418894350862852592715427292184683700272093465447998071602596590710537602876456269) (((3465 * 2 ^ 455 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge39 hBridge44).trans (N3.add hInt45 hInt46 hInt47 hInt48)
  have hInt50 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge51 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt50
  have hBridge52 : q11EdgeS003G033082P00AtanSeries.lo = N3.frac (-8175985761274869641349731768284329499420638376310492583578906358788723236865814244620251548938027189828813859856474834351368194084460413619) (((3465 * 2 ^ 455 : Nat) : Int)) := root158SharedFracBridge_1b22b562bd0948e3
  have hBridge53 : q11EdgeS003G033082P00AtanSeries.hi = N3.frac (-8175985760981678097982528801798539535249436737465677044017418894350862852592715427292184683700272093465447998071602596590710537602876456269) (((3465 * 2 ^ 455 : Nat) : Int)) := root158SharedFracBridge_9e6106ec02683f92
  have hInt54 : (((3465 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt55 : (((3465 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt56 : (-8175985761274869641349731768284329499420638376310492583578906358788723236865814244620251548938027189828813859856474834351368194084460413619 : Int) * ((3465 * 2 ^ 455 : Nat) : Int) = (-8175985761274869641349731768284329499420638376310492583578906358788723236865814244620251548938027189828813859856474834351368194084460413619 : Int) * ((3465 * 2 ^ 455 : Nat) : Int) := rfl
  have hBridge57 : ((q11EdgeS003G033082P00AtanDown * q11EdgeS003G033082P00AtanH0) - (((-q11EdgeS003G033082P00AtanDown) * q11EdgeS003G033082P00AtanP6) / (13 : Rat))) = q11EdgeS003G033082P00AtanSeries.lo := by simpa only [hBridge34, hBridge52] using N3.eq hInt54 hInt55 hInt56
  have hInt58 : (((3465 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt59 : (((3465 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt60 : (-8175985760981678097982528801798539535249436737465677044017418894350862852592715427292184683700272093465447998071602596590710537602876456269 : Int) * ((3465 * 2 ^ 455 : Nat) : Int) = (-8175985760981678097982528801798539535249436737465677044017418894350862852592715427292184683700272093465447998071602596590710537602876456269 : Int) * ((3465 * 2 ^ 455 : Nat) : Int) := rfl
  have hBridge61 : (((q11EdgeS003G033082P00AtanDown * q11EdgeS003G033082P00AtanH0) + (((-q11EdgeS003G033082P00AtanDown) * q11EdgeS003G033082P00AtanP6) / (13 : Rat))) + (q11EdgeS003G033082P00AtanUp - q11EdgeS003G033082P00AtanDown)) = q11EdgeS003G033082P00AtanSeries.hi := by simpa only [hBridge49, hBridge53] using N3.eq hInt58 hInt59 hInt60
  simp only [q11QIFields082, q11AtserFinish082, abs_of_neg hBridge11, nAtan, hBridge51]
  exact ⟨hBridge57, hBridge61⟩
private theorem root158SharedFracBridge_7955652b9dab4c40 : q11EdgeS003G033082P00AtanShifted.lo = N3.frac (6751744853872181697638723467292892458286792565009468075988269159377355694079281147211875405656553536814662463810514644183682716692227088485304187247008189) (((330448150634765625 * 2 ^ 455 : Nat) : Int)) := by simp only [q11EdgeS003G033082P00AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_9b9970446857f9e4 : q11EdgeS003G033082P00AtanShifted.hi = N3.frac (6751744853900142622169891259468658935906352218233821015757493469014610313340564247684255198763191833921465439599585638651959355071057646100981308698256963) (((330448150634765625 * 2 ^ 455 : Nat) : Int)) := by simp only [q11EdgeS003G033082P00AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G033082P00AtanShifted_exact : atanS q11EdgeS003G033082P00AtanReduced = q11EdgeS003G033082P00AtanShifted := by
  refine q11AtanS082_exact q11EdgeS003G033082P00AtanReduced q11EdgeS003G033082P00AtanRatio q11EdgeS003G033082P00AtanIndex q11EdgeS003G033082P00AtanSeries q11EdgeS003G033082P00AtanShifted
    q11EdgeS003G033082P00AtanIndex_exact q11EdgeS003G033082P00AtanRatio_exact q11EdgeS003G033082P00AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt4 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge5 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt4
  have hBridge6 : (atTab 1).lo = N3.frac (244978663126864154172) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : (atTab 1).hi = N3.frac (244978663126864154174) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS003G033082P00AtanSeries.lo = N3.frac (-8175985761274869641349731768284329499420638376310492583578906358788723236865814244620251548938027189828813859856474834351368194084460413619) (((3465 * 2 ^ 455 : Nat) : Int)) := root158SharedFracBridge_1b22b562bd0948e3
  have hBridge9 : q11EdgeS003G033082P00AtanSeries.hi = N3.frac (-8175985760981678097982528801798539535249436737465677044017418894350862852592715427292184683700272093465447998071602596590710537602876456269) (((3465 * 2 ^ 455 : Nat) : Int)) := root158SharedFracBridge_9e6106ec02683f92
  have hInt10 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (((3465 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt12 : (((330448150634765625 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 330448150634765625 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 330448150634765624)
  have hInt13 : ((244978663126864154172 : Int) * ((3465 * 2 ^ 455 : Nat) : Int) + (-8175985761274869641349731768284329499420638376310492583578906358788723236865814244620251548938027189828813859856474834351368194084460413619 : Int) * 1000000000000000000000) * (((330448150634765625 * 2 ^ 455 : Nat) : Int) : Int) = (6751744853872181697638723467292892458286792565009468075988269159377355694079281147211875405656553536814662463810514644183682716692227088485304187247008189 : Int) * 1000000000000000000000 * ((3465 * 2 ^ 455 : Nat) : Int) := rfl
  have hBridge14 : ((atTab 1).lo + q11EdgeS003G033082P00AtanSeries.lo) = N3.frac (6751744853872181697638723467292892458286792565009468075988269159377355694079281147211875405656553536814662463810514644183682716692227088485304187247008189) (((330448150634765625 * 2 ^ 455 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge6 hBridge8).trans (N3.add hInt10 hInt11 hInt12 hInt13)
  have hInt15 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (((3465 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt17 : (((330448150634765625 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 330448150634765625 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 330448150634765624)
  have hInt18 : ((244978663126864154174 : Int) * ((3465 * 2 ^ 455 : Nat) : Int) + (-8175985760981678097982528801798539535249436737465677044017418894350862852592715427292184683700272093465447998071602596590710537602876456269 : Int) * 1000000000000000000000) * (((330448150634765625 * 2 ^ 455 : Nat) : Int) : Int) = (6751744853900142622169891259468658935906352218233821015757493469014610313340564247684255198763191833921465439599585638651959355071057646100981308698256963 : Int) * 1000000000000000000000 * ((3465 * 2 ^ 455 : Nat) : Int) := rfl
  have hBridge19 : ((atTab 1).hi + q11EdgeS003G033082P00AtanSeries.hi) = N3.frac (6751744853900142622169891259468658935906352218233821015757493469014610313340564247684255198763191833921465439599585638651959355071057646100981308698256963) (((330448150634765625 * 2 ^ 455 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge7 hBridge9).trans (N3.add hInt15 hInt16 hInt17 hInt18)
  have hBridge20 : q11EdgeS003G033082P00AtanShifted.lo = N3.frac (6751744853872181697638723467292892458286792565009468075988269159377355694079281147211875405656553536814662463810514644183682716692227088485304187247008189) (((330448150634765625 * 2 ^ 455 : Nat) : Int)) := root158SharedFracBridge_7955652b9dab4c40
  have hBridge21 : q11EdgeS003G033082P00AtanShifted.hi = N3.frac (6751744853900142622169891259468658935906352218233821015757493469014610313340564247684255198763191833921465439599585638651959355071057646100981308698256963) (((330448150634765625 * 2 ^ 455 : Nat) : Int)) := root158SharedFracBridge_9b9970446857f9e4
  have hInt22 : (((330448150634765625 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 330448150634765625 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 330448150634765624)
  have hInt23 : (((330448150634765625 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 330448150634765625 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 330448150634765624)
  have hInt24 : (6751744853872181697638723467292892458286792565009468075988269159377355694079281147211875405656553536814662463810514644183682716692227088485304187247008189 : Int) * ((330448150634765625 * 2 ^ 455 : Nat) : Int) = (6751744853872181697638723467292892458286792565009468075988269159377355694079281147211875405656553536814662463810514644183682716692227088485304187247008189 : Int) * ((330448150634765625 * 2 ^ 455 : Nat) : Int) := rfl
  have hBridge25 : ((atTab 1).lo + q11EdgeS003G033082P00AtanSeries.lo) = q11EdgeS003G033082P00AtanShifted.lo := by simpa only [hBridge14, hBridge20] using N3.eq hInt22 hInt23 hInt24
  have hInt26 : (((330448150634765625 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 330448150634765625 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 330448150634765624)
  have hInt27 : (((330448150634765625 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 330448150634765625 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 330448150634765624)
  have hInt28 : (6751744853900142622169891259468658935906352218233821015757493469014610313340564247684255198763191833921465439599585638651959355071057646100981308698256963 : Int) * ((330448150634765625 * 2 ^ 455 : Nat) : Int) = (6751744853900142622169891259468658935906352218233821015757493469014610313340564247684255198763191833921465439599585638651959355071057646100981308698256963 : Int) * ((330448150634765625 * 2 ^ 455 : Nat) : Int) := rfl
  have hBridge29 : ((atTab 1).hi + q11EdgeS003G033082P00AtanSeries.hi) = q11EdgeS003G033082P00AtanShifted.hi := by simpa only [hBridge19, hBridge21] using N3.eq hInt26 hInt27 hInt28
  simp only [q11QIFields082, q11EdgeS003G033082P00AtanIndex, add]
  exact ⟨hBridge25, hBridge29⟩
private theorem root158SharedFracBridge_31da692add8b324b : q11EdgeS003G033082P00AtanPositive.lo = N3.frac (41539814571088182890174338243700001331386644200717879950463407272592077538427705891542266014333817189191566697012563353056175547839619100188178674907748797) (((330448150634765625 * 2 ^ 455 : Nat) : Int)) := by simp only [q11EdgeS003G033082P00AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_cda49669fef2ff05 : q11EdgeS003G033082P00AtanPositive.hi = N3.frac (41539814571116143814859222843717825784821231136311125450751147653688167428616440379963920412745199370839705853876047845734171554954149871826054123668760131) (((330448150634765625 * 2 ^ 455 : Nat) : Int)) := by simp only [q11EdgeS003G033082P00AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G033082P00AtanPositive_exact : atanP q11EdgeS003G033082P00AtanMagnitude = q11EdgeS003G033082P00AtanPositive := by
  refine q11AtanP082_exact q11EdgeS003G033082P00AtanMagnitude q11EdgeS003G033082P00AtanReduced q11EdgeS003G033082P00AtanShifted q11EdgeS003G033082P00AtanPositive
    q11EdgeS003G033082P00AtanReduced_exact q11EdgeS003G033082P00AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G033082P00AtanMagnitude = N3.frac (2673753375331045342311) (596826194825000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (596826194825000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 596826194824999999999 rfl
  have hInt7 : (1 : Int) * 596826194825000000000 < (2673753375331045342311 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2076927180506045342310 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS003G033082P00AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS003G033082P00AtanShifted.lo = N3.frac (6751744853872181697638723467292892458286792565009468075988269159377355694079281147211875405656553536814662463810514644183682716692227088485304187247008189) (((330448150634765625 * 2 ^ 455 : Nat) : Int)) := root158SharedFracBridge_7955652b9dab4c40
  have hBridge24 : q11EdgeS003G033082P00AtanShifted.hi = N3.frac (6751744853900142622169891259468658935906352218233821015757493469014610313340564247684255198763191833921465439599585638651959355071057646100981308698256963) (((330448150634765625 * 2 ^ 455 : Nat) : Int)) := root158SharedFracBridge_9b9970446857f9e4
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((330448150634765625 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 330448150634765625 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 330448150634765624)
  have hInt32 : (((330448150634765625 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 330448150634765625 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 330448150634765624)
  have hInt33 : ((157079632679489661923 : Int) * ((330448150634765625 * 2 ^ 455 : Nat) : Int) - (6751744853900142622169891259468658935906352218233821015757493469014610313340564247684255198763191833921465439599585638651959355071057646100981308698256963 : Int) * 100000000000000000000) * (((330448150634765625 * 2 ^ 455 : Nat) : Int) : Int) = (41539814571088182890174338243700001331386644200717879950463407272592077538427705891542266014333817189191566697012563353056175547839619100188178674907748797 : Int) * 100000000000000000000 * ((330448150634765625 * 2 ^ 455 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS003G033082P00AtanShifted.hi) = N3.frac (41539814571088182890174338243700001331386644200717879950463407272592077538427705891542266014333817189191566697012563353056175547839619100188178674907748797) (((330448150634765625 * 2 ^ 455 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((330448150634765625 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 330448150634765625 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 330448150634765624)
  have hInt42 : (((330448150634765625 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 330448150634765625 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 330448150634765624)
  have hInt43 : ((314159265358979323847 : Int) * ((330448150634765625 * 2 ^ 455 : Nat) : Int) - (6751744853872181697638723467292892458286792565009468075988269159377355694079281147211875405656553536814662463810514644183682716692227088485304187247008189 : Int) * 200000000000000000000) * (((330448150634765625 * 2 ^ 455 : Nat) : Int) : Int) = (41539814571116143814859222843717825784821231136311125450751147653688167428616440379963920412745199370839705853876047845734171554954149871826054123668760131 : Int) * 200000000000000000000 * ((330448150634765625 * 2 ^ 455 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS003G033082P00AtanShifted.lo) = N3.frac (41539814571116143814859222843717825784821231136311125450751147653688167428616440379963920412745199370839705853876047845734171554954149871826054123668760131) (((330448150634765625 * 2 ^ 455 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS003G033082P00AtanPositive.lo = N3.frac (41539814571088182890174338243700001331386644200717879950463407272592077538427705891542266014333817189191566697012563353056175547839619100188178674907748797) (((330448150634765625 * 2 ^ 455 : Nat) : Int)) := root158SharedFracBridge_31da692add8b324b
  have hBridge46 : q11EdgeS003G033082P00AtanPositive.hi = N3.frac (41539814571116143814859222843717825784821231136311125450751147653688167428616440379963920412745199370839705853876047845734171554954149871826054123668760131) (((330448150634765625 * 2 ^ 455 : Nat) : Int)) := root158SharedFracBridge_cda49669fef2ff05
  have hInt47 : (((330448150634765625 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 330448150634765625 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 330448150634765624)
  have hInt48 : (((330448150634765625 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 330448150634765625 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 330448150634765624)
  have hInt49 : (41539814571088182890174338243700001331386644200717879950463407272592077538427705891542266014333817189191566697012563353056175547839619100188178674907748797 : Int) * ((330448150634765625 * 2 ^ 455 : Nat) : Int) = (41539814571088182890174338243700001331386644200717879950463407272592077538427705891542266014333817189191566697012563353056175547839619100188178674907748797 : Int) * ((330448150634765625 * 2 ^ 455 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS003G033082P00AtanShifted.hi) = q11EdgeS003G033082P00AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((330448150634765625 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 330448150634765625 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 330448150634765624)
  have hInt52 : (((330448150634765625 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 330448150634765625 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 330448150634765624)
  have hInt53 : (41539814571116143814859222843717825784821231136311125450751147653688167428616440379963920412745199370839705853876047845734171554954149871826054123668760131 : Int) * ((330448150634765625 * 2 ^ 455 : Nat) : Int) = (41539814571116143814859222843717825784821231136311125450751147653688167428616440379963920412745199370839705853876047845734171554954149871826054123668760131 : Int) * ((330448150634765625 * 2 ^ 455 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS003G033082P00AtanShifted.lo) = q11EdgeS003G033082P00AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS003G033082P00AtanValue_exact : atanI q11EdgeS003G033082P00AtanArgument = q11EdgeS003G033082P00AtanValue := by
  refine q11AtanI082_exact q11EdgeS003G033082P00AtanArgument q11EdgeS003G033082P00AtanMagnitude q11EdgeS003G033082P00AtanPositive q11EdgeS003G033082P00AtanValue
    q11EdgeS003G033082P00AtanMagnitude_exact q11EdgeS003G033082P00AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G033082P00AtanArgument = N3.frac (2673753375331045342311) (596826194825000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (596826194825000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 596826194824999999999 rfl
  have hInt7 : (0 : Int) * 596826194825000000000 ≤ (2673753375331045342311 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2673753375331045342311 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS003G033082P00AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS003G033082P00AtanPositive.lo = N3.frac (41539814571088182890174338243700001331386644200717879950463407272592077538427705891542266014333817189191566697012563353056175547839619100188178674907748797) (((330448150634765625 * 2 ^ 455 : Nat) : Int)) := root158SharedFracBridge_31da692add8b324b
  have hBridge10 : q11EdgeS003G033082P00AtanPositive.hi = N3.frac (41539814571116143814859222843717825784821231136311125450751147653688167428616440379963920412745199370839705853876047845734171554954149871826054123668760131) (((330448150634765625 * 2 ^ 455 : Nat) : Int)) := root158SharedFracBridge_cda49669fef2ff05
  have hInt11 : 0 < ((330448150634765625 * 2 ^ 455) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 330448150634765625 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 330448150634765624)
  have hInt12 : (1485638095721 : Int) * ((330448150634765625 * 2 ^ 455 : Nat) : Int) ≤ (41539814571088182890174338243700001331386644200717879950463407272592077538427705891542266014333817189191566697012563353056175547839619100188178674907748797 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 13193132510177935917537149611903411789868583824176468459205331469536192984827504469757230486523320060777466746947159640924450819323610760549606425175785472 rfl
  have hInt13 : (41539814571088182890174338243700001331386644200717879950463407272592077538427705891542266014333817189191566697012563353056175547839619100188178674907748797 : Int) * 1099511627776 < ((1485638095721 : Int)+1) * ((330448150634765625 * 2 ^ 455 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 17550229058233659245468306861875100313834630467590585726284946120318728076121272438510005728359379581166407000192883163515214642628901239450393574824214527 rfl
  have hBridge14 : (rdn q11EdgeS003G033082P00AtanPositive.lo) = N3.frac (1485638095721) 1099511627776 := root129_rdn_cert (1485638095721 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((330448150634765625 * 2 ^ 455) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 330448150634765625 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 330448150634765624)
  have hInt16 : ((1485638095723 : Int)-1) * ((330448150634765625 * 2 ^ 455 : Nat) : Int) < (41539814571116143814859222843717825784821231136311125450751147653688167428616440379963920412745199370839705853876047845734171554954149871826054123668760131 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 13193132756165947182844536548205095178478401784570317069563428109913821145842580205698845301628219263167630159524060036610990943372867042115660675500998655 rfl
  have hInt17 : (41539814571116143814859222843717825784821231136311125450751147653688167428616440379963920412745199370839705853876047845734171554954149871826054123668760131 : Int) * 1099511627776 ≤ (1485638095723 : Int) * ((330448150634765625 * 2 ^ 455 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 17550228812245647980160919925573416925224812507196737115926849479941099915106196702568390913254480378776243587615982767828674518579644957884339324499001344 rfl
  have hBridge18 : (rup q11EdgeS003G033082P00AtanPositive.hi) = N3.frac (1485638095723) 1099511627776 := root129_rup_cert (1485638095723 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS003G033082P00AtanValue.lo = N3.frac (1485638095721) (1099511627776) := rfl
  have hBridge20 : q11EdgeS003G033082P00AtanValue.hi = N3.frac (1485638095723) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1485638095721 : Int) * 1099511627776 = (1485638095721 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS003G033082P00AtanPositive.lo) = q11EdgeS003G033082P00AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1485638095723 : Int) * 1099511627776 = (1485638095723 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS003G033082P00AtanPositive.hi) = q11EdgeS003G033082P00AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS003G033082P00 : EV := ⟨⟨((98504488339 : Rat) / 1099511627776), ((98504488343 : Rat) / 1099511627776)⟩, ⟨((407973020059 : Rat) / 549755813888), ((815946040119 : Rat) / 1099511627776)⟩, ⟨((1485638095721 : Rat) / 1099511627776), ((1485638095723 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS003G033082P00AtU_exact : edge q11EdgeS003G033082P00U q11EdgeS003G033082Y = q11EdgeS003G033082P00 := by
  refine q11Edge082_exact q11EdgeS003G033082P00U q11EdgeS003G033082Y q11EdgeS003G033082P00LogArgument q11EdgeS003G033082P00AtanArgument q11EdgeS003G033082P00LogValue q11EdgeS003G033082P00AtanValue q11EdgeS003G033082P00
    q11EdgeS003G033082P00LogArgument_exact q11EdgeS003G033082P00AtanArgument_exact q11EdgeS003G033082P00LogValue_exact q11EdgeS003G033082P00AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G033082P00U = N3.frac (2673753375331045342311) (1304339391976398445000) := rfl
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
  have hInt18 : (0 : Int) * 1304339391976398445000 ≤ (2673753375331045342311 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2673753375331045342311 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS003G033082P00U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (260867878395279689 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 260867878395279688 rfl
  have hInt22 : (0 : Int) * 260867878395279689 ≤ (119365238965000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 119365238965000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS003G033082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS003G033082P00LogValue.lo = N3.frac (407973020059) (274877906944) := rfl
  have hBridge25 : q11EdgeS003G033082P00LogValue.hi = N3.frac (815946040119) (549755813888) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (407973020059 : Int) * (549755813888 : Int) = (407973020059 : Int) * 2 * 274877906944 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G033082P00LogValue.lo) = N3.frac (407973020059) (549755813888) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (815946040119 : Int) * (1099511627776 : Int) = (815946040119 : Int) * 2 * 549755813888 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G033082P00LogValue.hi) = N3.frac (815946040119) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS003G033082P00AtanValue.lo = N3.frac (1485638095721) (1099511627776) := rfl
  have hBridge37 : q11EdgeS003G033082P00AtanValue.hi = N3.frac (1485638095723) (1099511627776) := rfl
  have hInt38 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((407973020059 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (-141782793829 : Int) * 549755813888 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G033082P00LogValue.lo) - (1 : Rat)) = N3.frac (-141782793829) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (1304339391976398445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (717068164022163984017952604160000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (2673753375331045342311 : Int) * (-141782793829 : Int) * (717068164022163984017952604160000 : Int) = (-379092223564154456391931243398819 : Int) * 1304339391976398445000 * 549755813888 := rfl
  have hBridge47 : (q11EdgeS003G033082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G033082P00LogValue.lo) - (1 : Rat))) = N3.frac (-379092223564154456391931243398819) (717068164022163984017952604160000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (260867878395279689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (4481676025138524900112203776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (119365238965000000 : Int) * (1485638095721 : Int) * (4481676025138524900112203776 : Int) = (2770836661113198577636953125 : Int) * 260867878395279689 * 1099511627776 := rfl
  have hBridge52 : (q11EdgeS003G033082Y * q11EdgeS003G033082P00AtanValue.lo) = N3.frac (2770836661113198577636953125) (4481676025138524900112203776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (717068164022163984017952604160000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (4481676025138524900112203776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (717068164022163984017952604160000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-379092223564154456391931243398819 : Int) * 4481676025138524900112203776 + (2770836661113198577636953125 : Int) * 717068164022163984017952604160000) * (717068164022163984017952604160000 : Int) = (64241642213957316029981256601181 : Int) * 717068164022163984017952604160000 * 4481676025138524900112203776 := rfl
  have hBridge57 : ((q11EdgeS003G033082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G033082P00LogValue.lo) - (1 : Rat))) + (q11EdgeS003G033082Y * q11EdgeS003G033082P00AtanValue.lo)) = N3.frac (64241642213957316029981256601181) (717068164022163984017952604160000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((815946040119 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-283565587657 : Int) * 1099511627776 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G033082P00LogValue.hi) - (1 : Rat)) = N3.frac (-283565587657) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (1304339391976398445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (1434136328044327968035905208320000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (2673753375331045342311 : Int) * (-283565587657 : Int) * (1434136328044327968035905208320000 : Int) = (-758184447125635159408531441455327 : Int) * 1304339391976398445000 * 1099511627776 := rfl
  have hBridge67 : (q11EdgeS003G033082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G033082P00LogValue.hi) - (1 : Rat))) = N3.frac (-758184447125635159408531441455327) (1434136328044327968035905208320000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (260867878395279689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (4481676025138524900112203776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (119365238965000000 : Int) * (1485638095723 : Int) * (4481676025138524900112203776 : Int) = (2770836661116928741354609375 : Int) * 260867878395279689 * 1099511627776 := rfl
  have hBridge72 : (q11EdgeS003G033082Y * q11EdgeS003G033082P00AtanValue.hi) = N3.frac (2770836661116928741354609375) (4481676025138524900112203776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (1434136328044327968035905208320000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (4481676025138524900112203776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (1434136328044327968035905208320000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-758184447125635159408531441455327 : Int) * 4481676025138524900112203776 + (2770836661116928741354609375 : Int) * 1434136328044327968035905208320000) * (1434136328044327968035905208320000 : Int) = (128483284431782037824943558544673 : Int) * 1434136328044327968035905208320000 * 4481676025138524900112203776 := rfl
  have hBridge77 : ((q11EdgeS003G033082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G033082P00LogValue.hi) - (1 : Rat))) + (q11EdgeS003G033082Y * q11EdgeS003G033082P00AtanValue.hi)) = N3.frac (128483284431782037824943558544673) (1434136328044327968035905208320000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (717068164022163984017952604160000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (98504488339 : Int) * 717068164022163984017952604160000 ≤ (64241642213957316029981256601181 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 482213513466554801201063663763456 rfl
  have hInt80 : (64241642213957316029981256601181 : Int) * 1099511627776 < ((98504488339 : Int)+1) * 717068164022163984017952604160000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 234854650555609182816888940396543 rfl
  have hBridge81 : (rdn ((q11EdgeS003G033082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G033082P00LogValue.lo) - (1 : Rat))) + (q11EdgeS003G033082Y * q11EdgeS003G033082P00AtanValue.lo))) = N3.frac (98504488339) 1099511627776 := root129_rdn_cert (98504488339 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (1434136328044327968035905208320000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((98504488343 : Int)-1) * 1434136328044327968035905208320000 < (128483284431782037824943558544673 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 914275650724721360404842438197247 rfl
  have hInt84 : (128483284431782037824943558544673 : Int) * 1099511627776 ≤ (98504488343 : Int) * 1434136328044327968035905208320000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 519860677319606607631062770122752 rfl
  have hBridge85 : (rup ((q11EdgeS003G033082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G033082P00LogValue.hi) - (1 : Rat))) + (q11EdgeS003G033082Y * q11EdgeS003G033082P00AtanValue.hi))) = N3.frac (98504488343) 1099511627776 := root129_rup_cert (98504488343 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS003G033082P00.g.lo = N3.frac (98504488339) (1099511627776) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (98504488339 : Int) * 1099511627776 = (98504488339 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS003G033082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G033082P00LogValue.lo) - (1 : Rat))) + (q11EdgeS003G033082Y * q11EdgeS003G033082P00AtanValue.lo))) = q11EdgeS003G033082P00.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS003G033082P00.g.hi = N3.frac (98504488343) (1099511627776) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (98504488343 : Int) * 1099511627776 = (98504488343 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS003G033082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G033082P00LogValue.hi) - (1 : Rat))) + (q11EdgeS003G033082Y * q11EdgeS003G033082P00AtanValue.hi))) = q11EdgeS003G033082P00.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS003G033082P00.l.lo = N3.frac (407973020059) (549755813888) := rfl
  have hInt97 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (407973020059 : Int) * 549755813888 = (407973020059 : Int) * 549755813888 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G033082P00LogValue.lo) = q11EdgeS003G033082P00.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS003G033082P00.l.hi = N3.frac (815946040119) (1099511627776) := rfl
  have hInt102 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (815946040119 : Int) * 1099511627776 = (815946040119 : Int) * 1099511627776 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G033082P00LogValue.hi) = q11EdgeS003G033082P00.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS003G033082P00.a.lo = N3.frac (1485638095721) (1099511627776) := rfl
  have hInt107 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (1485638095721 : Int) * 1099511627776 = (1485638095721 : Int) * 1099511627776 := rfl
  have hBridge110 : q11EdgeS003G033082P00AtanValue.lo = q11EdgeS003G033082P00.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS003G033082P00.a.hi = N3.frac (1485638095723) (1099511627776) := rfl
  have hInt112 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (1485638095723 : Int) * 1099511627776 = (1485638095723 : Int) * 1099511627776 := rfl
  have hBridge115 : q11EdgeS003G033082P00AtanValue.hi = q11EdgeS003G033082P00.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS003G033082P00_exact : edge (q11EdgeS003G033082X - pinnedEdge 0) q11EdgeS003G033082Y = q11EdgeS003G033082P00 := by
  rw [q11EdgeS003G033082P00U_exact]
  exact q11EdgeS003G033082P00AtU_exact

end Li2Lean.P0.Q11Data
end
