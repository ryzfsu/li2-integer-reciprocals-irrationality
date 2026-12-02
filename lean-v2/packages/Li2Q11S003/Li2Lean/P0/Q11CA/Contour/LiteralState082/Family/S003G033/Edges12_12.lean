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
def q11EdgeS003G033082F03U : Rat := ((7565026095242539511061 : Rat) / 1304339391976398445000)
def q11EdgeS003G033082F03LogArgument : Rat := ((57585821328529873342329462688015708941345721 : Rat) / 1701301249461360788202647913398418025000000)
def q11EdgeS003G033082F03AtanArgument : Rat := ((7565026095242539511061 : Rat) / 596826194825000000000)
theorem q11EdgeS003G033082F03U_exact : q11EdgeS003G033082X + frequencyEdge 3 = q11EdgeS003G033082F03U := by
  have hBridge1 : q11EdgeS003G033082X = N3.frac (2999838223325144953561) (1304339391976398445000) := rfl
  have hBridge2 : frequencyEdge 3 = N3.frac (7) (2) := by simp only [frequencyEdge, frequencyEdge2Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (1304339391976398445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1304339391976398445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((2999838223325144953561 : Int) * 2 + (7 : Int) * 1304339391976398445000) * (1304339391976398445000 : Int) = (7565026095242539511061 : Int) * 1304339391976398445000 * 2 := rfl
  have hBridge7 : (q11EdgeS003G033082X + frequencyEdge 3) = N3.frac (7565026095242539511061) (1304339391976398445000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge2).trans (N3.add hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS003G033082F03U = N3.frac (7565026095242539511061) (1304339391976398445000) := rfl
  have hInt9 : (1304339391976398445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1304339391976398445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (7565026095242539511061 : Int) * 1304339391976398445000 = (7565026095242539511061 : Int) * 1304339391976398445000 := rfl
  have hBridge12 : (q11EdgeS003G033082X + frequencyEdge 3) = q11EdgeS003G033082F03U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS003G033082F03LogArgument_exact : q11EdgeS003G033082F03U ^ 2 + q11EdgeS003G033082Y ^ 2 = q11EdgeS003G033082F03LogArgument := by
  have hBridge1 : q11EdgeS003G033082F03U = N3.frac (7565026095242539511061) (1304339391976398445000) := rfl
  have hInt2 : (1304339391976398445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1304339391976398445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1701301249461360788202647913398418025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (7565026095242539511061 : Int) * (7565026095242539511061 : Int) * (1701301249461360788202647913398418025000000 : Int) = (57229619821700584485548837688015708941345721 : Int) * 1304339391976398445000 * 1304339391976398445000 := rfl
  have hBridge6 : (q11EdgeS003G033082F03U * q11EdgeS003G033082F03U) = N3.frac (57229619821700584485548837688015708941345721) (1701301249461360788202647913398418025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G033082F03U ^ 2) = (q11EdgeS003G033082F03U * q11EdgeS003G033082F03U) := pow_two q11EdgeS003G033082F03U
  have hBridge8 : (q11EdgeS003G033082F03U ^ 2) = N3.frac (57229619821700584485548837688015708941345721) (1701301249461360788202647913398418025000000) := hBridge7.trans hBridge6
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
  have hInt20 : ((57229619821700584485548837688015708941345721 : Int) * 68052049978454431528105916535936721 + (14248060273171554271225000000000000 : Int) * 1701301249461360788202647913398418025000000) * (1701301249461360788202647913398418025000000 : Int) = (57585821328529873342329462688015708941345721 : Int) * 1701301249461360788202647913398418025000000 * 68052049978454431528105916535936721 := rfl
  have hBridge21 : ((q11EdgeS003G033082F03U ^ 2) + (q11EdgeS003G033082Y ^ 2)) = N3.frac (57585821328529873342329462688015708941345721) (1701301249461360788202647913398418025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS003G033082F03LogArgument = N3.frac (57585821328529873342329462688015708941345721) (1701301249461360788202647913398418025000000) := rfl
  have hInt23 : (1701301249461360788202647913398418025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1701301249461360788202647913398418025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (57585821328529873342329462688015708941345721 : Int) * 1701301249461360788202647913398418025000000 = (57585821328529873342329462688015708941345721 : Int) * 1701301249461360788202647913398418025000000 := rfl
  have hBridge26 : ((q11EdgeS003G033082F03U ^ 2) + (q11EdgeS003G033082Y ^ 2)) = q11EdgeS003G033082F03LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS003G033082F03AtanArgument_exact : q11EdgeS003G033082F03U / q11EdgeS003G033082Y = q11EdgeS003G033082F03AtanArgument := by
  have hBridge1 : q11EdgeS003G033082F03U = N3.frac (7565026095242539511061) (1304339391976398445000) := rfl
  have hBridge2 : q11EdgeS003G033082Y = N3.frac (119365238965000000) (260867878395279689) := rfl
  have hInt3 : (1304339391976398445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (260867878395279689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (596826194825000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (119365238965000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (7565026095242539511061 : Int) * 260867878395279689 * (596826194825000000000 : Int) = (7565026095242539511061 : Int) * 1304339391976398445000 * (119365238965000000 : Int) := rfl
  have hBridge8 : (q11EdgeS003G033082F03U / q11EdgeS003G033082Y) = N3.frac (7565026095242539511061) (596826194825000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS003G033082F03AtanArgument = N3.frac (7565026095242539511061) (596826194825000000000) := rfl
  have hInt10 : (596826194825000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (596826194825000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (7565026095242539511061 : Int) * 596826194825000000000 = (7565026095242539511061 : Int) * 596826194825000000000 := rfl
  have hBridge13 : (q11EdgeS003G033082F03U / q11EdgeS003G033082Y) = q11EdgeS003G033082F03AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS003G033082F03LogK : Int := 5
def q11EdgeS003G033082F03LogDown : Rat := ((581505995831 : Rat) / 549755813888)
def q11EdgeS003G033082F03LogUp : Rat := ((1163011991663 : Rat) / 1099511627776)
def q11EdgeS003G033082F03LogY : Rat := ((31750181943 : Rat) / 1131261809719)
theorem q11EdgeS003G033082F03LogK_exact : logRed q11EdgeS003G033082F03LogArgument = q11EdgeS003G033082F03LogK := by
  have hBridge1 : q11EdgeS003G033082F03LogArgument = N3.frac (57585821328529873342329462688015708941345721) (1701301249461360788202647913398418025000000) := rfl
  have hInt2 : (1701301249461360788202647913398418025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (355044803611698081362227374474742368084681 : Int) * 57585821328529873342329462688015708941345721 + (-12017593375000089257551065067839057416952137 : Int) * 1701301249461360788202647913398418025000000 = 1 := rfl
  have hBridge4 : q11EdgeS003G033082F03LogArgument.num = (57585821328529873342329462688015708941345721 : Int) ∧ q11EdgeS003G033082F03LogArgument.den = (1701301249461360788202647913398418025000000 : Nat) := N3.canonical hInt2 (355044803611698081362227374474742368084681) (-12017593375000089257551065067839057416952137) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 145 ≤ 57585821328529873342329462688015708941345721 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (57585821328529873342329462688015708941345721 : Nat) < 2 ^ (145 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 57585821328529873342329462688015708941345721 = 145 := N3.log2 hInt5 hInt6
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
  have hInt21 : (57585821328529873342329462688015708941345721 : Int) * 1 * (54441639982763545222484733228749376800000000 : Int) = (57585821328529873342329462688015708941345721 : Int) * 1701301249461360788202647913398418025000000 * (32 : Int) := rfl
  have hBridge22 : (q11EdgeS003G033082F03LogArgument / pow2z (5 : Int)) = N3.frac (57585821328529873342329462688015708941345721) (54441639982763545222484733228749376800000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (54441639982763545222484733228749376800000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 54441639982763545222484733228749376799999999 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (57585821328529873342329462688015708941345721 : Int) * 3 ≤ (4 : Int) * 54441639982763545222484733228749376800000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 45009095945464560862950544850950380375962837 rfl
  have hBridge42 : (q11EdgeS003G033082F03LogArgument / pow2z (5 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (54441639982763545222484733228749376800000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 54441639982763545222484733228749376799999999 rfl
  have hInt45 : (2 : Int) * 54441639982763545222484733228749376800000000 ≤ (57585821328529873342329462688015708941345721 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 63874184020062529582018921606548373224037163 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS003G033082F03LogArgument / pow2z (5 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (145 : Int) - 140 = 5 := rfl
  have he : (Nat.log2 q11EdgeS003G033082F03LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS003G033082F03LogArgument.den : Int) = 5 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 57585821328529873342329462688015708941345721 : Int) - (Nat.log2 1701301249461360788202647913398418025000000 : Int)) = 5
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS003G033082F03LogArgument (5) he hBridge42 hBridge46
theorem q11EdgeS003G033082F03LogDown_exact : rdn (q11EdgeS003G033082F03LogArgument / pow2z q11EdgeS003G033082F03LogK) = q11EdgeS003G033082F03LogDown := by
  have hBridge1 : (32 : Rat) = N3.frac (32) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (32 : Int)
  have hInt2 : 0 ≤ (5 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5 rfl
  have hInt3 : ((2 : Int) ^ 5) = 32 := rfl
  have hBridge4 : pow2z (5 : Int) = (32 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (5 : Int) = (32 : Rat) := hBridge4
  have hBridge6 : pow2z (5 : Int) = N3.frac (32) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS003G033082F03LogK = pow2z (5 : Int) := by simp only [q11EdgeS003G033082F03LogK]
  have hBridge8 : pow2z q11EdgeS003G033082F03LogK = N3.frac (32) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G033082F03LogArgument = N3.frac (57585821328529873342329462688015708941345721) (1701301249461360788202647913398418025000000) := rfl
  have hInt10 : (1701301249461360788202647913398418025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (54441639982763545222484733228749376800000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (57585821328529873342329462688015708941345721 : Int) * 1 * (54441639982763545222484733228749376800000000 : Int) = (57585821328529873342329462688015708941345721 : Int) * 1701301249461360788202647913398418025000000 * (32 : Int) := rfl
  have hBridge15 : (q11EdgeS003G033082F03LogArgument / pow2z q11EdgeS003G033082F03LogK) = N3.frac (57585821328529873342329462688015708941345721) (54441639982763545222484733228749376800000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (54441639982763545222484733228749376800000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (1163011991662 : Int) * 54441639982763545222484733228749376800000000 ≤ (57585821328529873342329462688015708941345721 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 50377827657802707027044035948375163082346496 rfl
  have hInt18 : (57585821328529873342329462688015708941345721 : Int) * 1099511627776 < ((1163011991662 : Int)+1) * 54441639982763545222484733228749376800000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4063812324960838195440697280374213717653503 rfl
  have hBridge19 : (rdn (q11EdgeS003G033082F03LogArgument / pow2z q11EdgeS003G033082F03LogK)) = N3.frac (1163011991662) 1099511627776 := root129_rdn_cert (1163011991662 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS003G033082F03LogDown = N3.frac (581505995831) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1163011991662 : Int) * 549755813888 = (581505995831 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS003G033082F03LogArgument / pow2z q11EdgeS003G033082F03LogK)) = q11EdgeS003G033082F03LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS003G033082F03LogUp_exact : rup (q11EdgeS003G033082F03LogArgument / pow2z q11EdgeS003G033082F03LogK) = q11EdgeS003G033082F03LogUp := by
  have hBridge1 : (32 : Rat) = N3.frac (32) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (32 : Int)
  have hInt2 : 0 ≤ (5 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5 rfl
  have hInt3 : ((2 : Int) ^ 5) = 32 := rfl
  have hBridge4 : pow2z (5 : Int) = (32 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (5 : Int) = (32 : Rat) := hBridge4
  have hBridge6 : pow2z (5 : Int) = N3.frac (32) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS003G033082F03LogK = pow2z (5 : Int) := by simp only [q11EdgeS003G033082F03LogK]
  have hBridge8 : pow2z q11EdgeS003G033082F03LogK = N3.frac (32) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G033082F03LogArgument = N3.frac (57585821328529873342329462688015708941345721) (1701301249461360788202647913398418025000000) := rfl
  have hInt10 : (1701301249461360788202647913398418025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (54441639982763545222484733228749376800000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (57585821328529873342329462688015708941345721 : Int) * 1 * (54441639982763545222484733228749376800000000 : Int) = (57585821328529873342329462688015708941345721 : Int) * 1701301249461360788202647913398418025000000 * (32 : Int) := rfl
  have hBridge15 : (q11EdgeS003G033082F03LogArgument / pow2z q11EdgeS003G033082F03LogK) = N3.frac (57585821328529873342329462688015708941345721) (54441639982763545222484733228749376800000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (54441639982763545222484733228749376800000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((1163011991663 : Int)-1) * 54441639982763545222484733228749376800000000 < (57585821328529873342329462688015708941345721 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 50377827657802707027044035948375163082346495 rfl
  have hInt18 : (57585821328529873342329462688015708941345721 : Int) * 1099511627776 ≤ (1163011991663 : Int) * 54441639982763545222484733228749376800000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4063812324960838195440697280374213717653504 rfl
  have hBridge19 : (rup (q11EdgeS003G033082F03LogArgument / pow2z q11EdgeS003G033082F03LogK)) = N3.frac (1163011991663) 1099511627776 := root129_rup_cert (1163011991663 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS003G033082F03LogUp = N3.frac (1163011991663) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1163011991663 : Int) * 1099511627776 = (1163011991663 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS003G033082F03LogArgument / pow2z q11EdgeS003G033082F03LogK)) = q11EdgeS003G033082F03LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS003G033082F03LogY_exact : logCoordinate q11EdgeS003G033082F03LogDown = q11EdgeS003G033082F03LogY := by
  have hBridge1 : q11EdgeS003G033082F03LogDown = N3.frac (581505995831) (549755813888) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((581505995831 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (31750181943 : Int) * 549755813888 * 1 := rfl
  have hBridge7 : (q11EdgeS003G033082F03LogDown - (1 : Rat)) = N3.frac (31750181943) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((581505995831 : Int) * 1 + (1 : Int) * 549755813888) * (549755813888 : Int) = (1131261809719 : Int) * 549755813888 * 1 := rfl
  have hBridge13 : (q11EdgeS003G033082F03LogDown + (1 : Rat)) = N3.frac (1131261809719) (549755813888) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1131261809719 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1131261809719 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (31750181943 : Int) * 549755813888 * (1131261809719 : Int) = (31750181943 : Int) * 549755813888 * (1131261809719 : Int) := rfl
  have hBridge19 : ((q11EdgeS003G033082F03LogDown - (1 : Rat)) / (q11EdgeS003G033082F03LogDown + (1 : Rat))) = N3.frac (31750181943) (1131261809719) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS003G033082F03LogDown = ((q11EdgeS003G033082F03LogDown - (1 : Rat)) / (q11EdgeS003G033082F03LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS003G033082F03LogDown = N3.frac (31750181943) (1131261809719) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS003G033082F03LogY = N3.frac (31750181943) (1131261809719) := rfl
  have hInt23 : (1131261809719 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1131261809719 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (31750181943 : Int) * 1131261809719 = (31750181943 : Int) * 1131261809719 := rfl
  have hBridge26 : logCoordinate q11EdgeS003G033082F03LogDown = q11EdgeS003G033082F03LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS003G033082F03LogH0 : Rat := ((1321922702964736970579104906072115820205239343673888447967575743929083493753349584539500299827807233405690436306102642261452 : Rat) / 1321575532919980365478736251752258867681719463705272625142429333555491632505615495255223783281968702949624793991229165258385)
def q11EdgeS003G033082F03LogH1 : Rat := ((1033168278404734952480479600728183686888053790757920508575515223085275687575745385570026809117998049 : Rat) / 3098039797299931287310067186942211276094072706777037834708094824261780373648214642999807251045004355)
def q11EdgeS003G033082F03LogH2 : Rat := ((161478206807940937768013005236119339815849523963821270822275085401092066912 : Rat) / 806936732926817415256304463287052292465752001359405089540507155382694707185)
def q11EdgeS003G033082F03LogH3 : Rat := ((18026497610920182326930308244969072219683989813655 : Rat) / 126108171660178233702066688336645411405929905963117)
def q11EdgeS003G033082F03LogH4 : Rat := ((14086358769896499020745812 : Rat) / 126695574930741989323037139)
def q11EdgeS003G033082F03LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS003G033082F03LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS003G033082F03LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS003G033082F03LogP1 : Rat := ((1008074053413603255249 : Rat) / 1279753282128706962858961)
def q11EdgeS003G033082F03LogP2 : Rat := ((1016213297165732228876773561146569446052001 : Rat) / 1637768463119197840286580368008381966310777999521)
def q11EdgeS003G033082F03LogP3 : Rat := ((1024418257606662228411598996664371452306084768526203304930203249 : Rat) / 2095939566043681598068323281265070889521433769764688544261057546448557681)
def q11EdgeS003G033082F03LogP4 : Rat := ((1032689465336448798479516506278836130273297394542079010495559218407112431525596104001 : Rat) / 2682285538787819296372352542807109329951578101105660462950731449577299024803649041558274676229441)
def q11EdgeS003G033082F03LogP5 : Rat := ((1041027455239240673434731012025649114611993073346443705560162084250290162266524500014619745933005553151249 : Rat) / 3432663721870078871373340913642230825147323282351357467902413853390887357157442844818763073459658968700324140236958870801)
def q11EdgeS003G033082F03LogP6 : Rat := ((1049432766517869774602331304873055547231274019142050806112300362164326589360027623739771247684174049445490926895947476450156001 : Rat) / 4392962664507376335396923954974619766502767273034671810606005174800791485738123487530662157876980359006120176691530308525553779083825645184097761)
theorem q11EdgeS003G033082F03LogH6_exact : hsum (q11EdgeS003G033082F03LogY ^ 2) 6 0 = q11EdgeS003G033082F03LogH6 := by
  have hBridge1 : q11EdgeS003G033082F03LogY = N3.frac (31750181943) (1131261809719) := rfl
  have hInt2 : (1131261809719 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1131261809719 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1279753282128706962858961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (31750181943 : Int) * (31750181943 : Int) * (1279753282128706962858961 : Int) = (1008074053413603255249 : Int) * 1131261809719 * 1131261809719 := rfl
  have hBridge6 : (q11EdgeS003G033082F03LogY * q11EdgeS003G033082F03LogY) = N3.frac (1008074053413603255249) (1279753282128706962858961) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G033082F03LogY ^ 2) = (q11EdgeS003G033082F03LogY * q11EdgeS003G033082F03LogY) := pow_two q11EdgeS003G033082F03LogY
  have hBridge8 : (q11EdgeS003G033082F03LogY ^ 2) = N3.frac (1008074053413603255249) (1279753282128706962858961) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G033082F03LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS003G033082F03LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS003G033082F03LogH5_exact : hsum (q11EdgeS003G033082F03LogY ^ 2) 5 1 = q11EdgeS003G033082F03LogH5 := by
  have hBridge1 : q11EdgeS003G033082F03LogY = N3.frac (31750181943) (1131261809719) := rfl
  have hInt2 : (1131261809719 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1131261809719 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1279753282128706962858961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (31750181943 : Int) * (31750181943 : Int) * (1279753282128706962858961 : Int) = (1008074053413603255249 : Int) * 1131261809719 * 1131261809719 := rfl
  have hBridge6 : (q11EdgeS003G033082F03LogY * q11EdgeS003G033082F03LogY) = N3.frac (1008074053413603255249) (1279753282128706962858961) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G033082F03LogY ^ 2) = (q11EdgeS003G033082F03LogY * q11EdgeS003G033082F03LogY) := pow_two q11EdgeS003G033082F03LogY
  have hBridge8 : (q11EdgeS003G033082F03LogY ^ 2) = N3.frac (1008074053413603255249) (1279753282128706962858961) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G033082F03LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G033082F03LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (1279753282128706962858961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1008074053413603255249 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 1279753282128706962858961 * 1 := rfl
  have hBridge23 : ((q11EdgeS003G033082F03LogY ^ 2) * q11EdgeS003G033082F03LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS003G033082F03LogY ^ 2) * q11EdgeS003G033082F03LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS003G033082F03LogY ^ 2) * q11EdgeS003G033082F03LogH6)) = q11EdgeS003G033082F03LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G033082F03LogY ^ 2) 5 0 q11EdgeS003G033082F03LogH6 q11EdgeS003G033082F03LogH5 q11EdgeS003G033082F03LogH6_exact hBridge32
theorem q11EdgeS003G033082F03LogH4_exact : hsum (q11EdgeS003G033082F03LogY ^ 2) 4 2 = q11EdgeS003G033082F03LogH4 := by
  have hBridge1 : q11EdgeS003G033082F03LogY = N3.frac (31750181943) (1131261809719) := rfl
  have hInt2 : (1131261809719 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1131261809719 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1279753282128706962858961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (31750181943 : Int) * (31750181943 : Int) * (1279753282128706962858961 : Int) = (1008074053413603255249 : Int) * 1131261809719 * 1131261809719 := rfl
  have hBridge6 : (q11EdgeS003G033082F03LogY * q11EdgeS003G033082F03LogY) = N3.frac (1008074053413603255249) (1279753282128706962858961) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G033082F03LogY ^ 2) = (q11EdgeS003G033082F03LogY * q11EdgeS003G033082F03LogY) := pow_two q11EdgeS003G033082F03LogY
  have hBridge8 : (q11EdgeS003G033082F03LogY ^ 2) = N3.frac (1008074053413603255249) (1279753282128706962858961) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G033082F03LogH4 = N3.frac (14086358769896499020745812) (126695574930741989323037139) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G033082F03LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (1279753282128706962858961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (14077286103415776591448571 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1008074053413603255249 : Int) * (1 : Int) * (14077286103415776591448571 : Int) = (1008074053413603255249 : Int) * 1279753282128706962858961 * 11 := rfl
  have hBridge23 : ((q11EdgeS003G033082F03LogY ^ 2) * q11EdgeS003G033082F03LogH5) = N3.frac (1008074053413603255249) (14077286103415776591448571) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (14077286103415776591448571 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (126695574930741989323037139 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 14077286103415776591448571 + (1008074053413603255249 : Int) * 9) * (126695574930741989323037139 : Int) = (14086358769896499020745812 : Int) * 9 * 14077286103415776591448571 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS003G033082F03LogY ^ 2) * q11EdgeS003G033082F03LogH5)) = N3.frac (14086358769896499020745812) (126695574930741989323037139) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (126695574930741989323037139 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (126695574930741989323037139 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (14086358769896499020745812 : Int) * 126695574930741989323037139 = (14086358769896499020745812 : Int) * 126695574930741989323037139 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS003G033082F03LogY ^ 2) * q11EdgeS003G033082F03LogH5)) = q11EdgeS003G033082F03LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G033082F03LogY ^ 2) 4 1 q11EdgeS003G033082F03LogH5 q11EdgeS003G033082F03LogH4 q11EdgeS003G033082F03LogH5_exact hBridge32
theorem q11EdgeS003G033082F03LogH3_exact : hsum (q11EdgeS003G033082F03LogY ^ 2) 3 3 = q11EdgeS003G033082F03LogH3 := by
  have hBridge1 : q11EdgeS003G033082F03LogY = N3.frac (31750181943) (1131261809719) := rfl
  have hInt2 : (1131261809719 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1131261809719 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1279753282128706962858961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (31750181943 : Int) * (31750181943 : Int) * (1279753282128706962858961 : Int) = (1008074053413603255249 : Int) * 1131261809719 * 1131261809719 := rfl
  have hBridge6 : (q11EdgeS003G033082F03LogY * q11EdgeS003G033082F03LogY) = N3.frac (1008074053413603255249) (1279753282128706962858961) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G033082F03LogY ^ 2) = (q11EdgeS003G033082F03LogY * q11EdgeS003G033082F03LogY) := pow_two q11EdgeS003G033082F03LogY
  have hBridge8 : (q11EdgeS003G033082F03LogY ^ 2) = N3.frac (1008074053413603255249) (1279753282128706962858961) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G033082F03LogH3 = N3.frac (18026497610920182326930308244969072219683989813655) (126108171660178233702066688336645411405929905963117) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G033082F03LogH4 = N3.frac (14086358769896499020745812) (126695574930741989323037139) := rfl
  have hInt19 : (1279753282128706962858961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (126695574930741989323037139 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (18015453094311176243152384048092201629418557994731 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1008074053413603255249 : Int) * (14086358769896499020745812 : Int) * (18015453094311176243152384048092201629418557994731 : Int) = (1577788087000869111132028125267227180775974132 : Int) * 1279753282128706962858961 * 126695574930741989323037139 := rfl
  have hBridge23 : ((q11EdgeS003G033082F03LogY ^ 2) * q11EdgeS003G033082F03LogH4) = N3.frac (1577788087000869111132028125267227180775974132) (18015453094311176243152384048092201629418557994731) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (18015453094311176243152384048092201629418557994731 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (126108171660178233702066688336645411405929905963117 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 18015453094311176243152384048092201629418557994731 + (1577788087000869111132028125267227180775974132 : Int) * 7) * (126108171660178233702066688336645411405929905963117 : Int) = (18026497610920182326930308244969072219683989813655 : Int) * 7 * 18015453094311176243152384048092201629418557994731 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS003G033082F03LogY ^ 2) * q11EdgeS003G033082F03LogH4)) = N3.frac (18026497610920182326930308244969072219683989813655) (126108171660178233702066688336645411405929905963117) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (126108171660178233702066688336645411405929905963117 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (126108171660178233702066688336645411405929905963117 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (18026497610920182326930308244969072219683989813655 : Int) * 126108171660178233702066688336645411405929905963117 = (18026497610920182326930308244969072219683989813655 : Int) * 126108171660178233702066688336645411405929905963117 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS003G033082F03LogY ^ 2) * q11EdgeS003G033082F03LogH4)) = q11EdgeS003G033082F03LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G033082F03LogY ^ 2) 3 2 q11EdgeS003G033082F03LogH4 q11EdgeS003G033082F03LogH3 q11EdgeS003G033082F03LogH4_exact hBridge32
theorem q11EdgeS003G033082F03LogH2_exact : hsum (q11EdgeS003G033082F03LogY ^ 2) 2 4 = q11EdgeS003G033082F03LogH2 := by
  have hBridge1 : q11EdgeS003G033082F03LogY = N3.frac (31750181943) (1131261809719) := rfl
  have hInt2 : (1131261809719 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1131261809719 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1279753282128706962858961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (31750181943 : Int) * (31750181943 : Int) * (1279753282128706962858961 : Int) = (1008074053413603255249 : Int) * 1131261809719 * 1131261809719 := rfl
  have hBridge6 : (q11EdgeS003G033082F03LogY * q11EdgeS003G033082F03LogY) = N3.frac (1008074053413603255249) (1279753282128706962858961) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G033082F03LogY ^ 2) = (q11EdgeS003G033082F03LogY * q11EdgeS003G033082F03LogY) := pow_two q11EdgeS003G033082F03LogY
  have hBridge8 : (q11EdgeS003G033082F03LogY ^ 2) = N3.frac (1008074053413603255249) (1279753282128706962858961) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G033082F03LogH2 = N3.frac (161478206807940937768013005236119339815849523963821270822275085401092066912) (806936732926817415256304463287052292465752001359405089540507155382694707185) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G033082F03LogH3 = N3.frac (18026497610920182326930308244969072219683989813655) (126108171660178233702066688336645411405929905963117) := rfl
  have hInt19 : (1279753282128706962858961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (126108171660178233702066688336645411405929905963117 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (161387346585363483051260892657410458493150400271881017908101431076538941437 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1008074053413603255249 : Int) * (18026497610920182326930308244969072219683989813655 : Int) * (161387346585363483051260892657410458493150400271881017908101431076538941437 : Int) = (18172044515490943350422515741776264539824738388050582834730864910625095 : Int) * 1279753282128706962858961 * 126108171660178233702066688336645411405929905963117 := rfl
  have hBridge23 : ((q11EdgeS003G033082F03LogY ^ 2) * q11EdgeS003G033082F03LogH3) = N3.frac (18172044515490943350422515741776264539824738388050582834730864910625095) (161387346585363483051260892657410458493150400271881017908101431076538941437) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (161387346585363483051260892657410458493150400271881017908101431076538941437 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (806936732926817415256304463287052292465752001359405089540507155382694707185 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 161387346585363483051260892657410458493150400271881017908101431076538941437 + (18172044515490943350422515741776264539824738388050582834730864910625095 : Int) * 5) * (806936732926817415256304463287052292465752001359405089540507155382694707185 : Int) = (161478206807940937768013005236119339815849523963821270822275085401092066912 : Int) * 5 * 161387346585363483051260892657410458493150400271881017908101431076538941437 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS003G033082F03LogY ^ 2) * q11EdgeS003G033082F03LogH3)) = N3.frac (161478206807940937768013005236119339815849523963821270822275085401092066912) (806936732926817415256304463287052292465752001359405089540507155382694707185) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (806936732926817415256304463287052292465752001359405089540507155382694707185 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (806936732926817415256304463287052292465752001359405089540507155382694707185 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (161478206807940937768013005236119339815849523963821270822275085401092066912 : Int) * 806936732926817415256304463287052292465752001359405089540507155382694707185 = (161478206807940937768013005236119339815849523963821270822275085401092066912 : Int) * 806936732926817415256304463287052292465752001359405089540507155382694707185 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS003G033082F03LogY ^ 2) * q11EdgeS003G033082F03LogH3)) = q11EdgeS003G033082F03LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G033082F03LogY ^ 2) 2 3 q11EdgeS003G033082F03LogH3 q11EdgeS003G033082F03LogH2 q11EdgeS003G033082F03LogH3_exact hBridge32
theorem q11EdgeS003G033082F03LogH1_exact : hsum (q11EdgeS003G033082F03LogY ^ 2) 1 5 = q11EdgeS003G033082F03LogH1 := by
  have hBridge1 : q11EdgeS003G033082F03LogY = N3.frac (31750181943) (1131261809719) := rfl
  have hInt2 : (1131261809719 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1131261809719 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1279753282128706962858961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (31750181943 : Int) * (31750181943 : Int) * (1279753282128706962858961 : Int) = (1008074053413603255249 : Int) * 1131261809719 * 1131261809719 := rfl
  have hBridge6 : (q11EdgeS003G033082F03LogY * q11EdgeS003G033082F03LogY) = N3.frac (1008074053413603255249) (1279753282128706962858961) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G033082F03LogY ^ 2) = (q11EdgeS003G033082F03LogY * q11EdgeS003G033082F03LogY) := pow_two q11EdgeS003G033082F03LogY
  have hBridge8 : (q11EdgeS003G033082F03LogY ^ 2) = N3.frac (1008074053413603255249) (1279753282128706962858961) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G033082F03LogH1 = N3.frac (1033168278404734952480479600728183686888053790757920508575515223085275687575745385570026809117998049) (3098039797299931287310067186942211276094072706777037834708094824261780373648214642999807251045004355) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G033082F03LogH2 = N3.frac (161478206807940937768013005236119339815849523963821270822275085401092066912) (806936732926817415256304463287052292465752001359405089540507155382694707185) := rfl
  have hInt19 : (1279753282128706962858961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (806936732926817415256304463287052292465752001359405089540507155382694707185 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1032679932433310429103355728980737092031357568925679278236031608087260124549404880999935750348334785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1008074053413603255249 : Int) * (161478206807940937768013005236119339815849523963821270822275085401092066912 : Int) * (1032679932433310429103355728980737092031357568925679278236031608087260124549404880999935750348334785 : Int) = (162781990474841125707957249148864952232073944080410113161204999338521008780168190030352923221088 : Int) * 1279753282128706962858961 * 806936732926817415256304463287052292465752001359405089540507155382694707185 := rfl
  have hBridge23 : ((q11EdgeS003G033082F03LogY ^ 2) * q11EdgeS003G033082F03LogH2) = N3.frac (162781990474841125707957249148864952232073944080410113161204999338521008780168190030352923221088) (1032679932433310429103355728980737092031357568925679278236031608087260124549404880999935750348334785) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1032679932433310429103355728980737092031357568925679278236031608087260124549404880999935750348334785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (3098039797299931287310067186942211276094072706777037834708094824261780373648214642999807251045004355 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1032679932433310429103355728980737092031357568925679278236031608087260124549404880999935750348334785 + (162781990474841125707957249148864952232073944080410113161204999338521008780168190030352923221088 : Int) * 3) * (3098039797299931287310067186942211276094072706777037834708094824261780373648214642999807251045004355 : Int) = (1033168278404734952480479600728183686888053790757920508575515223085275687575745385570026809117998049 : Int) * 3 * 1032679932433310429103355728980737092031357568925679278236031608087260124549404880999935750348334785 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS003G033082F03LogY ^ 2) * q11EdgeS003G033082F03LogH2)) = N3.frac (1033168278404734952480479600728183686888053790757920508575515223085275687575745385570026809117998049) (3098039797299931287310067186942211276094072706777037834708094824261780373648214642999807251045004355) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (3098039797299931287310067186942211276094072706777037834708094824261780373648214642999807251045004355 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (3098039797299931287310067186942211276094072706777037834708094824261780373648214642999807251045004355 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1033168278404734952480479600728183686888053790757920508575515223085275687575745385570026809117998049 : Int) * 3098039797299931287310067186942211276094072706777037834708094824261780373648214642999807251045004355 = (1033168278404734952480479600728183686888053790757920508575515223085275687575745385570026809117998049 : Int) * 3098039797299931287310067186942211276094072706777037834708094824261780373648214642999807251045004355 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS003G033082F03LogY ^ 2) * q11EdgeS003G033082F03LogH2)) = q11EdgeS003G033082F03LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G033082F03LogY ^ 2) 1 4 q11EdgeS003G033082F03LogH2 q11EdgeS003G033082F03LogH1 q11EdgeS003G033082F03LogH2_exact hBridge32
theorem q11EdgeS003G033082F03LogH0_exact : hsum (q11EdgeS003G033082F03LogY ^ 2) 0 6 = q11EdgeS003G033082F03LogH0 := by
  have hBridge1 : q11EdgeS003G033082F03LogY = N3.frac (31750181943) (1131261809719) := rfl
  have hInt2 : (1131261809719 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1131261809719 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1279753282128706962858961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (31750181943 : Int) * (31750181943 : Int) * (1279753282128706962858961 : Int) = (1008074053413603255249 : Int) * 1131261809719 * 1131261809719 := rfl
  have hBridge6 : (q11EdgeS003G033082F03LogY * q11EdgeS003G033082F03LogY) = N3.frac (1008074053413603255249) (1279753282128706962858961) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G033082F03LogY ^ 2) = (q11EdgeS003G033082F03LogY * q11EdgeS003G033082F03LogY) := pow_two q11EdgeS003G033082F03LogY
  have hBridge8 : (q11EdgeS003G033082F03LogY ^ 2) = N3.frac (1008074053413603255249) (1279753282128706962858961) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G033082F03LogH0 = N3.frac (1321922702964736970579104906072115820205239343673888447967575743929083493753349584539500299827807233405690436306102642261452) (1321575532919980365478736251752258867681719463705272625142429333555491632505615495255223783281968702949624793991229165258385) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G033082F03LogH1 = N3.frac (1033168278404734952480479600728183686888053790757920508575515223085275687575745385570026809117998049) (3098039797299931287310067186942211276094072706777037834708094824261780373648214642999807251045004355) := rfl
  have hInt19 : (1279753282128706962858961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3098039797299931287310067186942211276094072706777037834708094824261780373648214642999807251045004355 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1321575532919980365478736251752258867681719463705272625142429333555491632505615495255223783281968702949624793991229165258385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1008074053413603255249 : Int) * (1033168278404734952480479600728183686888053790757920508575515223085275687575745385570026809117998049 : Int) * (1321575532919980365478736251752258867681719463705272625142429333555491632505615495255223783281968702949624793991229165258385 : Int) = (347170044756605100368654319856952523519879968615822825146410373591861247734089284276516545838530456065642314873477003067 : Int) * 1279753282128706962858961 * 3098039797299931287310067186942211276094072706777037834708094824261780373648214642999807251045004355 := rfl
  have hBridge23 : ((q11EdgeS003G033082F03LogY ^ 2) * q11EdgeS003G033082F03LogH1) = N3.frac (347170044756605100368654319856952523519879968615822825146410373591861247734089284276516545838530456065642314873477003067) (1321575532919980365478736251752258867681719463705272625142429333555491632505615495255223783281968702949624793991229165258385) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1321575532919980365478736251752258867681719463705272625142429333555491632505615495255223783281968702949624793991229165258385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1321575532919980365478736251752258867681719463705272625142429333555491632505615495255223783281968702949624793991229165258385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1321575532919980365478736251752258867681719463705272625142429333555491632505615495255223783281968702949624793991229165258385 + (347170044756605100368654319856952523519879968615822825146410373591861247734089284276516545838530456065642314873477003067 : Int) * 1) * (1321575532919980365478736251752258867681719463705272625142429333555491632505615495255223783281968702949624793991229165258385 : Int) = (1321922702964736970579104906072115820205239343673888447967575743929083493753349584539500299827807233405690436306102642261452 : Int) * 1 * 1321575532919980365478736251752258867681719463705272625142429333555491632505615495255223783281968702949624793991229165258385 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS003G033082F03LogY ^ 2) * q11EdgeS003G033082F03LogH1)) = N3.frac (1321922702964736970579104906072115820205239343673888447967575743929083493753349584539500299827807233405690436306102642261452) (1321575532919980365478736251752258867681719463705272625142429333555491632505615495255223783281968702949624793991229165258385) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1321575532919980365478736251752258867681719463705272625142429333555491632505615495255223783281968702949624793991229165258385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1321575532919980365478736251752258867681719463705272625142429333555491632505615495255223783281968702949624793991229165258385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1321922702964736970579104906072115820205239343673888447967575743929083493753349584539500299827807233405690436306102642261452 : Int) * 1321575532919980365478736251752258867681719463705272625142429333555491632505615495255223783281968702949624793991229165258385 = (1321922702964736970579104906072115820205239343673888447967575743929083493753349584539500299827807233405690436306102642261452 : Int) * 1321575532919980365478736251752258867681719463705272625142429333555491632505615495255223783281968702949624793991229165258385 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS003G033082F03LogY ^ 2) * q11EdgeS003G033082F03LogH1)) = q11EdgeS003G033082F03LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G033082F03LogY ^ 2) 0 5 q11EdgeS003G033082F03LogH1 q11EdgeS003G033082F03LogH0 q11EdgeS003G033082F03LogH1_exact hBridge32
theorem q11EdgeS003G033082F03LogP0_exact : (q11EdgeS003G033082F03LogY ^ 2) ^ (0 : Nat) = q11EdgeS003G033082F03LogP0 := by
  have hBridge1 : q11EdgeS003G033082F03LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS003G033082F03LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS003G033082F03LogP1_exact : (q11EdgeS003G033082F03LogY ^ 2) ^ (1 : Nat) = q11EdgeS003G033082F03LogP1 := by
  have hBridge1 : q11EdgeS003G033082F03LogP1 = N3.frac (1008074053413603255249) (1279753282128706962858961) := rfl
  have hBridge2 : q11EdgeS003G033082F03LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS003G033082F03LogY = N3.frac (31750181943) (1131261809719) := rfl
  have hInt4 : (1131261809719 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1131261809719 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1279753282128706962858961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (31750181943 : Int) * (31750181943 : Int) * (1279753282128706962858961 : Int) = (1008074053413603255249 : Int) * 1131261809719 * 1131261809719 := rfl
  have hBridge8 : (q11EdgeS003G033082F03LogY * q11EdgeS003G033082F03LogY) = N3.frac (1008074053413603255249) (1279753282128706962858961) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G033082F03LogY ^ 2) = (q11EdgeS003G033082F03LogY * q11EdgeS003G033082F03LogY) := pow_two q11EdgeS003G033082F03LogY
  have hBridge10 : (q11EdgeS003G033082F03LogY ^ 2) = N3.frac (1008074053413603255249) (1279753282128706962858961) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1279753282128706962858961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1279753282128706962858961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (1008074053413603255249 : Int) * (1279753282128706962858961 : Int) = (1008074053413603255249 : Int) * 1 * 1279753282128706962858961 := rfl
  have hBridge15 : (q11EdgeS003G033082F03LogP0 * (q11EdgeS003G033082F03LogY ^ 2)) = N3.frac (1008074053413603255249) (1279753282128706962858961) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1279753282128706962858961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1279753282128706962858961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1008074053413603255249 : Int) * 1279753282128706962858961 = (1008074053413603255249 : Int) * 1279753282128706962858961 := rfl
  have hBridge19 : (q11EdgeS003G033082F03LogP0 * (q11EdgeS003G033082F03LogY ^ 2)) = q11EdgeS003G033082F03LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G033082F03LogY ^ 2) 0 q11EdgeS003G033082F03LogP0 q11EdgeS003G033082F03LogP1 q11EdgeS003G033082F03LogP0_exact hBridge19
theorem q11EdgeS003G033082F03LogP2_exact : (q11EdgeS003G033082F03LogY ^ 2) ^ (2 : Nat) = q11EdgeS003G033082F03LogP2 := by
  have hBridge1 : q11EdgeS003G033082F03LogP2 = N3.frac (1016213297165732228876773561146569446052001) (1637768463119197840286580368008381966310777999521) := rfl
  have hBridge2 : q11EdgeS003G033082F03LogP1 = N3.frac (1008074053413603255249) (1279753282128706962858961) := rfl
  have hBridge3 : q11EdgeS003G033082F03LogY = N3.frac (31750181943) (1131261809719) := rfl
  have hInt4 : (1131261809719 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1131261809719 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1279753282128706962858961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (31750181943 : Int) * (31750181943 : Int) * (1279753282128706962858961 : Int) = (1008074053413603255249 : Int) * 1131261809719 * 1131261809719 := rfl
  have hBridge8 : (q11EdgeS003G033082F03LogY * q11EdgeS003G033082F03LogY) = N3.frac (1008074053413603255249) (1279753282128706962858961) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G033082F03LogY ^ 2) = (q11EdgeS003G033082F03LogY * q11EdgeS003G033082F03LogY) := pow_two q11EdgeS003G033082F03LogY
  have hBridge10 : (q11EdgeS003G033082F03LogY ^ 2) = N3.frac (1008074053413603255249) (1279753282128706962858961) := hBridge9.trans hBridge8
  have hInt11 : (1279753282128706962858961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1279753282128706962858961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1637768463119197840286580368008381966310777999521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1008074053413603255249 : Int) * (1008074053413603255249 : Int) * (1637768463119197840286580368008381966310777999521 : Int) = (1016213297165732228876773561146569446052001 : Int) * 1279753282128706962858961 * 1279753282128706962858961 := rfl
  have hBridge15 : (q11EdgeS003G033082F03LogP1 * (q11EdgeS003G033082F03LogY ^ 2)) = N3.frac (1016213297165732228876773561146569446052001) (1637768463119197840286580368008381966310777999521) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1637768463119197840286580368008381966310777999521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1637768463119197840286580368008381966310777999521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1016213297165732228876773561146569446052001 : Int) * 1637768463119197840286580368008381966310777999521 = (1016213297165732228876773561146569446052001 : Int) * 1637768463119197840286580368008381966310777999521 := rfl
  have hBridge19 : (q11EdgeS003G033082F03LogP1 * (q11EdgeS003G033082F03LogY ^ 2)) = q11EdgeS003G033082F03LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G033082F03LogY ^ 2) 1 q11EdgeS003G033082F03LogP1 q11EdgeS003G033082F03LogP2 q11EdgeS003G033082F03LogP1_exact hBridge19
theorem q11EdgeS003G033082F03LogP3_exact : (q11EdgeS003G033082F03LogY ^ 2) ^ (3 : Nat) = q11EdgeS003G033082F03LogP3 := by
  have hBridge1 : q11EdgeS003G033082F03LogP3 = N3.frac (1024418257606662228411598996664371452306084768526203304930203249) (2095939566043681598068323281265070889521433769764688544261057546448557681) := rfl
  have hBridge2 : q11EdgeS003G033082F03LogP2 = N3.frac (1016213297165732228876773561146569446052001) (1637768463119197840286580368008381966310777999521) := rfl
  have hBridge3 : q11EdgeS003G033082F03LogY = N3.frac (31750181943) (1131261809719) := rfl
  have hInt4 : (1131261809719 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1131261809719 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1279753282128706962858961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (31750181943 : Int) * (31750181943 : Int) * (1279753282128706962858961 : Int) = (1008074053413603255249 : Int) * 1131261809719 * 1131261809719 := rfl
  have hBridge8 : (q11EdgeS003G033082F03LogY * q11EdgeS003G033082F03LogY) = N3.frac (1008074053413603255249) (1279753282128706962858961) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G033082F03LogY ^ 2) = (q11EdgeS003G033082F03LogY * q11EdgeS003G033082F03LogY) := pow_two q11EdgeS003G033082F03LogY
  have hBridge10 : (q11EdgeS003G033082F03LogY ^ 2) = N3.frac (1008074053413603255249) (1279753282128706962858961) := hBridge9.trans hBridge8
  have hInt11 : (1637768463119197840286580368008381966310777999521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1279753282128706962858961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2095939566043681598068323281265070889521433769764688544261057546448557681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1016213297165732228876773561146569446052001 : Int) * (1008074053413603255249 : Int) * (2095939566043681598068323281265070889521433769764688544261057546448557681 : Int) = (1024418257606662228411598996664371452306084768526203304930203249 : Int) * 1637768463119197840286580368008381966310777999521 * 1279753282128706962858961 := rfl
  have hBridge15 : (q11EdgeS003G033082F03LogP2 * (q11EdgeS003G033082F03LogY ^ 2)) = N3.frac (1024418257606662228411598996664371452306084768526203304930203249) (2095939566043681598068323281265070889521433769764688544261057546448557681) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (2095939566043681598068323281265070889521433769764688544261057546448557681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2095939566043681598068323281265070889521433769764688544261057546448557681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1024418257606662228411598996664371452306084768526203304930203249 : Int) * 2095939566043681598068323281265070889521433769764688544261057546448557681 = (1024418257606662228411598996664371452306084768526203304930203249 : Int) * 2095939566043681598068323281265070889521433769764688544261057546448557681 := rfl
  have hBridge19 : (q11EdgeS003G033082F03LogP2 * (q11EdgeS003G033082F03LogY ^ 2)) = q11EdgeS003G033082F03LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G033082F03LogY ^ 2) 2 q11EdgeS003G033082F03LogP2 q11EdgeS003G033082F03LogP3 q11EdgeS003G033082F03LogP2_exact hBridge19
theorem q11EdgeS003G033082F03LogP4_exact : (q11EdgeS003G033082F03LogY ^ 2) ^ (4 : Nat) = q11EdgeS003G033082F03LogP4 := by
  have hBridge1 : q11EdgeS003G033082F03LogP4 = N3.frac (1032689465336448798479516506278836130273297394542079010495559218407112431525596104001) (2682285538787819296372352542807109329951578101105660462950731449577299024803649041558274676229441) := rfl
  have hBridge2 : q11EdgeS003G033082F03LogP3 = N3.frac (1024418257606662228411598996664371452306084768526203304930203249) (2095939566043681598068323281265070889521433769764688544261057546448557681) := rfl
  have hBridge3 : q11EdgeS003G033082F03LogY = N3.frac (31750181943) (1131261809719) := rfl
  have hInt4 : (1131261809719 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1131261809719 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1279753282128706962858961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (31750181943 : Int) * (31750181943 : Int) * (1279753282128706962858961 : Int) = (1008074053413603255249 : Int) * 1131261809719 * 1131261809719 := rfl
  have hBridge8 : (q11EdgeS003G033082F03LogY * q11EdgeS003G033082F03LogY) = N3.frac (1008074053413603255249) (1279753282128706962858961) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G033082F03LogY ^ 2) = (q11EdgeS003G033082F03LogY * q11EdgeS003G033082F03LogY) := pow_two q11EdgeS003G033082F03LogY
  have hBridge10 : (q11EdgeS003G033082F03LogY ^ 2) = N3.frac (1008074053413603255249) (1279753282128706962858961) := hBridge9.trans hBridge8
  have hInt11 : (2095939566043681598068323281265070889521433769764688544261057546448557681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1279753282128706962858961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2682285538787819296372352542807109329951578101105660462950731449577299024803649041558274676229441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1024418257606662228411598996664371452306084768526203304930203249 : Int) * (1008074053413603255249 : Int) * (2682285538787819296372352542807109329951578101105660462950731449577299024803649041558274676229441 : Int) = (1032689465336448798479516506278836130273297394542079010495559218407112431525596104001 : Int) * 2095939566043681598068323281265070889521433769764688544261057546448557681 * 1279753282128706962858961 := rfl
  have hBridge15 : (q11EdgeS003G033082F03LogP3 * (q11EdgeS003G033082F03LogY ^ 2)) = N3.frac (1032689465336448798479516506278836130273297394542079010495559218407112431525596104001) (2682285538787819296372352542807109329951578101105660462950731449577299024803649041558274676229441) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (2682285538787819296372352542807109329951578101105660462950731449577299024803649041558274676229441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2682285538787819296372352542807109329951578101105660462950731449577299024803649041558274676229441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1032689465336448798479516506278836130273297394542079010495559218407112431525596104001 : Int) * 2682285538787819296372352542807109329951578101105660462950731449577299024803649041558274676229441 = (1032689465336448798479516506278836130273297394542079010495559218407112431525596104001 : Int) * 2682285538787819296372352542807109329951578101105660462950731449577299024803649041558274676229441 := rfl
  have hBridge19 : (q11EdgeS003G033082F03LogP3 * (q11EdgeS003G033082F03LogY ^ 2)) = q11EdgeS003G033082F03LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G033082F03LogY ^ 2) 3 q11EdgeS003G033082F03LogP3 q11EdgeS003G033082F03LogP4 q11EdgeS003G033082F03LogP3_exact hBridge19
theorem q11EdgeS003G033082F03LogP5_exact : (q11EdgeS003G033082F03LogY ^ 2) ^ (5 : Nat) = q11EdgeS003G033082F03LogP5 := by
  have hBridge1 : q11EdgeS003G033082F03LogP5 = N3.frac (1041027455239240673434731012025649114611993073346443705560162084250290162266524500014619745933005553151249) (3432663721870078871373340913642230825147323282351357467902413853390887357157442844818763073459658968700324140236958870801) := rfl
  have hBridge2 : q11EdgeS003G033082F03LogP4 = N3.frac (1032689465336448798479516506278836130273297394542079010495559218407112431525596104001) (2682285538787819296372352542807109329951578101105660462950731449577299024803649041558274676229441) := rfl
  have hBridge3 : q11EdgeS003G033082F03LogY = N3.frac (31750181943) (1131261809719) := rfl
  have hInt4 : (1131261809719 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1131261809719 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1279753282128706962858961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (31750181943 : Int) * (31750181943 : Int) * (1279753282128706962858961 : Int) = (1008074053413603255249 : Int) * 1131261809719 * 1131261809719 := rfl
  have hBridge8 : (q11EdgeS003G033082F03LogY * q11EdgeS003G033082F03LogY) = N3.frac (1008074053413603255249) (1279753282128706962858961) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G033082F03LogY ^ 2) = (q11EdgeS003G033082F03LogY * q11EdgeS003G033082F03LogY) := pow_two q11EdgeS003G033082F03LogY
  have hBridge10 : (q11EdgeS003G033082F03LogY ^ 2) = N3.frac (1008074053413603255249) (1279753282128706962858961) := hBridge9.trans hBridge8
  have hInt11 : (2682285538787819296372352542807109329951578101105660462950731449577299024803649041558274676229441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1279753282128706962858961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (3432663721870078871373340913642230825147323282351357467902413853390887357157442844818763073459658968700324140236958870801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1032689465336448798479516506278836130273297394542079010495559218407112431525596104001 : Int) * (1008074053413603255249 : Int) * (3432663721870078871373340913642230825147323282351357467902413853390887357157442844818763073459658968700324140236958870801 : Int) = (1041027455239240673434731012025649114611993073346443705560162084250290162266524500014619745933005553151249 : Int) * 2682285538787819296372352542807109329951578101105660462950731449577299024803649041558274676229441 * 1279753282128706962858961 := rfl
  have hBridge15 : (q11EdgeS003G033082F03LogP4 * (q11EdgeS003G033082F03LogY ^ 2)) = N3.frac (1041027455239240673434731012025649114611993073346443705560162084250290162266524500014619745933005553151249) (3432663721870078871373340913642230825147323282351357467902413853390887357157442844818763073459658968700324140236958870801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (3432663721870078871373340913642230825147323282351357467902413853390887357157442844818763073459658968700324140236958870801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (3432663721870078871373340913642230825147323282351357467902413853390887357157442844818763073459658968700324140236958870801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1041027455239240673434731012025649114611993073346443705560162084250290162266524500014619745933005553151249 : Int) * 3432663721870078871373340913642230825147323282351357467902413853390887357157442844818763073459658968700324140236958870801 = (1041027455239240673434731012025649114611993073346443705560162084250290162266524500014619745933005553151249 : Int) * 3432663721870078871373340913642230825147323282351357467902413853390887357157442844818763073459658968700324140236958870801 := rfl
  have hBridge19 : (q11EdgeS003G033082F03LogP4 * (q11EdgeS003G033082F03LogY ^ 2)) = q11EdgeS003G033082F03LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G033082F03LogY ^ 2) 4 q11EdgeS003G033082F03LogP4 q11EdgeS003G033082F03LogP5 q11EdgeS003G033082F03LogP4_exact hBridge19
theorem q11EdgeS003G033082F03LogP6_exact : (q11EdgeS003G033082F03LogY ^ 2) ^ (6 : Nat) = q11EdgeS003G033082F03LogP6 := by
  have hBridge1 : q11EdgeS003G033082F03LogP6 = N3.frac (1049432766517869774602331304873055547231274019142050806112300362164326589360027623739771247684174049445490926895947476450156001) (4392962664507376335396923954974619766502767273034671810606005174800791485738123487530662157876980359006120176691530308525553779083825645184097761) := rfl
  have hBridge2 : q11EdgeS003G033082F03LogP5 = N3.frac (1041027455239240673434731012025649114611993073346443705560162084250290162266524500014619745933005553151249) (3432663721870078871373340913642230825147323282351357467902413853390887357157442844818763073459658968700324140236958870801) := rfl
  have hBridge3 : q11EdgeS003G033082F03LogY = N3.frac (31750181943) (1131261809719) := rfl
  have hInt4 : (1131261809719 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1131261809719 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1279753282128706962858961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (31750181943 : Int) * (31750181943 : Int) * (1279753282128706962858961 : Int) = (1008074053413603255249 : Int) * 1131261809719 * 1131261809719 := rfl
  have hBridge8 : (q11EdgeS003G033082F03LogY * q11EdgeS003G033082F03LogY) = N3.frac (1008074053413603255249) (1279753282128706962858961) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G033082F03LogY ^ 2) = (q11EdgeS003G033082F03LogY * q11EdgeS003G033082F03LogY) := pow_two q11EdgeS003G033082F03LogY
  have hBridge10 : (q11EdgeS003G033082F03LogY ^ 2) = N3.frac (1008074053413603255249) (1279753282128706962858961) := hBridge9.trans hBridge8
  have hInt11 : (3432663721870078871373340913642230825147323282351357467902413853390887357157442844818763073459658968700324140236958870801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1279753282128706962858961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4392962664507376335396923954974619766502767273034671810606005174800791485738123487530662157876980359006120176691530308525553779083825645184097761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1041027455239240673434731012025649114611993073346443705560162084250290162266524500014619745933005553151249 : Int) * (1008074053413603255249 : Int) * (4392962664507376335396923954974619766502767273034671810606005174800791485738123487530662157876980359006120176691530308525553779083825645184097761 : Int) = (1049432766517869774602331304873055547231274019142050806112300362164326589360027623739771247684174049445490926895947476450156001 : Int) * 3432663721870078871373340913642230825147323282351357467902413853390887357157442844818763073459658968700324140236958870801 * 1279753282128706962858961 := rfl
  have hBridge15 : (q11EdgeS003G033082F03LogP5 * (q11EdgeS003G033082F03LogY ^ 2)) = N3.frac (1049432766517869774602331304873055547231274019142050806112300362164326589360027623739771247684174049445490926895947476450156001) (4392962664507376335396923954974619766502767273034671810606005174800791485738123487530662157876980359006120176691530308525553779083825645184097761) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (4392962664507376335396923954974619766502767273034671810606005174800791485738123487530662157876980359006120176691530308525553779083825645184097761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (4392962664507376335396923954974619766502767273034671810606005174800791485738123487530662157876980359006120176691530308525553779083825645184097761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1049432766517869774602331304873055547231274019142050806112300362164326589360027623739771247684174049445490926895947476450156001 : Int) * 4392962664507376335396923954974619766502767273034671810606005174800791485738123487530662157876980359006120176691530308525553779083825645184097761 = (1049432766517869774602331304873055547231274019142050806112300362164326589360027623739771247684174049445490926895947476450156001 : Int) * 4392962664507376335396923954974619766502767273034671810606005174800791485738123487530662157876980359006120176691530308525553779083825645184097761 := rfl
  have hBridge19 : (q11EdgeS003G033082F03LogP5 * (q11EdgeS003G033082F03LogY ^ 2)) = q11EdgeS003G033082F03LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G033082F03LogY ^ 2) 5 q11EdgeS003G033082F03LogP5 q11EdgeS003G033082F03LogP6 q11EdgeS003G033082F03LogP5_exact hBridge19
def q11EdgeS003G033082F03LogPositive : QI := ⟨((3872351289041 : Rat) / 1099511627776), ((3872351289043 : Rat) / 1099511627776)⟩
theorem q11EdgeS003G033082F03LogPositive_exact : logPos q11EdgeS003G033082F03LogArgument q11EdgeS003G033082F03LogK = q11EdgeS003G033082F03LogPositive := by
  refine q11LogPos082_exact q11EdgeS003G033082F03LogArgument q11EdgeS003G033082F03LogK q11EdgeS003G033082F03LogDown q11EdgeS003G033082F03LogUp q11EdgeS003G033082F03LogY q11EdgeS003G033082F03LogH0 q11EdgeS003G033082F03LogP6 q11EdgeS003G033082F03LogPositive
    q11EdgeS003G033082F03LogDown_exact q11EdgeS003G033082F03LogUp_exact q11EdgeS003G033082F03LogY_exact q11EdgeS003G033082F03LogH0_exact q11EdgeS003G033082F03LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G033082F03LogDown = N3.frac (581505995831) (549755813888) := rfl
  have hBridge5 : q11EdgeS003G033082F03LogUp = N3.frac (1163011991663) (1099511627776) := rfl
  have hBridge6 : q11EdgeS003G033082F03LogY = N3.frac (31750181943) (1131261809719) := rfl
  have hBridge7 : q11EdgeS003G033082F03LogH0 = N3.frac (1321922702964736970579104906072115820205239343673888447967575743929083493753349584539500299827807233405690436306102642261452) (1321575532919980365478736251752258867681719463705272625142429333555491632505615495255223783281968702949624793991229165258385) := rfl
  have hBridge8 : q11EdgeS003G033082F03LogP6 = N3.frac (1049432766517869774602331304873055547231274019142050806112300362164326589360027623739771247684174049445490926895947476450156001) (4392962664507376335396923954974619766502767273034671810606005174800791485738123487530662157876980359006120176691530308525553779083825645184097761) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (549755813888 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 549755813887 rfl
  have hInt11 : (0 : Int) * 549755813888 < (581505995831 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 581505995830 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS003G033082F03LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt14 : 0 < (1131261809719 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1131261809718 rfl
  have hInt15 : (0 : Int) * 1131261809719 ≤ (31750181943 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 31750181943 rfl
  have hBridge16 : (0 : Rat) ≤ q11EdgeS003G033082F03LogY := by simpa only [hBridge1, hBridge6] using N3.le hInt13 hInt14 hInt15
  have hInt17 : (1131261809719 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1321575532919980365478736251752258867681719463705272625142429333555491632505615495255223783281968702949624793991229165258385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1495047929051408848665422205970351151499787722604892847160894508010056556899064271592392914863889772159911677742550462503454337339243815 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (31750181943 : Int) * (1321922702964736970579104906072115820205239343673888447967575743929083493753349584539500299827807233405690436306102642261452 : Int) * (1495047929051408848665422205970351151499787722604892847160894508010056556899064271592392914863889772159911677742550462503454337339243815 : Int) = (41971286333712744329025218841873602770485024763507864281256418434381978615906953274812594389835931231362138884253811733034141975361236 : Int) * 1131261809719 * 1321575532919980365478736251752258867681719463705272625142429333555491632505615495255223783281968702949624793991229165258385 := rfl
  have hBridge21 : (q11EdgeS003G033082F03LogY * q11EdgeS003G033082F03LogH0) = N3.frac (41971286333712744329025218841873602770485024763507864281256418434381978615906953274812594389835931231362138884253811733034141975361236) (1495047929051408848665422205970351151499787722604892847160894508010056556899064271592392914863889772159911677742550462503454337339243815) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1495047929051408848665422205970351151499787722604892847160894508010056556899064271592392914863889772159911677742550462503454337339243815 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1495047929051408848665422205970351151499787722604892847160894508010056556899064271592392914863889772159911677742550462503454337339243815 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2 : Int) * (41971286333712744329025218841873602770485024763507864281256418434381978615906953274812594389835931231362138884253811733034141975361236 : Int) * (1495047929051408848665422205970351151499787722604892847160894508010056556899064271592392914863889772159911677742550462503454337339243815 : Int) = (83942572667425488658050437683747205540970049527015728562512836868763957231813906549625188779671862462724277768507623466068283950722472 : Int) * 1 * 1495047929051408848665422205970351151499787722604892847160894508010056556899064271592392914863889772159911677742550462503454337339243815 := rfl
  have hBridge26 : ((2 : Rat) * (q11EdgeS003G033082F03LogY * q11EdgeS003G033082F03LogH0)) = N3.frac (83942572667425488658050437683747205540970049527015728562512836868763957231813906549625188779671862462724277768507623466068283950722472) (1495047929051408848665422205970351151499787722604892847160894508010056556899064271592392914863889772159911677742550462503454337339243815) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge21).trans (N3.mul hInt22 hInt23 hInt24 hInt25)
  have hInt27 : (1131261809719 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (4392962664507376335396923954974619766502767273034671810606005174800791485738123487530662157876980359006120176691530308525553779083825645184097761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (4969590893878614802805718511490411229767829720914689421499383832134222311469676355015036603222302491900281831280860618842156382683028129172825210029075939159 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (31750181943 : Int) * (1049432766517869774602331304873055547231274019142050806112300362164326589360027623739771247684174049445490926895947476450156001 : Int) * (4969590893878614802805718511490411229767829720914689421499383832134222311469676355015036603222302491900281831280860618842156382683028129172825210029075939159 : Int) = (33319681273888203904404419401684116142938380007448977856215352988982162476253524985243683199172643471573415189902044606664160802483289943 : Int) * 1131261809719 * 4392962664507376335396923954974619766502767273034671810606005174800791485738123487530662157876980359006120176691530308525553779083825645184097761 := rfl
  have hBridge31 : (q11EdgeS003G033082F03LogY * q11EdgeS003G033082F03LogP6) = N3.frac (33319681273888203904404419401684116142938380007448977856215352988982162476253524985243683199172643471573415189902044606664160802483289943) (4969590893878614802805718511490411229767829720914689421499383832134222311469676355015036603222302491900281831280860618842156382683028129172825210029075939159) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge8).trans (N3.mul hInt27 hInt28 hInt29 hInt30)
  have hInt32 : (1131261809719 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (1131261809719 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1279753282128706962858961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (31750181943 : Int) * (31750181943 : Int) * (1279753282128706962858961 : Int) = (1008074053413603255249 : Int) * 1131261809719 * 1131261809719 := rfl
  have hBridge36 : (q11EdgeS003G033082F03LogY * q11EdgeS003G033082F03LogY) = N3.frac (1008074053413603255249) (1279753282128706962858961) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt32 hInt33 hInt34 hInt35)
  have hBridge37 : (q11EdgeS003G033082F03LogY ^ 2) = (q11EdgeS003G033082F03LogY * q11EdgeS003G033082F03LogY) := pow_two q11EdgeS003G033082F03LogY
  have hBridge38 : (q11EdgeS003G033082F03LogY ^ 2) = N3.frac (1008074053413603255249) (1279753282128706962858961) := hBridge37.trans hBridge36
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1279753282128706962858961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1279753282128706962858961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((1 : Int) * 1279753282128706962858961 - (1008074053413603255249 : Int) * 1) * (1279753282128706962858961 : Int) = (1278745208075293359603712 : Int) * 1 * 1279753282128706962858961 := rfl
  have hBridge43 : ((1 : Rat) - (q11EdgeS003G033082F03LogY ^ 2)) = N3.frac (1278745208075293359603712) (1279753282128706962858961) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge38).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (4969590893878614802805718511490411229767829720914689421499383832134222311469676355015036603222302491900281831280860618842156382683028129172825210029075939159 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (1279753282128706962858961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (4965676299006182421367684343956368750503461108350518299887253805190752907640481262731053003062541426829061994250648621078552409510578570792635673389802979328 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (1278745208075293359603712 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (33319681273888203904404419401684116142938380007448977856215352988982162476253524985243683199172643471573415189902044606664160802483289943 : Int) * 1279753282128706962858961 * (4965676299006182421367684343956368750503461108350518299887253805190752907640481262731053003062541426829061994250648621078552409510578570792635673389802979328 : Int) = (33319681273888203904404419401684116142938380007448977856215352988982162476253524985243683199172643471573415189902044606664160802483289943 : Int) * 4969590893878614802805718511490411229767829720914689421499383832134222311469676355015036603222302491900281831280860618842156382683028129172825210029075939159 * (1278745208075293359603712 : Int) := rfl
  have hBridge49 : ((q11EdgeS003G033082F03LogY * q11EdgeS003G033082F03LogP6) / ((1 : Rat) - (q11EdgeS003G033082F03LogY ^ 2))) = N3.frac (33319681273888203904404419401684116142938380007448977856215352988982162476253524985243683199172643471573415189902044606664160802483289943) (4965676299006182421367684343956368750503461108350518299887253805190752907640481262731053003062541426829061994250648621078552409510578570792635673389802979328) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge31 hBridge43).trans (N3.div hInt44 hInt47 hInt45 hInt46 hInt48)
  have hInt50 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (4965676299006182421367684343956368750503461108350518299887253805190752907640481262731053003062541426829061994250648621078552409510578570792635673389802979328 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (2482838149503091210683842171978184375251730554175259149943626902595376453820240631365526501531270713414530997125324310539276204755289285396317836694901489664 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (2 : Int) * (33319681273888203904404419401684116142938380007448977856215352988982162476253524985243683199172643471573415189902044606664160802483289943 : Int) * (2482838149503091210683842171978184375251730554175259149943626902595376453820240631365526501531270713414530997125324310539276204755289285396317836694901489664 : Int) = (33319681273888203904404419401684116142938380007448977856215352988982162476253524985243683199172643471573415189902044606664160802483289943 : Int) * 1 * 4965676299006182421367684343956368750503461108350518299887253805190752907640481262731053003062541426829061994250648621078552409510578570792635673389802979328 := rfl
  have hBridge54 : ((2 : Rat) * ((q11EdgeS003G033082F03LogY * q11EdgeS003G033082F03LogP6) / ((1 : Rat) - (q11EdgeS003G033082F03LogY ^ 2)))) = N3.frac (33319681273888203904404419401684116142938380007448977856215352988982162476253524985243683199172643471573415189902044606664160802483289943) (2482838149503091210683842171978184375251730554175259149943626902595376453820240631365526501531270713414530997125324310539276204755289285396317836694901489664) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge49).trans (N3.mul hInt50 hInt51 hInt52 hInt53)
  have hInt55 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge56 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt55
  have hBridge57 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge58 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hBridge60 : (q11EdgeS003G033082F03LogK : Rat) = (5 : Rat) := by simp only [q11EdgeS003G033082F03LogK, Int.cast_ofNat]
  have hBridge61 : (q11EdgeS003G033082F03LogK : Rat) = N3.frac (5) (1) := hBridge60.trans hBridge59
  have hInt62 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : (0 : Int) * 1 ≤ (5 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5 rfl
  have hBridge65 : (0 : Rat) ≤ (q11EdgeS003G033082F03LogK : Rat) := by simpa only [hBridge1, hBridge61] using N3.le hInt62 hInt63 hInt64
  have hInt66 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt67 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : ((1163011991663 : Int) * 549755813888 - (581505995831 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := rfl
  have hBridge70 : (q11EdgeS003G033082F03LogUp - q11EdgeS003G033082F03LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt66 hInt67 hInt68 hInt69)
  have hInt71 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt72 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1163011991662 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (581505995831 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (1 : Int) * 549755813888 * (1163011991662 : Int) = (1 : Int) * 1099511627776 * (581505995831 : Int) := rfl
  have hBridge76 : ((q11EdgeS003G033082F03LogUp - q11EdgeS003G033082F03LogDown) / q11EdgeS003G033082F03LogDown) = N3.frac (1) (1163011991662) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge70 hBridge4).trans (N3.div hInt71 hInt74 hInt72 hInt73 hInt75)
  have hInt77 : (1495047929051408848665422205970351151499787722604892847160894508010056556899064271592392914863889772159911677742550462503454337339243815 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt78 : (2482838149503091210683842171978184375251730554175259149943626902595376453820240631365526501531270713414530997125324310539276204755289285396317836694901489664 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (955892687558690116113279236211600984471916263357474772728296357499219934720792643075727703089539224664594433893249859557621338830786374877582367127537073520640 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : ((83942572667425488658050437683747205540970049527015728562512836868763957231813906549625188779671862462724277768507623466068283950722472 : Int) * 2482838149503091210683842171978184375251730554175259149943626902595376453820240631365526501531270713414530997125324310539276204755289285396317836694901489664 - (33319681273888203904404419401684116142938380007448977856215352988982162476253524985243683199172643471573415189902044606664160802483289943 : Int) * 1495047929051408848665422205970351151499787722604892847160894508010056556899064271592392914863889772159911677742550462503454337339243815) * (955892687558690116113279236211600984471916263357474772728296357499219934720792643075727703089539224664594433893249859557621338830786374877582367127537073520640 : Int) = (53670581275991219801396693291489119007936774105935350054357475984019737367206593318203798038375882751562020084767451970363900787296936430372736708104939879977 : Int) * 1495047929051408848665422205970351151499787722604892847160894508010056556899064271592392914863889772159911677742550462503454337339243815 * 2482838149503091210683842171978184375251730554175259149943626902595376453820240631365526501531270713414530997125324310539276204755289285396317836694901489664 := rfl
  have hBridge81 : (((2 : Rat) * (q11EdgeS003G033082F03LogY * q11EdgeS003G033082F03LogH0)) - ((2 : Rat) * ((q11EdgeS003G033082F03LogY * q11EdgeS003G033082F03LogP6) / ((1 : Rat) - (q11EdgeS003G033082F03LogY ^ 2))))) = N3.frac (53670581275991219801396693291489119007936774105935350054357475984019737367206593318203798038375882751562020084767451970363900787296936430372736708104939879977) (955892687558690116113279236211600984471916263357474772728296357499219934720792643075727703089539224664594433893249859557621338830786374877582367127537073520640) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge26 hBridge54).trans (N3.sub hInt77 hInt78 hInt79 hInt80)
  have hInt82 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt83 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (5 : Int) * (693147180559945309417 : Int) * (200000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge86 : ((q11EdgeS003G033082F03LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge57).trans (N3.mul hInt82 hInt83 hInt84 hInt85)
  have hInt87 : (955892687558690116113279236211600984471916263357474772728296357499219934720792643075727703089539224664594433893249859557621338830786374877582367127537073520640 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (18232206107305338213220200275642413796842885272168631987157752180084608740249493466867975293913635724346054723610875311996866966834762094070098249960652800000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : ((53670581275991219801396693291489119007936774105935350054357475984019737367206593318203798038375882751562020084767451970363900787296936430372736708104939879977 : Int) * 200000000000000000000 + (693147180559945309417 : Int) * 955892687558690116113279236211600984471916263357474772728296357499219934720792643075727703089539224664594433893249859557621338830786374877582367127537073520640) * (18232206107305338213220200275642413796842885272168631987157752180084608740249493466867975293913635724346054723610875311996866966834762094070098249960652800000000000000000000 : Int) = (64211696391522694505936607857245705491690277681219769008755368470838332614528425336808845661411492242324183437779489508915500949242356827451713945393908013383076088795990213 : Int) * 955892687558690116113279236211600984471916263357474772728296357499219934720792643075727703089539224664594433893249859557621338830786374877582367127537073520640 * 200000000000000000000 := rfl
  have hBridge91 : ((((2 : Rat) * (q11EdgeS003G033082F03LogY * q11EdgeS003G033082F03LogH0)) - ((2 : Rat) * ((q11EdgeS003G033082F03LogY * q11EdgeS003G033082F03LogP6) / ((1 : Rat) - (q11EdgeS003G033082F03LogY ^ 2))))) + ((q11EdgeS003G033082F03LogK : Rat) * L2.lo)) = N3.frac (64211696391522694505936607857245705491690277681219769008755368470838332614528425336808845661411492242324183437779489508915500949242356827451713945393908013383076088795990213) (18232206107305338213220200275642413796842885272168631987157752180084608740249493466867975293913635724346054723610875311996866966834762094070098249960652800000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge81 hBridge86).trans (N3.add hInt87 hInt88 hInt89 hInt90)
  have hInt92 : (1495047929051408848665422205970351151499787722604892847160894508010056556899064271592392914863889772159911677742550462503454337339243815 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (2482838149503091210683842171978184375251730554175259149943626902595376453820240631365526501531270713414530997125324310539276204755289285396317836694901489664 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (955892687558690116113279236211600984471916263357474772728296357499219934720792643075727703089539224664594433893249859557621338830786374877582367127537073520640 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : ((83942572667425488658050437683747205540970049527015728562512836868763957231813906549625188779671862462724277768507623466068283950722472 : Int) * 2482838149503091210683842171978184375251730554175259149943626902595376453820240631365526501531270713414530997125324310539276204755289285396317836694901489664 + (33319681273888203904404419401684116142938380007448977856215352988982162476253524985243683199172643471573415189902044606664160802483289943 : Int) * 1495047929051408848665422205970351151499787722604892847160894508010056556899064271592392914863889772159911677742550462503454337339243815) * (955892687558690116113279236211600984471916263357474772728296357499219934720792643075727703089539224664594433893249859557621338830786374877582367127537073520640 : Int) = (53670581275991219827052847872383036014328177045232119484420028589755450316492415119720063145091096990199656148130387443475430483521510777504140526017073136087 : Int) * 1495047929051408848665422205970351151499787722604892847160894508010056556899064271592392914863889772159911677742550462503454337339243815 * 2482838149503091210683842171978184375251730554175259149943626902595376453820240631365526501531270713414530997125324310539276204755289285396317836694901489664 := rfl
  have hBridge96 : (((2 : Rat) * (q11EdgeS003G033082F03LogY * q11EdgeS003G033082F03LogH0)) + ((2 : Rat) * ((q11EdgeS003G033082F03LogY * q11EdgeS003G033082F03LogP6) / ((1 : Rat) - (q11EdgeS003G033082F03LogY ^ 2))))) = N3.frac (53670581275991219827052847872383036014328177045232119484420028589755450316492415119720063145091096990199656148130387443475430483521510777504140526017073136087) (955892687558690116113279236211600984471916263357474772728296357499219934720792643075727703089539224664594433893249859557621338830786374877582367127537073520640) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge26 hBridge54).trans (N3.add hInt92 hInt93 hInt94 hInt95)
  have hInt97 : (955892687558690116113279236211600984471916263357474772728296357499219934720792643075727703089539224664594433893249859557621338830786374877582367127537073520640 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1163011991662 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (955892687558690116113279236211600984471916263357474772728296357499219934720792643075727703089539224664594433893249859557621338830786374877582367127537073520640 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : ((53670581275991219827052847872383036014328177045232119484420028589755450316492415119720063145091096990199656148130387443475430483521510777504140526017073136087 : Int) * 1163011991662 + (1 : Int) * 955892687558690116113279236211600984471916263357474772728296357499219934720792643075727703089539224664594433893249859557621338830786374877582367127537073520640) * (955892687558690116113279236211600984471916263357474772728296357499219934720792643075727703089539224664594433893249859557621338830786374877582367127537073520640 : Int) = (53670581276813131118090074023774140221774555815322043275719911432397417466829593097447019205185994834900138562565678571558981887564008142739520217894868238807 : Int) * 955892687558690116113279236211600984471916263357474772728296357499219934720792643075727703089539224664594433893249859557621338830786374877582367127537073520640 * 1163011991662 := rfl
  have hBridge101 : ((((2 : Rat) * (q11EdgeS003G033082F03LogY * q11EdgeS003G033082F03LogH0)) + ((2 : Rat) * ((q11EdgeS003G033082F03LogY * q11EdgeS003G033082F03LogP6) / ((1 : Rat) - (q11EdgeS003G033082F03LogY ^ 2))))) + ((q11EdgeS003G033082F03LogUp - q11EdgeS003G033082F03LogDown) / q11EdgeS003G033082F03LogDown)) = N3.frac (53670581276813131118090074023774140221774555815322043275719911432397417466829593097447019205185994834900138562565678571558981887564008142739520217894868238807) (955892687558690116113279236211600984471916263357474772728296357499219934720792643075727703089539224664594433893249859557621338830786374877582367127537073520640) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge96 hBridge76).trans (N3.add hInt97 hInt98 hInt99 hInt100)
  have hInt102 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (5 : Int) * (693147180559945309418 : Int) * (100000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge106 : ((q11EdgeS003G033082F03LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge58).trans (N3.mul hInt102 hInt103 hInt104 hInt105)
  have hInt107 : (955892687558690116113279236211600984471916263357474772728296357499219934720792643075727703089539224664594433893249859557621338830786374877582367127537073520640 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (18232206107305338213220200275642413796842885272168631987157752180084608740249493466867975293913635724346054723610875311996866966834762094070098249960652800000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : ((53670581276813131118090074023774140221774555815322043275719911432397417466829593097447019205185994834900138562565678571558981887564008142739520217894868238807 : Int) * 100000000000000000000 + (346573590279972654709 : Int) * 955892687558690116113279236211600984471916263357474772728296357499219934720792643075727703089539224664594433893249859557621338830786374877582367127537073520640) * (18232206107305338213220200275642413796842885272168631987157752180084608740249493466867975293913635724346054723610875311996866966834762094070098249960652800000000000000000000 : Int) = (64211696391538371220289651302262155835669239204093546362876042923909260310055778271965464177196977992498071777647003598967496289012355778603655057987441724496393804166887227 : Int) * 955892687558690116113279236211600984471916263357474772728296357499219934720792643075727703089539224664594433893249859557621338830786374877582367127537073520640 * 100000000000000000000 := rfl
  have hBridge111 : (((((2 : Rat) * (q11EdgeS003G033082F03LogY * q11EdgeS003G033082F03LogH0)) + ((2 : Rat) * ((q11EdgeS003G033082F03LogY * q11EdgeS003G033082F03LogP6) / ((1 : Rat) - (q11EdgeS003G033082F03LogY ^ 2))))) + ((q11EdgeS003G033082F03LogUp - q11EdgeS003G033082F03LogDown) / q11EdgeS003G033082F03LogDown)) + ((q11EdgeS003G033082F03LogK : Rat) * L2.hi)) = N3.frac (64211696391538371220289651302262155835669239204093546362876042923909260310055778271965464177196977992498071777647003598967496289012355778603655057987441724496393804166887227) (18232206107305338213220200275642413796842885272168631987157752180084608740249493466867975293913635724346054723610875311996866966834762094070098249960652800000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge101 hBridge106).trans (N3.add hInt107 hInt108 hInt109 hInt110)
  have hInt112 : 0 < (18232206107305338213220200275642413796842885272168631987157752180084608740249493466867975293913635724346054723610875311996866966834762094070098249960652800000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt113 : (3872351289041 : Int) * 18232206107305338213220200275642413796842885272168631987157752180084608740249493466867975293913635724346054723610875311996866966834762094070098249960652800000000000000000000 ≤ (64211696391522694505936607857245705491690277681219769008755368470838332614528425336808845661411492242324183437779489508915500949242356827451713945393908013383076088795990213 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 16404046524213555623932500576609775079514851011466170783460456588597722323262788185897046212706417425646132396606462363954118657151701692522879698990418242142715077394956288 rfl
  have hInt114 : (64211696391522694505936607857245705491690277681219769008755368470838332614528425336808845661411492242324183437779489508915500949242356827451713945393908013383076088795990213 : Int) * 1099511627776 < ((3872351289041 : Int)+1) * 18232206107305338213220200275642413796842885272168631987157752180084608740249493466867975293913635724346054723610875311996866966834762094070098249960652800000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1828159583091782589287699699032638717328034260702461203697295591486886416986705280970929081207218298699922327004412948042748309683060401547218550970234557857284922605043711 rfl
  have hBridge115 : (rdn ((((2 : Rat) * (q11EdgeS003G033082F03LogY * q11EdgeS003G033082F03LogH0)) - ((2 : Rat) * ((q11EdgeS003G033082F03LogY * q11EdgeS003G033082F03LogP6) / ((1 : Rat) - (q11EdgeS003G033082F03LogY ^ 2))))) + ((q11EdgeS003G033082F03LogK : Rat) * L2.lo))) = N3.frac (3872351289041) 1099511627776 := root129_rdn_cert (3872351289041 : Int) hInt112 hBridge91 hInt113 hInt114
  have hInt116 : 0 < (18232206107305338213220200275642413796842885272168631987157752180084608740249493466867975293913635724346054723610875311996866966834762094070098249960652800000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt117 : ((3872351289043 : Int)-1) * 18232206107305338213220200275642413796842885272168631987157752180084608740249493466867975293913635724346054723610875311996866966834762094070098249960652800000000000000000000 < (64211696391538371220289651302262155835669239204093546362876042923909260310055778271965464177196977992498071777647003598967496289012355778603655057987441724496393804166887227 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 15408570133402398380396373106750465995690761754326687827296936900193454049518296510189659327337225320296811008680431559234987921200422608265525207163867861455146517792817151 rfl
  have hInt118 : (64211696391538371220289651302262155835669239204093546362876042923909260310055778271965464177196977992498071777647003598967496289012355778603655057987441724496393804166887227 : Int) * 1099511627776 ≤ (3872351289043 : Int) * 18232206107305338213220200275642413796842885272168631987157752180084608740249493466867975293913635724346054723610875311996866966834762094070098249960652800000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2823635973902939832823827168891947801152123517841944159860815279891154690731196956678315966576410404049243714930443752761879045634339485804573042796784938544853482207182848 rfl
  have hBridge119 : (rup (((((2 : Rat) * (q11EdgeS003G033082F03LogY * q11EdgeS003G033082F03LogH0)) + ((2 : Rat) * ((q11EdgeS003G033082F03LogY * q11EdgeS003G033082F03LogP6) / ((1 : Rat) - (q11EdgeS003G033082F03LogY ^ 2))))) + ((q11EdgeS003G033082F03LogUp - q11EdgeS003G033082F03LogDown) / q11EdgeS003G033082F03LogDown)) + ((q11EdgeS003G033082F03LogK : Rat) * L2.hi))) = N3.frac (3872351289043) 1099511627776 := root129_rup_cert (3872351289043 : Int) hInt116 hBridge111 hInt117 hInt118
  have hBridge120 : q11EdgeS003G033082F03LogPositive.lo = N3.frac (3872351289041) (1099511627776) := rfl
  have hBridge121 : q11EdgeS003G033082F03LogPositive.hi = N3.frac (3872351289043) (1099511627776) := rfl
  have hInt122 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (3872351289041 : Int) * 1099511627776 = (3872351289041 : Int) * 1099511627776 := rfl
  have hBridge125 : (rdn ((((2 : Rat) * (q11EdgeS003G033082F03LogY * q11EdgeS003G033082F03LogH0)) - ((2 : Rat) * ((q11EdgeS003G033082F03LogY * q11EdgeS003G033082F03LogP6) / ((1 : Rat) - (q11EdgeS003G033082F03LogY ^ 2))))) + ((q11EdgeS003G033082F03LogK : Rat) * L2.lo))) = q11EdgeS003G033082F03LogPositive.lo := by simpa only [hBridge115, hBridge120] using N3.eq hInt122 hInt123 hInt124
  have hInt126 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (3872351289043 : Int) * 1099511627776 = (3872351289043 : Int) * 1099511627776 := rfl
  have hBridge129 : (rup (((((2 : Rat) * (q11EdgeS003G033082F03LogY * q11EdgeS003G033082F03LogH0)) + ((2 : Rat) * ((q11EdgeS003G033082F03LogY * q11EdgeS003G033082F03LogP6) / ((1 : Rat) - (q11EdgeS003G033082F03LogY ^ 2))))) + ((q11EdgeS003G033082F03LogUp - q11EdgeS003G033082F03LogDown) / q11EdgeS003G033082F03LogDown)) + ((q11EdgeS003G033082F03LogK : Rat) * L2.hi))) = q11EdgeS003G033082F03LogPositive.hi := by simpa only [hBridge119, hBridge121] using N3.eq hInt126 hInt127 hInt128
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge65, abs_of_nonneg hBridge16]
  exact ⟨hBridge125, hBridge129⟩
def q11EdgeS003G033082F03LogValue : QI := ⟨((3872351289041 : Rat) / 1099511627776), ((3872351289043 : Rat) / 1099511627776)⟩
theorem q11EdgeS003G033082F03LogValue_exact : logI q11EdgeS003G033082F03LogArgument = q11EdgeS003G033082F03LogValue := by
  refine q11LogI082_exact q11EdgeS003G033082F03LogArgument q11EdgeS003G033082F03LogK q11EdgeS003G033082F03LogPositive q11EdgeS003G033082F03LogValue q11EdgeS003G033082F03LogK_exact q11EdgeS003G033082F03LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G033082F03LogArgument = N3.frac (57585821328529873342329462688015708941345721) (1701301249461360788202647913398418025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (1701301249461360788202647913398418025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1701301249461360788202647913398418024999999 rfl
  have hInt7 : (0 : Int) * 1701301249461360788202647913398418025000000 < (57585821328529873342329462688015708941345721 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 57585821328529873342329462688015708941345720 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS003G033082F03LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS003G033082F03LogPositive.lo = N3.frac (3872351289041) (1099511627776) := rfl
  have hBridge10 : q11EdgeS003G033082F03LogPositive.hi = N3.frac (3872351289043) (1099511627776) := rfl
  have hBridge11 : q11EdgeS003G033082F03LogValue.lo = N3.frac (3872351289041) (1099511627776) := rfl
  have hBridge12 : q11EdgeS003G033082F03LogValue.hi = N3.frac (3872351289043) (1099511627776) := rfl
  have hInt13 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3872351289041 : Int) * 1099511627776 = (3872351289041 : Int) * 1099511627776 := rfl
  have hBridge16 : q11EdgeS003G033082F03LogPositive.lo = q11EdgeS003G033082F03LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (3872351289043 : Int) * 1099511627776 = (3872351289043 : Int) * 1099511627776 := rfl
  have hBridge20 : q11EdgeS003G033082F03LogPositive.hi = q11EdgeS003G033082F03LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS003G033082F03AtanMagnitude : Rat := ((7565026095242539511061 : Rat) / 596826194825000000000)
def q11EdgeS003G033082F03AtanReduced : Rat := ((596826194825000000000 : Rat) / 7565026095242539511061)
def q11EdgeS003G033082F03AtanRatio : Rat := ((596826194825000000000 : Rat) / 7565026095242539511061)
def q11EdgeS003G033082F03AtanDown : Rat := ((86743566077 : Rat) / 1099511627776)
def q11EdgeS003G033082F03AtanUp : Rat := ((43371783039 : Rat) / 549755813888)
def q11EdgeS003G033082F03AtanIndex : Nat := 0
theorem q11EdgeS003G033082F03AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS003G033082F03AtanArgument = q11EdgeS003G033082F03AtanMagnitude := by
  have hBridge1 : q11EdgeS003G033082F03AtanArgument = N3.frac (7565026095242539511061) (596826194825000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (596826194825000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 596826194824999999999 rfl
  have hInt5 : (0 : Int) * 596826194825000000000 ≤ (7565026095242539511061 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 7565026095242539511061 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS003G033082F03AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS003G033082F03AtanMagnitude = N3.frac (7565026095242539511061) (596826194825000000000) := rfl
  have hInt8 : (596826194825000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (596826194825000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (7565026095242539511061 : Int) * 596826194825000000000 = (7565026095242539511061 : Int) * 596826194825000000000 := rfl
  have hBridge11 : q11EdgeS003G033082F03AtanArgument = q11EdgeS003G033082F03AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS003G033082F03AtanReduced_exact : q11AtanPArg082 q11EdgeS003G033082F03AtanMagnitude = q11EdgeS003G033082F03AtanReduced := by
  have hBridge1 : q11EdgeS003G033082F03AtanMagnitude = N3.frac (7565026095242539511061) (596826194825000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (596826194825000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 596826194824999999999 rfl
  have hInt5 : (1 : Int) * 596826194825000000000 < (7565026095242539511061 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6968199900417539511060 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS003G033082F03AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (596826194825000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (7565026095242539511061 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (7565026095242539511061 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 596826194825000000000 * (7565026095242539511061 : Int) = (596826194825000000000 : Int) * 1 * (7565026095242539511061 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS003G033082F03AtanMagnitude) = N3.frac (596826194825000000000) (7565026095242539511061) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS003G033082F03AtanReduced = N3.frac (596826194825000000000) (7565026095242539511061) := rfl
  have hInt14 : (7565026095242539511061 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7565026095242539511061 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (596826194825000000000 : Int) * 7565026095242539511061 = (596826194825000000000 : Int) * 7565026095242539511061 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS003G033082F03AtanMagnitude) = q11EdgeS003G033082F03AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS003G033082F03AtanIndex_exact : atIdx q11EdgeS003G033082F03AtanReduced = q11EdgeS003G033082F03AtanIndex := by
  have hBridge1 : q11EdgeS003G033082F03AtanReduced = N3.frac (596826194825000000000) (7565026095242539511061) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (7565026095242539511061 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7565026095242539511060 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (596826194825000000000 : Int) * 8 < (1 : Int) * 7565026095242539511061 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2790416536642539511060 rfl
  have hBridge13 : q11EdgeS003G033082F03AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS003G033082F03AtanIndex]
theorem q11EdgeS003G033082F03AtanRatio_exact : (q11EdgeS003G033082F03AtanReduced - (q11EdgeS003G033082F03AtanIndex : Rat) / 4) / (1 + q11EdgeS003G033082F03AtanReduced * ((q11EdgeS003G033082F03AtanIndex : Rat) / 4)) = q11EdgeS003G033082F03AtanRatio := by
  have hBridge1 : q11EdgeS003G033082F03AtanReduced = N3.frac (596826194825000000000) (7565026095242539511061) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS003G033082F03AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS003G033082F03AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS003G033082F03AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS003G033082F03AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (7565026095242539511061 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7565026095242539511061 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((596826194825000000000 : Int) * 1 - (0 : Int) * 7565026095242539511061) * (7565026095242539511061 : Int) = (596826194825000000000 : Int) * 7565026095242539511061 * 1 := rfl
  have hBridge16 : (q11EdgeS003G033082F03AtanReduced - ((q11EdgeS003G033082F03AtanIndex : Rat) / (4 : Rat))) = N3.frac (596826194825000000000) (7565026095242539511061) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (7565026095242539511061 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (596826194825000000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 7565026095242539511061 * 1 := rfl
  have hBridge22 : (q11EdgeS003G033082F03AtanReduced * ((q11EdgeS003G033082F03AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS003G033082F03AtanReduced * ((q11EdgeS003G033082F03AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (7565026095242539511061 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (7565026095242539511061 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (596826194825000000000 : Int) * 1 * (7565026095242539511061 : Int) = (596826194825000000000 : Int) * 7565026095242539511061 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS003G033082F03AtanReduced - ((q11EdgeS003G033082F03AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS003G033082F03AtanReduced * ((q11EdgeS003G033082F03AtanIndex : Rat) / (4 : Rat))))) = N3.frac (596826194825000000000) (7565026095242539511061) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS003G033082F03AtanRatio = N3.frac (596826194825000000000) (7565026095242539511061) := rfl
  have hInt35 : (7565026095242539511061 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (7565026095242539511061 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (596826194825000000000 : Int) * 7565026095242539511061 = (596826194825000000000 : Int) * 7565026095242539511061 := rfl
  have hBridge38 : ((q11EdgeS003G033082F03AtanReduced - ((q11EdgeS003G033082F03AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS003G033082F03AtanReduced * ((q11EdgeS003G033082F03AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS003G033082F03AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS003G033082F03AtanDown_exact : rdn q11EdgeS003G033082F03AtanRatio = q11EdgeS003G033082F03AtanDown := by
  have hBridge1 : q11EdgeS003G033082F03AtanRatio = N3.frac (596826194825000000000) (7565026095242539511061) := rfl
  have hInt2 : 0 < (7565026095242539511061 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (86743566077 : Int) * 7565026095242539511061 ≤ (596826194825000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4491336040196874122303 rfl
  have hInt4 : (596826194825000000000 : Int) * 1099511627776 < ((86743566077 : Int)+1) * 7565026095242539511061 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3073690055045665388757 rfl
  have hBridge5 : (rdn q11EdgeS003G033082F03AtanRatio) = N3.frac (86743566077) 1099511627776 := root129_rdn_cert (86743566077 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS003G033082F03AtanDown = N3.frac (86743566077) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (86743566077 : Int) * 1099511627776 = (86743566077 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS003G033082F03AtanRatio) = q11EdgeS003G033082F03AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS003G033082F03AtanUp_exact : rup q11EdgeS003G033082F03AtanRatio = q11EdgeS003G033082F03AtanUp := by
  have hBridge1 : q11EdgeS003G033082F03AtanRatio = N3.frac (596826194825000000000) (7565026095242539511061) := rfl
  have hInt2 : 0 < (7565026095242539511061 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((86743566078 : Int)-1) * 7565026095242539511061 < (596826194825000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4491336040196874122302 rfl
  have hInt4 : (596826194825000000000 : Int) * 1099511627776 ≤ (86743566078 : Int) * 7565026095242539511061 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3073690055045665388758 rfl
  have hBridge5 : (rup q11EdgeS003G033082F03AtanRatio) = N3.frac (86743566078) 1099511627776 := root129_rup_cert (86743566078 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS003G033082F03AtanUp = N3.frac (43371783039) (549755813888) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (86743566078 : Int) * 549755813888 = (43371783039 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS003G033082F03AtanRatio) = q11EdgeS003G033082F03AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS003G033082F03AtanH0 : Rat := ((1275571649469345673228755442191843774882082499574436949063689853069493325010549264233955825180140025771159467534671507234379 : Rat) / (495 * 2 ^ 400))
def q11EdgeS003G033082F03AtanH1 : Rat := ((351127524055791759098879186311403807380038066370668730124798397787243588181439211959329342928337229 : Rat) / (495 * 2 ^ 320))
def q11EdgeS003G033082F03AtanH2 : Rat := ((174143960448415653678344050996157289111454927178272005803384781473904068059 : Rat) / (495 * 2 ^ 240))
def q11EdgeS003G033082F03AtanH3 : Rat := ((143991798688640980528590256402796789397768006076399 : Rat) / (693 * 2 ^ 160))
def q11EdgeS003G033082F03AtanH4 : Rat := ((13230463999459127135238575 : Rat) / (99 * 2 ^ 80))
def q11EdgeS003G033082F03AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS003G033082F03AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS003G033082F03AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS003G033082F03AtanP1 : Rat := ((7524446255754865169929 : Rat) / (1 * 2 ^ 80))
def q11EdgeS003G033082F03AtanP2 : Rat := ((56617291455743409827374226756561938045865041 : Rat) / (1 * 2 ^ 160))
def q11EdgeS003G033082F03AtanP3 : Rat := ((426013766705150419652175665844296005641218331866676939370265552089 : Rat) / (1 * 2 ^ 240))
def q11EdgeS003G033082F03AtanP4 : Rat := ((3205517691784595718759468325434489737830637376405298674430585695381864612922517985931681 : Rat) / (1 * 2 ^ 320))
def q11EdgeS003G033082F03AtanP5 : Rat := ((24119745593704579179828109381612599506212470399860805715938249312122684499881292925992408135065532209449620649 : Rat) / (1 * 2 ^ 400))
def q11EdgeS003G033082F03AtanP6 : Rat := ((181487729422310328242244645335411671452697066168835490050143963532566440556344600096240114115232862800815238658375730205771972263921 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS003G033082F03AtanH6_exact : hsum (-q11EdgeS003G033082F03AtanDown ^ 2) 6 0 = q11EdgeS003G033082F03AtanH6 := by
  have hBridge1 : q11EdgeS003G033082F03AtanDown = N3.frac (86743566077) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (86743566077 : Int) * (86743566077 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (7524446255754865169929 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G033082F03AtanDown * q11EdgeS003G033082F03AtanDown) = N3.frac (7524446255754865169929) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G033082F03AtanDown ^ 2) = (q11EdgeS003G033082F03AtanDown * q11EdgeS003G033082F03AtanDown) := pow_two q11EdgeS003G033082F03AtanDown
  have hBridge8 : (q11EdgeS003G033082F03AtanDown ^ 2) = N3.frac (7524446255754865169929) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G033082F03AtanDown ^ 2)) = N3.frac (-7524446255754865169929) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (7524446255754865169929) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G033082F03AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS003G033082F03AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS003G033082F03AtanH5_exact : hsum (-q11EdgeS003G033082F03AtanDown ^ 2) 5 1 = q11EdgeS003G033082F03AtanH5 := by
  have hBridge1 : q11EdgeS003G033082F03AtanDown = N3.frac (86743566077) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (86743566077 : Int) * (86743566077 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (7524446255754865169929 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G033082F03AtanDown * q11EdgeS003G033082F03AtanDown) = N3.frac (7524446255754865169929) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G033082F03AtanDown ^ 2) = (q11EdgeS003G033082F03AtanDown * q11EdgeS003G033082F03AtanDown) := pow_two q11EdgeS003G033082F03AtanDown
  have hBridge8 : (q11EdgeS003G033082F03AtanDown ^ 2) = N3.frac (7524446255754865169929) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G033082F03AtanDown ^ 2)) = N3.frac (-7524446255754865169929) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (7524446255754865169929) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G033082F03AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G033082F03AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-7524446255754865169929 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS003G033082F03AtanDown ^ 2)) * q11EdgeS003G033082F03AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS003G033082F03AtanDown ^ 2)) * q11EdgeS003G033082F03AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS003G033082F03AtanDown ^ 2)) * q11EdgeS003G033082F03AtanH6)) = q11EdgeS003G033082F03AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G033082F03AtanDown ^ 2) 5 0 q11EdgeS003G033082F03AtanH6 q11EdgeS003G033082F03AtanH5 q11EdgeS003G033082F03AtanH6_exact hBridge33
private theorem root158SharedFracBridge_1409348090d4e776 : q11EdgeS003G033082F03AtanH4 = N3.frac (13230463999459127135238575) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS003G033082F03AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G033082F03AtanH4_exact : hsum (-q11EdgeS003G033082F03AtanDown ^ 2) 4 2 = q11EdgeS003G033082F03AtanH4 := by
  have hBridge1 : q11EdgeS003G033082F03AtanDown = N3.frac (86743566077) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (86743566077 : Int) * (86743566077 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (7524446255754865169929 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G033082F03AtanDown * q11EdgeS003G033082F03AtanDown) = N3.frac (7524446255754865169929) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G033082F03AtanDown ^ 2) = (q11EdgeS003G033082F03AtanDown * q11EdgeS003G033082F03AtanDown) := pow_two q11EdgeS003G033082F03AtanDown
  have hBridge8 : (q11EdgeS003G033082F03AtanDown ^ 2) = N3.frac (7524446255754865169929) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G033082F03AtanDown ^ 2)) = N3.frac (-7524446255754865169929) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (7524446255754865169929) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G033082F03AtanH4 = N3.frac (13230463999459127135238575) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_1409348090d4e776
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G033082F03AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-7524446255754865169929 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-7524446255754865169929 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS003G033082F03AtanDown ^ 2)) * q11EdgeS003G033082F03AtanH5) = N3.frac (-7524446255754865169929) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-7524446255754865169929 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13230463999459127135238575 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS003G033082F03AtanDown ^ 2)) * q11EdgeS003G033082F03AtanH5)) = N3.frac (13230463999459127135238575) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (13230463999459127135238575 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13230463999459127135238575 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS003G033082F03AtanDown ^ 2)) * q11EdgeS003G033082F03AtanH5)) = q11EdgeS003G033082F03AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G033082F03AtanDown ^ 2) 4 1 q11EdgeS003G033082F03AtanH5 q11EdgeS003G033082F03AtanH4 q11EdgeS003G033082F03AtanH5_exact hBridge33
private theorem root158SharedFracBridge_b6103d21901edc01 : q11EdgeS003G033082F03AtanH3 = N3.frac (143991798688640980528590256402796789397768006076399) (((693 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS003G033082F03AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G033082F03AtanH3_exact : hsum (-q11EdgeS003G033082F03AtanDown ^ 2) 3 3 = q11EdgeS003G033082F03AtanH3 := by
  have hBridge1 : q11EdgeS003G033082F03AtanDown = N3.frac (86743566077) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (86743566077 : Int) * (86743566077 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (7524446255754865169929 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G033082F03AtanDown * q11EdgeS003G033082F03AtanDown) = N3.frac (7524446255754865169929) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G033082F03AtanDown ^ 2) = (q11EdgeS003G033082F03AtanDown * q11EdgeS003G033082F03AtanDown) := pow_two q11EdgeS003G033082F03AtanDown
  have hBridge8 : (q11EdgeS003G033082F03AtanDown ^ 2) = N3.frac (7524446255754865169929) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G033082F03AtanDown ^ 2)) = N3.frac (-7524446255754865169929) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (7524446255754865169929) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G033082F03AtanH3 = N3.frac (143991798688640980528590256402796789397768006076399) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_b6103d21901edc01
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G033082F03AtanH4 = N3.frac (13230463999459127135238575) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_1409348090d4e776
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-7524446255754865169929 : Int) * (13230463999459127135238575 : Int) * (((99 * 2 ^ 160 : Nat) : Int) : Int) = (-99551915302629767653506005159318506881330811175 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G033082F03AtanDown ^ 2)) * q11EdgeS003G033082F03AtanH4) = N3.frac (-99551915302629767653506005159318506881330811175) (((99 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 160 : Nat) : Int) + (-99551915302629767653506005159318506881330811175 : Int) * 7) * (((693 * 2 ^ 160 : Nat) : Int) : Int) = (143991798688640980528590256402796789397768006076399 : Int) * 7 * ((99 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS003G033082F03AtanDown ^ 2)) * q11EdgeS003G033082F03AtanH4)) = N3.frac (143991798688640980528590256402796789397768006076399) (((693 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (143991798688640980528590256402796789397768006076399 : Int) * ((693 * 2 ^ 160 : Nat) : Int) = (143991798688640980528590256402796789397768006076399 : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS003G033082F03AtanDown ^ 2)) * q11EdgeS003G033082F03AtanH4)) = q11EdgeS003G033082F03AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G033082F03AtanDown ^ 2) 3 2 q11EdgeS003G033082F03AtanH4 q11EdgeS003G033082F03AtanH3 q11EdgeS003G033082F03AtanH4_exact hBridge33
private theorem root158SharedFracBridge_7ef2250f30a34d26 : q11EdgeS003G033082F03AtanH2 = N3.frac (174143960448415653678344050996157289111454927178272005803384781473904068059) (((495 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS003G033082F03AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G033082F03AtanH2_exact : hsum (-q11EdgeS003G033082F03AtanDown ^ 2) 2 4 = q11EdgeS003G033082F03AtanH2 := by
  have hBridge1 : q11EdgeS003G033082F03AtanDown = N3.frac (86743566077) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (86743566077 : Int) * (86743566077 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (7524446255754865169929 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G033082F03AtanDown * q11EdgeS003G033082F03AtanDown) = N3.frac (7524446255754865169929) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G033082F03AtanDown ^ 2) = (q11EdgeS003G033082F03AtanDown * q11EdgeS003G033082F03AtanDown) := pow_two q11EdgeS003G033082F03AtanDown
  have hBridge8 : (q11EdgeS003G033082F03AtanDown ^ 2) = N3.frac (7524446255754865169929) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G033082F03AtanDown ^ 2)) = N3.frac (-7524446255754865169929) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (7524446255754865169929) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G033082F03AtanH2 = N3.frac (174143960448415653678344050996157289111454927178272005803384781473904068059) (((495 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_7ef2250f30a34d26
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G033082F03AtanH3 = N3.frac (143991798688640980528590256402796789397768006076399) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_b6103d21901edc01
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((99 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-7524446255754865169929 : Int) * (143991798688640980528590256402796789397768006076399 : Int) * (((99 * 2 ^ 240 : Nat) : Int) : Int) = (-154779792928878990080480315478328791093195722482854210130846490813057953 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G033082F03AtanDown ^ 2)) * q11EdgeS003G033082F03AtanH3) = N3.frac (-154779792928878990080480315478328791093195722482854210130846490813057953) (((99 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((495 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 240 : Nat) : Int) + (-154779792928878990080480315478328791093195722482854210130846490813057953 : Int) * 5) * (((495 * 2 ^ 240 : Nat) : Int) : Int) = (174143960448415653678344050996157289111454927178272005803384781473904068059 : Int) * 5 * ((99 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS003G033082F03AtanDown ^ 2)) * q11EdgeS003G033082F03AtanH3)) = N3.frac (174143960448415653678344050996157289111454927178272005803384781473904068059) (((495 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((495 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt31 : (((495 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt32 : (174143960448415653678344050996157289111454927178272005803384781473904068059 : Int) * ((495 * 2 ^ 240 : Nat) : Int) = (174143960448415653678344050996157289111454927178272005803384781473904068059 : Int) * ((495 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS003G033082F03AtanDown ^ 2)) * q11EdgeS003G033082F03AtanH3)) = q11EdgeS003G033082F03AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G033082F03AtanDown ^ 2) 2 3 q11EdgeS003G033082F03AtanH3 q11EdgeS003G033082F03AtanH2 q11EdgeS003G033082F03AtanH3_exact hBridge33
private theorem root158SharedFracBridge_528cb7f79feae79b : q11EdgeS003G033082F03AtanH1 = N3.frac (351127524055791759098879186311403807380038066370668730124798397787243588181439211959329342928337229) (((495 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS003G033082F03AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G033082F03AtanH1_exact : hsum (-q11EdgeS003G033082F03AtanDown ^ 2) 1 5 = q11EdgeS003G033082F03AtanH1 := by
  have hBridge1 : q11EdgeS003G033082F03AtanDown = N3.frac (86743566077) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (86743566077 : Int) * (86743566077 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (7524446255754865169929 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G033082F03AtanDown * q11EdgeS003G033082F03AtanDown) = N3.frac (7524446255754865169929) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G033082F03AtanDown ^ 2) = (q11EdgeS003G033082F03AtanDown * q11EdgeS003G033082F03AtanDown) := pow_two q11EdgeS003G033082F03AtanDown
  have hBridge8 : (q11EdgeS003G033082F03AtanDown ^ 2) = N3.frac (7524446255754865169929) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G033082F03AtanDown ^ 2)) = N3.frac (-7524446255754865169929) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (7524446255754865169929) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G033082F03AtanH1 = N3.frac (351127524055791759098879186311403807380038066370668730124798397787243588181439211959329342928337229) (((495 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_528cb7f79feae79b
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G033082F03AtanH2 = N3.frac (174143960448415653678344050996157289111454927178272005803384781473904068059) (((495 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_7ef2250f30a34d26
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((495 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt22 : (((495 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt23 : (-7524446255754865169929 : Int) * (174143960448415653678344050996157289111454927178272005803384781473904068059 : Int) * (((495 * 2 ^ 320 : Nat) : Int) : Int) = (-1310336871158404496299395206572291529408179818178976916463467503422666572366478794459401416197811 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((495 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G033082F03AtanDown ^ 2)) * q11EdgeS003G033082F03AtanH2) = N3.frac (-1310336871158404496299395206572291529408179818178976916463467503422666572366478794459401416197811) (((495 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((495 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt27 : (((495 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt28 : ((1 : Int) * ((495 * 2 ^ 320 : Nat) : Int) + (-1310336871158404496299395206572291529408179818178976916463467503422666572366478794459401416197811 : Int) * 3) * (((495 * 2 ^ 320 : Nat) : Int) : Int) = (351127524055791759098879186311403807380038066370668730124798397787243588181439211959329342928337229 : Int) * 3 * ((495 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS003G033082F03AtanDown ^ 2)) * q11EdgeS003G033082F03AtanH2)) = N3.frac (351127524055791759098879186311403807380038066370668730124798397787243588181439211959329342928337229) (((495 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((495 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt31 : (((495 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt32 : (351127524055791759098879186311403807380038066370668730124798397787243588181439211959329342928337229 : Int) * ((495 * 2 ^ 320 : Nat) : Int) = (351127524055791759098879186311403807380038066370668730124798397787243588181439211959329342928337229 : Int) * ((495 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS003G033082F03AtanDown ^ 2)) * q11EdgeS003G033082F03AtanH2)) = q11EdgeS003G033082F03AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G033082F03AtanDown ^ 2) 1 4 q11EdgeS003G033082F03AtanH2 q11EdgeS003G033082F03AtanH1 q11EdgeS003G033082F03AtanH2_exact hBridge33
private theorem root158SharedFracBridge_9d667ee2c9f367b5 : q11EdgeS003G033082F03AtanH0 = N3.frac (1275571649469345673228755442191843774882082499574436949063689853069493325010549264233955825180140025771159467534671507234379) (((495 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS003G033082F03AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G033082F03AtanH0_exact : hsum (-q11EdgeS003G033082F03AtanDown ^ 2) 0 6 = q11EdgeS003G033082F03AtanH0 := by
  have hBridge1 : q11EdgeS003G033082F03AtanDown = N3.frac (86743566077) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (86743566077 : Int) * (86743566077 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (7524446255754865169929 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G033082F03AtanDown * q11EdgeS003G033082F03AtanDown) = N3.frac (7524446255754865169929) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G033082F03AtanDown ^ 2) = (q11EdgeS003G033082F03AtanDown * q11EdgeS003G033082F03AtanDown) := pow_two q11EdgeS003G033082F03AtanDown
  have hBridge8 : (q11EdgeS003G033082F03AtanDown ^ 2) = N3.frac (7524446255754865169929) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G033082F03AtanDown ^ 2)) = N3.frac (-7524446255754865169929) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (7524446255754865169929) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G033082F03AtanH0 = N3.frac (1275571649469345673228755442191843774882082499574436949063689853069493325010549264233955825180140025771159467534671507234379) (((495 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_9d667ee2c9f367b5
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G033082F03AtanH1 = N3.frac (351127524055791759098879186311403807380038066370668730124798397787243588181439211959329342928337229) (((495 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_528cb7f79feae79b
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((495 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt22 : (((495 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt23 : (-7524446255754865169929 : Int) * (351127524055791759098879186311403807380038066370668730124798397787243588181439211959329342928337229 : Int) * (((495 * 2 ^ 400 : Nat) : Int) : Int) = (-2642040183674078650924547949647102911121867876028689787486528418127247887787127107718624693528200789612602591838501986741 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((495 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G033082F03AtanDown ^ 2)) * q11EdgeS003G033082F03AtanH1) = N3.frac (-2642040183674078650924547949647102911121867876028689787486528418127247887787127107718624693528200789612602591838501986741) (((495 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((495 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt27 : (((495 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt28 : ((1 : Int) * ((495 * 2 ^ 400 : Nat) : Int) + (-2642040183674078650924547949647102911121867876028689787486528418127247887787127107718624693528200789612602591838501986741 : Int) * 1) * (((495 * 2 ^ 400 : Nat) : Int) : Int) = (1275571649469345673228755442191843774882082499574436949063689853069493325010549264233955825180140025771159467534671507234379 : Int) * 1 * ((495 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS003G033082F03AtanDown ^ 2)) * q11EdgeS003G033082F03AtanH1)) = N3.frac (1275571649469345673228755442191843774882082499574436949063689853069493325010549264233955825180140025771159467534671507234379) (((495 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((495 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt31 : (((495 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt32 : (1275571649469345673228755442191843774882082499574436949063689853069493325010549264233955825180140025771159467534671507234379 : Int) * ((495 * 2 ^ 400 : Nat) : Int) = (1275571649469345673228755442191843774882082499574436949063689853069493325010549264233955825180140025771159467534671507234379 : Int) * ((495 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS003G033082F03AtanDown ^ 2)) * q11EdgeS003G033082F03AtanH1)) = q11EdgeS003G033082F03AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G033082F03AtanDown ^ 2) 0 5 q11EdgeS003G033082F03AtanH1 q11EdgeS003G033082F03AtanH0 q11EdgeS003G033082F03AtanH1_exact hBridge33
theorem q11EdgeS003G033082F03AtanP0_exact : (q11EdgeS003G033082F03AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS003G033082F03AtanP0 := by
  have hBridge1 : q11EdgeS003G033082F03AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS003G033082F03AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_07a62ed71e510190 : q11EdgeS003G033082F03AtanP1 = N3.frac (7524446255754865169929) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS003G033082F03AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G033082F03AtanP1_exact : (q11EdgeS003G033082F03AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS003G033082F03AtanP1 := by
  have hBridge1 : q11EdgeS003G033082F03AtanP1 = N3.frac (7524446255754865169929) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_07a62ed71e510190
  have hBridge2 : q11EdgeS003G033082F03AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS003G033082F03AtanDown = N3.frac (86743566077) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (86743566077 : Int) * (86743566077 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (7524446255754865169929 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G033082F03AtanDown * q11EdgeS003G033082F03AtanDown) = N3.frac (7524446255754865169929) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G033082F03AtanDown ^ 2) = (q11EdgeS003G033082F03AtanDown * q11EdgeS003G033082F03AtanDown) := pow_two q11EdgeS003G033082F03AtanDown
  have hBridge10 : (q11EdgeS003G033082F03AtanDown ^ 2) = N3.frac (7524446255754865169929) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (7524446255754865169929 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (7524446255754865169929 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G033082F03AtanP0 * (q11EdgeS003G033082F03AtanDown ^ 2)) = N3.frac (7524446255754865169929) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (7524446255754865169929 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (7524446255754865169929 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G033082F03AtanP0 * (q11EdgeS003G033082F03AtanDown ^ 2)) = q11EdgeS003G033082F03AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G033082F03AtanDown ^ 2) 0 q11EdgeS003G033082F03AtanP0 q11EdgeS003G033082F03AtanP1 q11EdgeS003G033082F03AtanP0_exact hBridge19
private theorem root158SharedFracBridge_9e8d83914ebf59a0 : q11EdgeS003G033082F03AtanP2 = N3.frac (56617291455743409827374226756561938045865041) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS003G033082F03AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G033082F03AtanP2_exact : (q11EdgeS003G033082F03AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS003G033082F03AtanP2 := by
  have hBridge1 : q11EdgeS003G033082F03AtanP2 = N3.frac (56617291455743409827374226756561938045865041) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_9e8d83914ebf59a0
  have hBridge2 : q11EdgeS003G033082F03AtanP1 = N3.frac (7524446255754865169929) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_07a62ed71e510190
  have hBridge3 : q11EdgeS003G033082F03AtanDown = N3.frac (86743566077) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (86743566077 : Int) * (86743566077 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (7524446255754865169929 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G033082F03AtanDown * q11EdgeS003G033082F03AtanDown) = N3.frac (7524446255754865169929) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G033082F03AtanDown ^ 2) = (q11EdgeS003G033082F03AtanDown * q11EdgeS003G033082F03AtanDown) := pow_two q11EdgeS003G033082F03AtanDown
  have hBridge10 : (q11EdgeS003G033082F03AtanDown ^ 2) = N3.frac (7524446255754865169929) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (7524446255754865169929 : Int) * (7524446255754865169929 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (56617291455743409827374226756561938045865041 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G033082F03AtanP1 * (q11EdgeS003G033082F03AtanDown ^ 2)) = N3.frac (56617291455743409827374226756561938045865041) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (56617291455743409827374226756561938045865041 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (56617291455743409827374226756561938045865041 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G033082F03AtanP1 * (q11EdgeS003G033082F03AtanDown ^ 2)) = q11EdgeS003G033082F03AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G033082F03AtanDown ^ 2) 1 q11EdgeS003G033082F03AtanP1 q11EdgeS003G033082F03AtanP2 q11EdgeS003G033082F03AtanP1_exact hBridge19
private theorem root158SharedFracBridge_e90b2f34ed32fb12 : q11EdgeS003G033082F03AtanP3 = N3.frac (426013766705150419652175665844296005641218331866676939370265552089) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS003G033082F03AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G033082F03AtanP3_exact : (q11EdgeS003G033082F03AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS003G033082F03AtanP3 := by
  have hBridge1 : q11EdgeS003G033082F03AtanP3 = N3.frac (426013766705150419652175665844296005641218331866676939370265552089) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_e90b2f34ed32fb12
  have hBridge2 : q11EdgeS003G033082F03AtanP2 = N3.frac (56617291455743409827374226756561938045865041) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_9e8d83914ebf59a0
  have hBridge3 : q11EdgeS003G033082F03AtanDown = N3.frac (86743566077) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (86743566077 : Int) * (86743566077 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (7524446255754865169929 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G033082F03AtanDown * q11EdgeS003G033082F03AtanDown) = N3.frac (7524446255754865169929) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G033082F03AtanDown ^ 2) = (q11EdgeS003G033082F03AtanDown * q11EdgeS003G033082F03AtanDown) := pow_two q11EdgeS003G033082F03AtanDown
  have hBridge10 : (q11EdgeS003G033082F03AtanDown ^ 2) = N3.frac (7524446255754865169929) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (56617291455743409827374226756561938045865041 : Int) * (7524446255754865169929 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (426013766705150419652175665844296005641218331866676939370265552089 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G033082F03AtanP2 * (q11EdgeS003G033082F03AtanDown ^ 2)) = N3.frac (426013766705150419652175665844296005641218331866676939370265552089) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (426013766705150419652175665844296005641218331866676939370265552089 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (426013766705150419652175665844296005641218331866676939370265552089 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G033082F03AtanP2 * (q11EdgeS003G033082F03AtanDown ^ 2)) = q11EdgeS003G033082F03AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G033082F03AtanDown ^ 2) 2 q11EdgeS003G033082F03AtanP2 q11EdgeS003G033082F03AtanP3 q11EdgeS003G033082F03AtanP2_exact hBridge19
private theorem root158SharedFracBridge_f51413d77dcc124b : q11EdgeS003G033082F03AtanP4 = N3.frac (3205517691784595718759468325434489737830637376405298674430585695381864612922517985931681) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS003G033082F03AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G033082F03AtanP4_exact : (q11EdgeS003G033082F03AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS003G033082F03AtanP4 := by
  have hBridge1 : q11EdgeS003G033082F03AtanP4 = N3.frac (3205517691784595718759468325434489737830637376405298674430585695381864612922517985931681) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_f51413d77dcc124b
  have hBridge2 : q11EdgeS003G033082F03AtanP3 = N3.frac (426013766705150419652175665844296005641218331866676939370265552089) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_e90b2f34ed32fb12
  have hBridge3 : q11EdgeS003G033082F03AtanDown = N3.frac (86743566077) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (86743566077 : Int) * (86743566077 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (7524446255754865169929 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G033082F03AtanDown * q11EdgeS003G033082F03AtanDown) = N3.frac (7524446255754865169929) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G033082F03AtanDown ^ 2) = (q11EdgeS003G033082F03AtanDown * q11EdgeS003G033082F03AtanDown) := pow_two q11EdgeS003G033082F03AtanDown
  have hBridge10 : (q11EdgeS003G033082F03AtanDown ^ 2) = N3.frac (7524446255754865169929) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (426013766705150419652175665844296005641218331866676939370265552089 : Int) * (7524446255754865169929 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (3205517691784595718759468325434489737830637376405298674430585695381864612922517985931681 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G033082F03AtanP3 * (q11EdgeS003G033082F03AtanDown ^ 2)) = N3.frac (3205517691784595718759468325434489737830637376405298674430585695381864612922517985931681) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (3205517691784595718759468325434489737830637376405298674430585695381864612922517985931681 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (3205517691784595718759468325434489737830637376405298674430585695381864612922517985931681 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G033082F03AtanP3 * (q11EdgeS003G033082F03AtanDown ^ 2)) = q11EdgeS003G033082F03AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G033082F03AtanDown ^ 2) 3 q11EdgeS003G033082F03AtanP3 q11EdgeS003G033082F03AtanP4 q11EdgeS003G033082F03AtanP3_exact hBridge19
private theorem root158SharedFracBridge_8d495990bf543d26 : q11EdgeS003G033082F03AtanP5 = N3.frac (24119745593704579179828109381612599506212470399860805715938249312122684499881292925992408135065532209449620649) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS003G033082F03AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G033082F03AtanP5_exact : (q11EdgeS003G033082F03AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS003G033082F03AtanP5 := by
  have hBridge1 : q11EdgeS003G033082F03AtanP5 = N3.frac (24119745593704579179828109381612599506212470399860805715938249312122684499881292925992408135065532209449620649) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_8d495990bf543d26
  have hBridge2 : q11EdgeS003G033082F03AtanP4 = N3.frac (3205517691784595718759468325434489737830637376405298674430585695381864612922517985931681) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_f51413d77dcc124b
  have hBridge3 : q11EdgeS003G033082F03AtanDown = N3.frac (86743566077) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (86743566077 : Int) * (86743566077 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (7524446255754865169929 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G033082F03AtanDown * q11EdgeS003G033082F03AtanDown) = N3.frac (7524446255754865169929) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G033082F03AtanDown ^ 2) = (q11EdgeS003G033082F03AtanDown * q11EdgeS003G033082F03AtanDown) := pow_two q11EdgeS003G033082F03AtanDown
  have hBridge10 : (q11EdgeS003G033082F03AtanDown ^ 2) = N3.frac (7524446255754865169929) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (3205517691784595718759468325434489737830637376405298674430585695381864612922517985931681 : Int) * (7524446255754865169929 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (24119745593704579179828109381612599506212470399860805715938249312122684499881292925992408135065532209449620649 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G033082F03AtanP4 * (q11EdgeS003G033082F03AtanDown ^ 2)) = N3.frac (24119745593704579179828109381612599506212470399860805715938249312122684499881292925992408135065532209449620649) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (24119745593704579179828109381612599506212470399860805715938249312122684499881292925992408135065532209449620649 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (24119745593704579179828109381612599506212470399860805715938249312122684499881292925992408135065532209449620649 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G033082F03AtanP4 * (q11EdgeS003G033082F03AtanDown ^ 2)) = q11EdgeS003G033082F03AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G033082F03AtanDown ^ 2) 4 q11EdgeS003G033082F03AtanP4 q11EdgeS003G033082F03AtanP5 q11EdgeS003G033082F03AtanP4_exact hBridge19
private theorem root158SharedFracBridge_d5e34f6a520a7d48 : q11EdgeS003G033082F03AtanP6 = N3.frac (181487729422310328242244645335411671452697066168835490050143963532566440556344600096240114115232862800815238658375730205771972263921) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS003G033082F03AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G033082F03AtanP6_exact : (q11EdgeS003G033082F03AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS003G033082F03AtanP6 := by
  have hBridge1 : q11EdgeS003G033082F03AtanP6 = N3.frac (181487729422310328242244645335411671452697066168835490050143963532566440556344600096240114115232862800815238658375730205771972263921) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_d5e34f6a520a7d48
  have hBridge2 : q11EdgeS003G033082F03AtanP5 = N3.frac (24119745593704579179828109381612599506212470399860805715938249312122684499881292925992408135065532209449620649) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_8d495990bf543d26
  have hBridge3 : q11EdgeS003G033082F03AtanDown = N3.frac (86743566077) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (86743566077 : Int) * (86743566077 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (7524446255754865169929 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G033082F03AtanDown * q11EdgeS003G033082F03AtanDown) = N3.frac (7524446255754865169929) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G033082F03AtanDown ^ 2) = (q11EdgeS003G033082F03AtanDown * q11EdgeS003G033082F03AtanDown) := pow_two q11EdgeS003G033082F03AtanDown
  have hBridge10 : (q11EdgeS003G033082F03AtanDown ^ 2) = N3.frac (7524446255754865169929) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (24119745593704579179828109381612599506212470399860805715938249312122684499881292925992408135065532209449620649 : Int) * (7524446255754865169929 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (181487729422310328242244645335411671452697066168835490050143963532566440556344600096240114115232862800815238658375730205771972263921 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G033082F03AtanP5 * (q11EdgeS003G033082F03AtanDown ^ 2)) = N3.frac (181487729422310328242244645335411671452697066168835490050143963532566440556344600096240114115232862800815238658375730205771972263921) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (181487729422310328242244645335411671452697066168835490050143963532566440556344600096240114115232862800815238658375730205771972263921 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (181487729422310328242244645335411671452697066168835490050143963532566440556344600096240114115232862800815238658375730205771972263921 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G033082F03AtanP5 * (q11EdgeS003G033082F03AtanDown ^ 2)) = q11EdgeS003G033082F03AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G033082F03AtanDown ^ 2) 5 q11EdgeS003G033082F03AtanP5 q11EdgeS003G033082F03AtanP6 q11EdgeS003G033082F03AtanP5_exact hBridge19
def q11EdgeS003G033082F03AtanSeries : QI := ⟨((1738942155767436321337530326737983082189599932564697310178821529818951453068108410253222657260293216495799734886863235026061171170028938112212247618072052641789 : Rat) / (6435 * 2 ^ 520)), ((1738942155787540358722734552531189582263897854937218686728984308793073742368852286749351863076522816310462338316281059675852013814943917366532509076139171762179 : Rat) / (6435 * 2 ^ 520))⟩
def q11EdgeS003G033082F03AtanShifted : QI := ⟨((1738942155767436321337530326737983082189599932564697310178821529818951453068108410253222657260293216495799734886863235026061171170028938112212247618072052641789 : Rat) / (6435 * 2 ^ 520)), ((1738942155787540358722734552531189582263897854937218686728984308793073742368852286749351863076522816310462338316281059675852013814943917366532509076139171762179 : Rat) / (6435 * 2 ^ 520))⟩
def q11EdgeS003G033082F03AtanPositive : QI := ⟨((628585824236486047410622225220837057516602337533281346502398088313999573446224243146655907932330297962057113720379640430755726954853692722784491633086905436833886914745187401 : Rat) / (122737884521484375 * 2 ^ 520)), ((628585824236869501494935458751845924472627828322270285595663332213634463336406305436767003966936075541425405225212079372768286789418386699339218451934801261795068263166919607 : Rat) / (122737884521484375 * 2 ^ 520))⟩
def q11EdgeS003G033082F03AtanValue : QI := ⟨((12816754353 : Rat) / 8589934592), ((820272278593 : Rat) / 549755813888)⟩
private theorem root158SharedFracBridge_00195facc24cf945 : q11EdgeS003G033082F03AtanSeries.lo = N3.frac (1738942155767436321337530326737983082189599932564697310178821529818951453068108410253222657260293216495799734886863235026061171170028938112212247618072052641789) (((6435 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G033082F03AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_87d84c7abe7811ab : q11EdgeS003G033082F03AtanSeries.hi = N3.frac (1738942155787540358722734552531189582263897854937218686728984308793073742368852286749351863076522816310462338316281059675852013814943917366532509076139171762179) (((6435 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G033082F03AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G033082F03AtanSeries_exact : atser q11EdgeS003G033082F03AtanRatio = q11EdgeS003G033082F03AtanSeries := by
  refine q11Atser082_exact q11EdgeS003G033082F03AtanRatio q11EdgeS003G033082F03AtanDown q11EdgeS003G033082F03AtanUp q11EdgeS003G033082F03AtanH0 q11EdgeS003G033082F03AtanP6 q11EdgeS003G033082F03AtanSeries
    q11EdgeS003G033082F03AtanDown_exact q11EdgeS003G033082F03AtanUp_exact q11EdgeS003G033082F03AtanH0_exact q11EdgeS003G033082F03AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G033082F03AtanDown = N3.frac (86743566077) (1099511627776) := rfl
  have hBridge5 : q11EdgeS003G033082F03AtanUp = N3.frac (43371783039) (549755813888) := rfl
  have hBridge6 : q11EdgeS003G033082F03AtanH0 = N3.frac (1275571649469345673228755442191843774882082499574436949063689853069493325010549264233955825180140025771159467534671507234379) (((495 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_9d667ee2c9f367b5
  have hBridge7 : q11EdgeS003G033082F03AtanP6 = N3.frac (181487729422310328242244645335411671452697066168835490050143963532566440556344600096240114115232862800815238658375730205771972263921) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_d5e34f6a520a7d48
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt10 : (0 : Int) * 1099511627776 ≤ (86743566077 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 86743566077 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS003G033082F03AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((495 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt14 : (((495 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt15 : (86743566077 : Int) * (1275571649469345673228755442191843774882082499574436949063689853069493325010549264233955825180140025771159467534671507234379 : Int) * (((495 * 2 ^ 440 : Nat) : Int) : Int) = (110647633661692068391672597636241554196945036185200495871176464051168015510963016824141879908612536753593054152997914176274538312561183 : Int) * 1099511627776 * ((495 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS003G033082F03AtanDown * q11EdgeS003G033082F03AtanH0) = N3.frac (110647633661692068391672597636241554196945036185200495871176464051168015510963016824141879908612536753593054152997914176274538312561183) (((495 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (86743566077 : Int) * (181487729422310328242244645335411671452697066168835490050143963532566440556344600096240114115232862800815238658375730205771972263921 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (15742892849308872995880707655451712150654042539080422569307338944049855377791970460030344898012722226604391944031339982597505882870042546607917 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS003G033082F03AtanDown * q11EdgeS003G033082F03AtanP6) = N3.frac (15742892849308872995880707655451712150654042539080422569307338944049855377791970460030344898012722226604391944031339982597505882870042546607917) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (15742892849308872995880707655451712150654042539080422569307338944049855377791970460030344898012722226604391944031339982597505882870042546607917 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (15742892849308872995880707655451712150654042539080422569307338944049855377791970460030344898012722226604391944031339982597505882870042546607917 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS003G033082F03AtanDown * q11EdgeS003G033082F03AtanP6) / (13 : Rat)) = N3.frac (15742892849308872995880707655451712150654042539080422569307338944049855377791970460030344898012722226604391944031339982597505882870042546607917) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((495 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt30 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt32 : ((110647633661692068391672597636241554196945036185200495871176464051168015510963016824141879908612536753593054152997914176274538312561183 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (15742892849308872995880707655451712150654042539080422569307338944049855377791970460030344898012722226604391944031339982597505882870042546607917 : Int) * ((495 * 2 ^ 440 : Nat) : Int)) * (((6435 * 2 ^ 520 : Nat) : Int) : Int) = (1738942155767436321337530326737983082189599932564697310178821529818951453068108410253222657260293216495799734886863235026061171170028938112212247618072052641789 : Int) * ((495 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS003G033082F03AtanDown * q11EdgeS003G033082F03AtanH0) - ((q11EdgeS003G033082F03AtanDown * q11EdgeS003G033082F03AtanP6) / (13 : Rat))) = N3.frac (1738942155767436321337530326737983082189599932564697310178821529818951453068108410253222657260293216495799734886863235026061171170028938112212247618072052641789) (((6435 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((495 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt35 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt37 : ((110647633661692068391672597636241554196945036185200495871176464051168015510963016824141879908612536753593054152997914176274538312561183 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (15742892849308872995880707655451712150654042539080422569307338944049855377791970460030344898012722226604391944031339982597505882870042546607917 : Int) * ((495 * 2 ^ 440 : Nat) : Int)) * (((6435 * 2 ^ 520 : Nat) : Int) : Int) = (1738942155767451906801451142522249004090178829759726457680935219437295067333663019610046671311048646537248767481867573374085762196611709643036288960193194479619 : Int) * ((495 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS003G033082F03AtanDown * q11EdgeS003G033082F03AtanH0) + ((q11EdgeS003G033082F03AtanDown * q11EdgeS003G033082F03AtanP6) / (13 : Rat))) = N3.frac (1738942155767451906801451142522249004090178829759726457680935219437295067333663019610046671311048646537248767481867573374085762196611709643036288960193194479619) (((6435 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((43371783039 : Int) * 1099511627776 - (86743566077 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := rfl
  have hBridge43 : (q11EdgeS003G033082F03AtanUp - q11EdgeS003G033082F03AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt47 : ((1738942155767451906801451142522249004090178829759726457680935219437295067333663019610046671311048646537248767481867573374085762196611709643036288960193194479619 : Int) * 1099511627776 + (1 : Int) * ((6435 * 2 ^ 520 : Nat) : Int)) * (((6435 * 2 ^ 520 : Nat) : Int) : Int) = (1738942155787540358722734552531189582263897854937218686728984308793073742368852286749351863076522816310462338316281059675852013814943917366532509076139171762179 : Int) * ((6435 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS003G033082F03AtanDown * q11EdgeS003G033082F03AtanH0) + ((q11EdgeS003G033082F03AtanDown * q11EdgeS003G033082F03AtanP6) / (13 : Rat))) + (q11EdgeS003G033082F03AtanUp - q11EdgeS003G033082F03AtanDown)) = N3.frac (1738942155787540358722734552531189582263897854937218686728984308793073742368852286749351863076522816310462338316281059675852013814943917366532509076139171762179) (((6435 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS003G033082F03AtanSeries.lo = N3.frac (1738942155767436321337530326737983082189599932564697310178821529818951453068108410253222657260293216495799734886863235026061171170028938112212247618072052641789) (((6435 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_00195facc24cf945
  have hBridge52 : q11EdgeS003G033082F03AtanSeries.hi = N3.frac (1738942155787540358722734552531189582263897854937218686728984308793073742368852286749351863076522816310462338316281059675852013814943917366532509076139171762179) (((6435 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_87d84c7abe7811ab
  have hInt53 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt54 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt55 : (1738942155767436321337530326737983082189599932564697310178821529818951453068108410253222657260293216495799734886863235026061171170028938112212247618072052641789 : Int) * ((6435 * 2 ^ 520 : Nat) : Int) = (1738942155767436321337530326737983082189599932564697310178821529818951453068108410253222657260293216495799734886863235026061171170028938112212247618072052641789 : Int) * ((6435 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS003G033082F03AtanDown * q11EdgeS003G033082F03AtanH0) - ((q11EdgeS003G033082F03AtanDown * q11EdgeS003G033082F03AtanP6) / (13 : Rat))) = q11EdgeS003G033082F03AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt58 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt59 : (1738942155787540358722734552531189582263897854937218686728984308793073742368852286749351863076522816310462338316281059675852013814943917366532509076139171762179 : Int) * ((6435 * 2 ^ 520 : Nat) : Int) = (1738942155787540358722734552531189582263897854937218686728984308793073742368852286749351863076522816310462338316281059675852013814943917366532509076139171762179 : Int) * ((6435 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS003G033082F03AtanDown * q11EdgeS003G033082F03AtanH0) + ((q11EdgeS003G033082F03AtanDown * q11EdgeS003G033082F03AtanP6) / (13 : Rat))) + (q11EdgeS003G033082F03AtanUp - q11EdgeS003G033082F03AtanDown)) = q11EdgeS003G033082F03AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_879a8c28bca2ac1e : q11EdgeS003G033082F03AtanShifted.lo = N3.frac (1738942155767436321337530326737983082189599932564697310178821529818951453068108410253222657260293216495799734886863235026061171170028938112212247618072052641789) (((6435 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G033082F03AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_e67c4ae6b1d1cb03 : q11EdgeS003G033082F03AtanShifted.hi = N3.frac (1738942155787540358722734552531189582263897854937218686728984308793073742368852286749351863076522816310462338316281059675852013814943917366532509076139171762179) (((6435 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G033082F03AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G033082F03AtanShifted_exact : atanS q11EdgeS003G033082F03AtanReduced = q11EdgeS003G033082F03AtanShifted := by
  refine q11AtanS082_exact q11EdgeS003G033082F03AtanReduced q11EdgeS003G033082F03AtanRatio q11EdgeS003G033082F03AtanIndex q11EdgeS003G033082F03AtanSeries q11EdgeS003G033082F03AtanShifted
    q11EdgeS003G033082F03AtanIndex_exact q11EdgeS003G033082F03AtanRatio_exact q11EdgeS003G033082F03AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G033082F03AtanSeries.lo = N3.frac (1738942155767436321337530326737983082189599932564697310178821529818951453068108410253222657260293216495799734886863235026061171170028938112212247618072052641789) (((6435 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_00195facc24cf945
  have hBridge5 : q11EdgeS003G033082F03AtanSeries.hi = N3.frac (1738942155787540358722734552531189582263897854937218686728984308793073742368852286749351863076522816310462338316281059675852013814943917366532509076139171762179) (((6435 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_87d84c7abe7811ab
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt8 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt9 : ((0 : Int) * ((6435 * 2 ^ 520 : Nat) : Int) + (1738942155767436321337530326737983082189599932564697310178821529818951453068108410253222657260293216495799734886863235026061171170028938112212247618072052641789 : Int) * 1) * (((6435 * 2 ^ 520 : Nat) : Int) : Int) = (1738942155767436321337530326737983082189599932564697310178821529818951453068108410253222657260293216495799734886863235026061171170028938112212247618072052641789 : Int) * 1 * ((6435 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS003G033082F03AtanSeries.lo) = N3.frac (1738942155767436321337530326737983082189599932564697310178821529818951453068108410253222657260293216495799734886863235026061171170028938112212247618072052641789) (((6435 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt13 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt14 : ((0 : Int) * ((6435 * 2 ^ 520 : Nat) : Int) + (1738942155787540358722734552531189582263897854937218686728984308793073742368852286749351863076522816310462338316281059675852013814943917366532509076139171762179 : Int) * 1) * (((6435 * 2 ^ 520 : Nat) : Int) : Int) = (1738942155787540358722734552531189582263897854937218686728984308793073742368852286749351863076522816310462338316281059675852013814943917366532509076139171762179 : Int) * 1 * ((6435 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS003G033082F03AtanSeries.hi) = N3.frac (1738942155787540358722734552531189582263897854937218686728984308793073742368852286749351863076522816310462338316281059675852013814943917366532509076139171762179) (((6435 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS003G033082F03AtanShifted.lo = N3.frac (1738942155767436321337530326737983082189599932564697310178821529818951453068108410253222657260293216495799734886863235026061171170028938112212247618072052641789) (((6435 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_879a8c28bca2ac1e
  have hBridge17 : q11EdgeS003G033082F03AtanShifted.hi = N3.frac (1738942155787540358722734552531189582263897854937218686728984308793073742368852286749351863076522816310462338316281059675852013814943917366532509076139171762179) (((6435 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_e67c4ae6b1d1cb03
  have hInt18 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt19 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt20 : (1738942155767436321337530326737983082189599932564697310178821529818951453068108410253222657260293216495799734886863235026061171170028938112212247618072052641789 : Int) * ((6435 * 2 ^ 520 : Nat) : Int) = (1738942155767436321337530326737983082189599932564697310178821529818951453068108410253222657260293216495799734886863235026061171170028938112212247618072052641789 : Int) * ((6435 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS003G033082F03AtanSeries.lo) = q11EdgeS003G033082F03AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt23 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt24 : (1738942155787540358722734552531189582263897854937218686728984308793073742368852286749351863076522816310462338316281059675852013814943917366532509076139171762179 : Int) * ((6435 * 2 ^ 520 : Nat) : Int) = (1738942155787540358722734552531189582263897854937218686728984308793073742368852286749351863076522816310462338316281059675852013814943917366532509076139171762179 : Int) * ((6435 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS003G033082F03AtanSeries.hi) = q11EdgeS003G033082F03AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS003G033082F03AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_6213577463223996 : q11EdgeS003G033082F03AtanPositive.lo = N3.frac (628585824236486047410622225220837057516602337533281346502398088313999573446224243146655907932330297962057113720379640430755726954853692722784491633086905436833886914745187401) (((122737884521484375 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G033082F03AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_28a1d3259f60ade2 : q11EdgeS003G033082F03AtanPositive.hi = N3.frac (628585824236869501494935458751845924472627828322270285595663332213634463336406305436767003966936075541425405225212079372768286789418386699339218451934801261795068263166919607) (((122737884521484375 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G033082F03AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G033082F03AtanPositive_exact : atanP q11EdgeS003G033082F03AtanMagnitude = q11EdgeS003G033082F03AtanPositive := by
  refine q11AtanP082_exact q11EdgeS003G033082F03AtanMagnitude q11EdgeS003G033082F03AtanReduced q11EdgeS003G033082F03AtanShifted q11EdgeS003G033082F03AtanPositive
    q11EdgeS003G033082F03AtanReduced_exact q11EdgeS003G033082F03AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G033082F03AtanMagnitude = N3.frac (7565026095242539511061) (596826194825000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (596826194825000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 596826194824999999999 rfl
  have hInt7 : (1 : Int) * 596826194825000000000 < (7565026095242539511061 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6968199900417539511060 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS003G033082F03AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS003G033082F03AtanShifted.lo = N3.frac (1738942155767436321337530326737983082189599932564697310178821529818951453068108410253222657260293216495799734886863235026061171170028938112212247618072052641789) (((6435 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_879a8c28bca2ac1e
  have hBridge24 : q11EdgeS003G033082F03AtanShifted.hi = N3.frac (1738942155787540358722734552531189582263897854937218686728984308793073742368852286749351863076522816310462338316281059675852013814943917366532509076139171762179) (((6435 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_e67c4ae6b1d1cb03
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt32 : (((122737884521484375 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 122737884521484375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 122737884521484374)
  have hInt33 : ((157079632679489661923 : Int) * ((6435 * 2 ^ 520 : Nat) : Int) - (1738942155787540358722734552531189582263897854937218686728984308793073742368852286749351863076522816310462338316281059675852013814943917366532509076139171762179 : Int) * 100000000000000000000) * (((122737884521484375 * 2 ^ 520 : Nat) : Int) : Int) = (628585824236486047410622225220837057516602337533281346502398088313999573446224243146655907932330297962057113720379640430755726954853692722784491633086905436833886914745187401 : Int) * 100000000000000000000 * ((6435 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS003G033082F03AtanShifted.hi) = N3.frac (628585824236486047410622225220837057516602337533281346502398088313999573446224243146655907932330297962057113720379640430755726954853692722784491633086905436833886914745187401) (((122737884521484375 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt42 : (((122737884521484375 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 122737884521484375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 122737884521484374)
  have hInt43 : ((314159265358979323847 : Int) * ((6435 * 2 ^ 520 : Nat) : Int) - (1738942155767436321337530326737983082189599932564697310178821529818951453068108410253222657260293216495799734886863235026061171170028938112212247618072052641789 : Int) * 200000000000000000000) * (((122737884521484375 * 2 ^ 520 : Nat) : Int) : Int) = (628585824236869501494935458751845924472627828322270285595663332213634463336406305436767003966936075541425405225212079372768286789418386699339218451934801261795068263166919607 : Int) * 200000000000000000000 * ((6435 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS003G033082F03AtanShifted.lo) = N3.frac (628585824236869501494935458751845924472627828322270285595663332213634463336406305436767003966936075541425405225212079372768286789418386699339218451934801261795068263166919607) (((122737884521484375 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS003G033082F03AtanPositive.lo = N3.frac (628585824236486047410622225220837057516602337533281346502398088313999573446224243146655907932330297962057113720379640430755726954853692722784491633086905436833886914745187401) (((122737884521484375 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_6213577463223996
  have hBridge46 : q11EdgeS003G033082F03AtanPositive.hi = N3.frac (628585824236869501494935458751845924472627828322270285595663332213634463336406305436767003966936075541425405225212079372768286789418386699339218451934801261795068263166919607) (((122737884521484375 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_28a1d3259f60ade2
  have hInt47 : (((122737884521484375 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 122737884521484375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 122737884521484374)
  have hInt48 : (((122737884521484375 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 122737884521484375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 122737884521484374)
  have hInt49 : (628585824236486047410622225220837057516602337533281346502398088313999573446224243146655907932330297962057113720379640430755726954853692722784491633086905436833886914745187401 : Int) * ((122737884521484375 * 2 ^ 520 : Nat) : Int) = (628585824236486047410622225220837057516602337533281346502398088313999573446224243146655907932330297962057113720379640430755726954853692722784491633086905436833886914745187401 : Int) * ((122737884521484375 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS003G033082F03AtanShifted.hi) = q11EdgeS003G033082F03AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((122737884521484375 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 122737884521484375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 122737884521484374)
  have hInt52 : (((122737884521484375 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 122737884521484375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 122737884521484374)
  have hInt53 : (628585824236869501494935458751845924472627828322270285595663332213634463336406305436767003966936075541425405225212079372768286789418386699339218451934801261795068263166919607 : Int) * ((122737884521484375 * 2 ^ 520 : Nat) : Int) = (628585824236869501494935458751845924472627828322270285595663332213634463336406305436767003966936075541425405225212079372768286789418386699339218451934801261795068263166919607 : Int) * ((122737884521484375 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS003G033082F03AtanShifted.lo) = q11EdgeS003G033082F03AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS003G033082F03AtanValue_exact : atanI q11EdgeS003G033082F03AtanArgument = q11EdgeS003G033082F03AtanValue := by
  refine q11AtanI082_exact q11EdgeS003G033082F03AtanArgument q11EdgeS003G033082F03AtanMagnitude q11EdgeS003G033082F03AtanPositive q11EdgeS003G033082F03AtanValue
    q11EdgeS003G033082F03AtanMagnitude_exact q11EdgeS003G033082F03AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G033082F03AtanArgument = N3.frac (7565026095242539511061) (596826194825000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (596826194825000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 596826194824999999999 rfl
  have hInt7 : (0 : Int) * 596826194825000000000 ≤ (7565026095242539511061 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 7565026095242539511061 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS003G033082F03AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS003G033082F03AtanPositive.lo = N3.frac (628585824236486047410622225220837057516602337533281346502398088313999573446224243146655907932330297962057113720379640430755726954853692722784491633086905436833886914745187401) (((122737884521484375 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_6213577463223996
  have hBridge10 : q11EdgeS003G033082F03AtanPositive.hi = N3.frac (628585824236869501494935458751845924472627828322270285595663332213634463336406305436767003966936075541425405225212079372768286789418386699339218451934801261795068263166919607) (((122737884521484375 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_28a1d3259f60ade2
  have hInt11 : 0 < ((122737884521484375 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 122737884521484375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 122737884521484374)
  have hInt12 : (1640544557184 : Int) * ((122737884521484375 * 2 ^ 520 : Nat) : Int) ≤ (628585824236486047410622225220837057516602337533281346502398088313999573446224243146655907932330297962057113720379640430755726954853692722784491633086905436833886914745187401 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 333736247801334374028454603129979704854045591801527019392654840776272542755575256388488797163298080094159559850370238196946412229091480552454789123517768548587535535676850176 rfl
  have hInt13 : (628585824236486047410622225220837057516602337533281346502398088313999573446224243146655907932330297962057113720379640430755726954853692722784491633086905436833886914745187401 : Int) * 1099511627776 < ((1640544557184 : Int)+1) * ((122737884521484375 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 87549123434899084642242910851732306036236239524215419013844758297699876841706358824988063719045784931159556396846742941939848688363969533508592377234922651412464464323149823 rfl
  have hBridge14 : (rdn q11EdgeS003G033082F03AtanPositive.lo) = N3.frac (1640544557184) 1099511627776 := root129_rdn_cert (1640544557184 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((122737884521484375 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 122737884521484375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 122737884521484374)
  have hInt16 : ((1640544557186 : Int)-1) * ((122737884521484375 * 2 ^ 520 : Nat) : Int) < (628585824236869501494935458751845924472627828322270285595663332213634463336406305436767003966936075541425405225212079372768286789418386699339218451934801261795068263166919607 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 334063100985699862095340567457273282714286720171174379999366996938905312754971190063869269026389441347227954863514194196884093852626095404943623078307953763696921888300204031 rfl
  have hInt17 : (628585824236869501494935458751845924472627828322270285595663332213634463336406305436767003966936075541425405225212079372768286789418386699339218451934801261795068263166919607 : Int) * 1099511627776 ≤ (1640544557186 : Int) * ((122737884521484375 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 87222270250533596575356946524438728175995111154568058407132602135067106842310425149607591855954423678091161383702786942002167064829354681019758422444737436303078111699795968 rfl
  have hBridge18 : (rup q11EdgeS003G033082F03AtanPositive.hi) = N3.frac (1640544557186) 1099511627776 := root129_rup_cert (1640544557186 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS003G033082F03AtanValue.lo = N3.frac (12816754353) (8589934592) := rfl
  have hBridge20 : q11EdgeS003G033082F03AtanValue.hi = N3.frac (820272278593) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (8589934592 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1640544557184 : Int) * 8589934592 = (12816754353 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS003G033082F03AtanPositive.lo) = q11EdgeS003G033082F03AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1640544557186 : Int) * 549755813888 = (820272278593 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS003G033082F03AtanPositive.hi) = q11EdgeS003G033082F03AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS003G033082F03 : EV := ⟨⟨((2801611731611 : Rat) / 549755813888), ((2801611731615 : Rat) / 549755813888)⟩, ⟨((3872351289041 : Rat) / 2199023255552), ((3872351289043 : Rat) / 2199023255552)⟩, ⟨((12816754353 : Rat) / 8589934592), ((820272278593 : Rat) / 549755813888)⟩⟩
theorem q11EdgeS003G033082F03AtU_exact : edge q11EdgeS003G033082F03U q11EdgeS003G033082Y = q11EdgeS003G033082F03 := by
  refine q11Edge082_exact q11EdgeS003G033082F03U q11EdgeS003G033082Y q11EdgeS003G033082F03LogArgument q11EdgeS003G033082F03AtanArgument q11EdgeS003G033082F03LogValue q11EdgeS003G033082F03AtanValue q11EdgeS003G033082F03
    q11EdgeS003G033082F03LogArgument_exact q11EdgeS003G033082F03AtanArgument_exact q11EdgeS003G033082F03LogValue_exact q11EdgeS003G033082F03AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G033082F03U = N3.frac (7565026095242539511061) (1304339391976398445000) := rfl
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
  have hInt18 : (0 : Int) * 1304339391976398445000 ≤ (7565026095242539511061 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 7565026095242539511061 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS003G033082F03U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (260867878395279689 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 260867878395279688 rfl
  have hInt22 : (0 : Int) * 260867878395279689 ≤ (119365238965000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 119365238965000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS003G033082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS003G033082F03LogValue.lo = N3.frac (3872351289041) (1099511627776) := rfl
  have hBridge25 : q11EdgeS003G033082F03LogValue.hi = N3.frac (3872351289043) (1099511627776) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (3872351289041 : Int) * (2199023255552 : Int) = (3872351289041 : Int) * 2 * 1099511627776 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G033082F03LogValue.lo) = N3.frac (3872351289041) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (3872351289043 : Int) * (2199023255552 : Int) = (3872351289043 : Int) * 2 * 1099511627776 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G033082F03LogValue.hi) = N3.frac (3872351289043) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS003G033082F03AtanValue.lo = N3.frac (12816754353) (8589934592) := rfl
  have hBridge37 : q11EdgeS003G033082F03AtanValue.hi = N3.frac (820272278593) (549755813888) := rfl
  have hInt38 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((3872351289041 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (1673328033489 : Int) * 2199023255552 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G033082F03LogValue.lo) - (1 : Rat)) = N3.frac (1673328033489) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (1304339391976398445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (2868272656088655936071810416640000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (7565026095242539511061 : Int) * (1673328033489 : Int) * (2868272656088655936071810416640000 : Int) = (12658770239245167058542086693921829 : Int) * 1304339391976398445000 * 2199023255552 := rfl
  have hBridge47 : (q11EdgeS003G033082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G033082F03LogValue.lo) - (1 : Rat))) = N3.frac (12658770239245167058542086693921829) (2868272656088655936071810416640000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (260867878395279689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (8589934592 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (35013093946394725782126592 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (119365238965000000 : Int) * (12816754353 : Int) * (35013093946394725782126592 : Int) = (23904296032836702572578125 : Int) * 260867878395279689 * 8589934592 := rfl
  have hBridge52 : (q11EdgeS003G033082Y * q11EdgeS003G033082F03AtanValue.lo) = N3.frac (23904296032836702572578125) (35013093946394725782126592) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (2868272656088655936071810416640000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (35013093946394725782126592 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (2868272656088655936071810416640000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((12658770239245167058542086693921829 : Int) * 35013093946394725782126592 + (23904296032836702572578125 : Int) * 2868272656088655936071810416640000) * (2868272656088655936071810416640000 : Int) = (14617010170255149733287686693921829 : Int) * 2868272656088655936071810416640000 * 35013093946394725782126592 := rfl
  have hBridge57 : ((q11EdgeS003G033082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G033082F03LogValue.lo) - (1 : Rat))) + (q11EdgeS003G033082Y * q11EdgeS003G033082F03AtanValue.lo)) = N3.frac (14617010170255149733287686693921829) (2868272656088655936071810416640000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((3872351289043 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (1673328033491 : Int) * 2199023255552 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G033082F03LogValue.hi) - (1 : Rat)) = N3.frac (1673328033491) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (1304339391976398445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (2868272656088655936071810416640000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (7565026095242539511061 : Int) * (1673328033491 : Int) * (2868272656088655936071810416640000 : Int) = (12658770239260297110732571772943951 : Int) * 1304339391976398445000 * 2199023255552 := rfl
  have hBridge67 : (q11EdgeS003G033082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G033082F03LogValue.hi) - (1 : Rat))) = N3.frac (12658770239260297110732571772943951) (2868272656088655936071810416640000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (260867878395279689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (2240838012569262450056101888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (119365238965000000 : Int) * (820272278593 : Int) * (2240838012569262450056101888 : Int) = (1529874946103414046503828125 : Int) * 260867878395279689 * 549755813888 := rfl
  have hBridge72 : (q11EdgeS003G033082Y * q11EdgeS003G033082F03AtanValue.hi) = N3.frac (1529874946103414046503828125) (2240838012569262450056101888) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (2868272656088655936071810416640000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (2240838012569262450056101888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (2868272656088655936071810416640000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((12658770239260297110732571772943951 : Int) * 2240838012569262450056101888 + (1529874946103414046503828125 : Int) * 2868272656088655936071810416640000) * (2868272656088655936071810416640000 : Int) = (14617010170272667090257471772943951 : Int) * 2868272656088655936071810416640000 * 2240838012569262450056101888 := rfl
  have hBridge77 : ((q11EdgeS003G033082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G033082F03LogValue.hi) - (1 : Rat))) + (q11EdgeS003G033082Y * q11EdgeS003G033082F03AtanValue.hi)) = N3.frac (14617010170272667090257471772943951) (2868272656088655936071810416640000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (2868272656088655936071810416640000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (5603223463222 : Int) * 2868272656088655936071810416640000 ≤ (14617010170255149733287686693921829 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1543301710278851718490552275042304 rfl
  have hInt80 : (14617010170255149733287686693921829 : Int) * 1099511627776 < ((5603223463222 : Int)+1) * 2868272656088655936071810416640000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1324970945809804217581258141597695 rfl
  have hBridge81 : (rdn ((q11EdgeS003G033082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G033082F03LogValue.lo) - (1 : Rat))) + (q11EdgeS003G033082Y * q11EdgeS003G033082F03AtanValue.lo))) = N3.frac (5603223463222) 1099511627776 := root129_rdn_cert (5603223463222 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (2868272656088655936071810416640000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((5603223463230 : Int)-1) * 2868272656088655936071810416640000 < (14617010170272667090257471772943951 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 725930793839911250478029892222975 rfl
  have hInt84 : (14617010170272667090257471772943951 : Int) * 1099511627776 ≤ (5603223463230 : Int) * 2868272656088655936071810416640000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2142341862248744685593780524417024 rfl
  have hBridge85 : (rup ((q11EdgeS003G033082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G033082F03LogValue.hi) - (1 : Rat))) + (q11EdgeS003G033082Y * q11EdgeS003G033082F03AtanValue.hi))) = N3.frac (5603223463230) 1099511627776 := root129_rup_cert (5603223463230 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS003G033082F03.g.lo = N3.frac (2801611731611) (549755813888) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (5603223463222 : Int) * 549755813888 = (2801611731611 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS003G033082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G033082F03LogValue.lo) - (1 : Rat))) + (q11EdgeS003G033082Y * q11EdgeS003G033082F03AtanValue.lo))) = q11EdgeS003G033082F03.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS003G033082F03.g.hi = N3.frac (2801611731615) (549755813888) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (5603223463230 : Int) * 549755813888 = (2801611731615 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS003G033082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G033082F03LogValue.hi) - (1 : Rat))) + (q11EdgeS003G033082Y * q11EdgeS003G033082F03AtanValue.hi))) = q11EdgeS003G033082F03.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS003G033082F03.l.lo = N3.frac (3872351289041) (2199023255552) := rfl
  have hInt97 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (3872351289041 : Int) * 2199023255552 = (3872351289041 : Int) * 2199023255552 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G033082F03LogValue.lo) = q11EdgeS003G033082F03.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS003G033082F03.l.hi = N3.frac (3872351289043) (2199023255552) := rfl
  have hInt102 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (3872351289043 : Int) * 2199023255552 = (3872351289043 : Int) * 2199023255552 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G033082F03LogValue.hi) = q11EdgeS003G033082F03.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS003G033082F03.a.lo = N3.frac (12816754353) (8589934592) := rfl
  have hInt107 : (8589934592 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (8589934592 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (12816754353 : Int) * 8589934592 = (12816754353 : Int) * 8589934592 := rfl
  have hBridge110 : q11EdgeS003G033082F03AtanValue.lo = q11EdgeS003G033082F03.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS003G033082F03.a.hi = N3.frac (820272278593) (549755813888) := rfl
  have hInt112 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (820272278593 : Int) * 549755813888 = (820272278593 : Int) * 549755813888 := rfl
  have hBridge115 : q11EdgeS003G033082F03AtanValue.hi = q11EdgeS003G033082F03.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS003G033082F03_exact : edge (q11EdgeS003G033082X + frequencyEdge 3) q11EdgeS003G033082Y = q11EdgeS003G033082F03 := by
  rw [q11EdgeS003G033082F03U_exact]
  exact q11EdgeS003G033082F03AtU_exact

end Li2Lean.P0.Q11Data
end
