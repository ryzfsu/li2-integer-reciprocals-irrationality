/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S002G012.Coordinates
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
def q11EdgeS002G012082F03U : Rat := ((7404147120550502679501 : Rat) / 1256312950191206245000)
def q11EdgeS002G012082F03LogArgument : Rat := ((54862776760378430895017902574377780725609001 : Rat) / 1578322228818132263465305328127000025000000)
def q11EdgeS002G012082F03AtanArgument : Rat := ((7404147120550502679501 : Rat) / 203426098675000000000)
theorem q11EdgeS002G012082F03U_exact : q11EdgeS002G012082X + frequencyEdge 3 = q11EdgeS002G012082F03U := by
  have hBridge1 : q11EdgeS002G012082X = N3.frac (3007051794881280822001) (1256312950191206245000) := rfl
  have hBridge2 : frequencyEdge 3 = N3.frac (7) (2) := by simp only [frequencyEdge, frequencyEdge2Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (1256312950191206245000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1256312950191206245000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((3007051794881280822001 : Int) * 2 + (7 : Int) * 1256312950191206245000) * (1256312950191206245000 : Int) = (7404147120550502679501 : Int) * 1256312950191206245000 * 2 := rfl
  have hBridge7 : (q11EdgeS002G012082X + frequencyEdge 3) = N3.frac (7404147120550502679501) (1256312950191206245000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge2).trans (N3.add hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS002G012082F03U = N3.frac (7404147120550502679501) (1256312950191206245000) := rfl
  have hInt9 : (1256312950191206245000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1256312950191206245000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (7404147120550502679501 : Int) * 1256312950191206245000 = (7404147120550502679501 : Int) * 1256312950191206245000 := rfl
  have hBridge12 : (q11EdgeS002G012082X + frequencyEdge 3) = q11EdgeS002G012082F03U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS002G012082F03LogArgument_exact : q11EdgeS002G012082F03U ^ 2 + q11EdgeS002G012082Y ^ 2 = q11EdgeS002G012082F03LogArgument := by
  have hBridge1 : q11EdgeS002G012082F03U = N3.frac (7404147120550502679501) (1256312950191206245000) := rfl
  have hInt2 : (1256312950191206245000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1256312950191206245000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1578322228818132263465305328127000025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (7404147120550502679501 : Int) * (7404147120550502679501 : Int) * (1578322228818132263465305328127000025000000 : Int) = (54821394582756300058262277574377780725609001 : Int) * 1256312950191206245000 * 1256312950191206245000 := rfl
  have hBridge6 : (q11EdgeS002G012082F03U * q11EdgeS002G012082F03U) = N3.frac (54821394582756300058262277574377780725609001) (1578322228818132263465305328127000025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G012082F03U ^ 2) = (q11EdgeS002G012082F03U * q11EdgeS002G012082F03U) := pow_two q11EdgeS002G012082F03U
  have hBridge8 : (q11EdgeS002G012082F03U ^ 2) = N3.frac (54821394582756300058262277574377780725609001) (1578322228818132263465305328127000025000000) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G012082Y = N3.frac (40685219735000000) (251262590038241249) := rfl
  have hInt10 : (251262590038241249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (251262590038241249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (63132889152725290538612213125080001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (40685219735000000 : Int) * (40685219735000000 : Int) * (63132889152725290538612213125080001 : Int) = (1655287104885233470225000000000000 : Int) * 251262590038241249 * 251262590038241249 := rfl
  have hBridge14 : (q11EdgeS002G012082Y * q11EdgeS002G012082Y) = N3.frac (1655287104885233470225000000000000) (63132889152725290538612213125080001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS002G012082Y ^ 2) = (q11EdgeS002G012082Y * q11EdgeS002G012082Y) := pow_two q11EdgeS002G012082Y
  have hBridge16 : (q11EdgeS002G012082Y ^ 2) = N3.frac (1655287104885233470225000000000000) (63132889152725290538612213125080001) := hBridge15.trans hBridge14
  have hInt17 : (1578322228818132263465305328127000025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (63132889152725290538612213125080001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1578322228818132263465305328127000025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((54821394582756300058262277574377780725609001 : Int) * 63132889152725290538612213125080001 + (1655287104885233470225000000000000 : Int) * 1578322228818132263465305328127000025000000) * (1578322228818132263465305328127000025000000 : Int) = (54862776760378430895017902574377780725609001 : Int) * 1578322228818132263465305328127000025000000 * 63132889152725290538612213125080001 := rfl
  have hBridge21 : ((q11EdgeS002G012082F03U ^ 2) + (q11EdgeS002G012082Y ^ 2)) = N3.frac (54862776760378430895017902574377780725609001) (1578322228818132263465305328127000025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS002G012082F03LogArgument = N3.frac (54862776760378430895017902574377780725609001) (1578322228818132263465305328127000025000000) := rfl
  have hInt23 : (1578322228818132263465305328127000025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1578322228818132263465305328127000025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (54862776760378430895017902574377780725609001 : Int) * 1578322228818132263465305328127000025000000 = (54862776760378430895017902574377780725609001 : Int) * 1578322228818132263465305328127000025000000 := rfl
  have hBridge26 : ((q11EdgeS002G012082F03U ^ 2) + (q11EdgeS002G012082Y ^ 2)) = q11EdgeS002G012082F03LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS002G012082F03AtanArgument_exact : q11EdgeS002G012082F03U / q11EdgeS002G012082Y = q11EdgeS002G012082F03AtanArgument := by
  have hBridge1 : q11EdgeS002G012082F03U = N3.frac (7404147120550502679501) (1256312950191206245000) := rfl
  have hBridge2 : q11EdgeS002G012082Y = N3.frac (40685219735000000) (251262590038241249) := rfl
  have hInt3 : (1256312950191206245000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (251262590038241249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (203426098675000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (40685219735000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (7404147120550502679501 : Int) * 251262590038241249 * (203426098675000000000 : Int) = (7404147120550502679501 : Int) * 1256312950191206245000 * (40685219735000000 : Int) := rfl
  have hBridge8 : (q11EdgeS002G012082F03U / q11EdgeS002G012082Y) = N3.frac (7404147120550502679501) (203426098675000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS002G012082F03AtanArgument = N3.frac (7404147120550502679501) (203426098675000000000) := rfl
  have hInt10 : (203426098675000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (203426098675000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (7404147120550502679501 : Int) * 203426098675000000000 = (7404147120550502679501 : Int) * 203426098675000000000 := rfl
  have hBridge13 : (q11EdgeS002G012082F03U / q11EdgeS002G012082Y) = q11EdgeS002G012082F03AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS002G012082F03LogK : Int := 5
def q11EdgeS002G012082F03LogDown : Rat := ((1194350951415 : Rat) / 1099511627776)
def q11EdgeS002G012082F03LogUp : Rat := ((149293868927 : Rat) / 137438953472)
def q11EdgeS002G012082F03LogY : Rat := ((94839323639 : Rat) / 2293862579191)
theorem q11EdgeS002G012082F03LogK_exact : logRed q11EdgeS002G012082F03LogArgument = q11EdgeS002G012082F03LogK := by
  have hBridge1 : q11EdgeS002G012082F03LogArgument = N3.frac (54862776760378430895017902574377780725609001) (1578322228818132263465305328127000025000000) := rfl
  have hInt2 : (1578322228818132263465305328127000025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (343974697639116098567078463853643180391001 : Int) * 54862776760378430895017902574377780725609001 + (-11956625018152754243914541470922399640190281 : Int) * 1578322228818132263465305328127000025000000 = 1 := rfl
  have hBridge4 : q11EdgeS002G012082F03LogArgument.num = (54862776760378430895017902574377780725609001 : Int) ∧ q11EdgeS002G012082F03LogArgument.den = (1578322228818132263465305328127000025000000 : Nat) := N3.canonical hInt2 (343974697639116098567078463853643180391001) (-11956625018152754243914541470922399640190281) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 145 ≤ 54862776760378430895017902574377780725609001 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (54862776760378430895017902574377780725609001 : Nat) < 2 ^ (145 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 54862776760378430895017902574377780725609001 = 145 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 140 ≤ 1578322228818132263465305328127000025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (1578322228818132263465305328127000025000000 : Nat) < 2 ^ (140 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 1578322228818132263465305328127000025000000 = 140 := N3.log2 hInt8 hInt9
  have hBridge11 : (32 : Rat) = N3.frac (32) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (32 : Int)
  have hInt12 : 0 ≤ (5 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5 rfl
  have hInt13 : ((2 : Int) ^ 5) = 32 := rfl
  have hBridge14 : pow2z (5 : Int) = (32 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (5 : Int) = (32 : Rat) := hBridge14
  have hBridge16 : pow2z (5 : Int) = N3.frac (32) (1) := hBridge15.trans hBridge11
  have hInt17 : (1578322228818132263465305328127000025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (50506311322180232430889770500064000800000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (54862776760378430895017902574377780725609001 : Int) * 1 * (50506311322180232430889770500064000800000000 : Int) = (54862776760378430895017902574377780725609001 : Int) * 1578322228818132263465305328127000025000000 * (32 : Int) := rfl
  have hBridge22 : (q11EdgeS002G012082F03LogArgument / pow2z (5 : Int)) = N3.frac (54862776760378430895017902574377780725609001) (50506311322180232430889770500064000800000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (50506311322180232430889770500064000800000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 50506311322180232430889770500064000799999999 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (54862776760378430895017902574377780725609001 : Int) * 3 ≤ (4 : Int) * 50506311322180232430889770500064000800000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 37436915007585637038505374277122661023172997 rfl
  have hBridge42 : (q11EdgeS002G012082F03LogArgument / pow2z (5 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (50506311322180232430889770500064000800000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 50506311322180232430889770500064000799999999 rfl
  have hInt45 : (2 : Int) * 50506311322180232430889770500064000800000000 ≤ (54862776760378430895017902574377780725609001 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 63575707636774827823274166723005340576827003 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS002G012082F03LogArgument / pow2z (5 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (145 : Int) - 140 = 5 := rfl
  have he : (Nat.log2 q11EdgeS002G012082F03LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS002G012082F03LogArgument.den : Int) = 5 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 54862776760378430895017902574377780725609001 : Int) - (Nat.log2 1578322228818132263465305328127000025000000 : Int)) = 5
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS002G012082F03LogArgument (5) he hBridge42 hBridge46
theorem q11EdgeS002G012082F03LogDown_exact : rdn (q11EdgeS002G012082F03LogArgument / pow2z q11EdgeS002G012082F03LogK) = q11EdgeS002G012082F03LogDown := by
  have hBridge1 : (32 : Rat) = N3.frac (32) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (32 : Int)
  have hInt2 : 0 ≤ (5 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5 rfl
  have hInt3 : ((2 : Int) ^ 5) = 32 := rfl
  have hBridge4 : pow2z (5 : Int) = (32 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (5 : Int) = (32 : Rat) := hBridge4
  have hBridge6 : pow2z (5 : Int) = N3.frac (32) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS002G012082F03LogK = pow2z (5 : Int) := by simp only [q11EdgeS002G012082F03LogK]
  have hBridge8 : pow2z q11EdgeS002G012082F03LogK = N3.frac (32) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G012082F03LogArgument = N3.frac (54862776760378430895017902574377780725609001) (1578322228818132263465305328127000025000000) := rfl
  have hInt10 : (1578322228818132263465305328127000025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (50506311322180232430889770500064000800000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (54862776760378430895017902574377780725609001 : Int) * 1 * (50506311322180232430889770500064000800000000 : Int) = (54862776760378430895017902574377780725609001 : Int) * 1578322228818132263465305328127000025000000 * (32 : Int) := rfl
  have hBridge15 : (q11EdgeS002G012082F03LogArgument / pow2z q11EdgeS002G012082F03LogK) = N3.frac (54862776760378430895017902574377780725609001) (50506311322180232430889770500064000800000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (50506311322180232430889770500064000800000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (1194350951415 : Int) * 50506311322180232430889770500064000800000000 ≤ (54862776760378430895017902574377780725609001 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6845259202826996473054922109429966427211776 rfl
  have hInt18 : (54862776760378430895017902574377780725609001 : Int) * 1099511627776 < ((1194350951415 : Int)+1) * 50506311322180232430889770500064000800000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 43661052119353235957834848390634034372788223 rfl
  have hBridge19 : (rdn (q11EdgeS002G012082F03LogArgument / pow2z q11EdgeS002G012082F03LogK)) = N3.frac (1194350951415) 1099511627776 := root129_rdn_cert (1194350951415 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS002G012082F03LogDown = N3.frac (1194350951415) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1194350951415 : Int) * 1099511627776 = (1194350951415 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS002G012082F03LogArgument / pow2z q11EdgeS002G012082F03LogK)) = q11EdgeS002G012082F03LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS002G012082F03LogUp_exact : rup (q11EdgeS002G012082F03LogArgument / pow2z q11EdgeS002G012082F03LogK) = q11EdgeS002G012082F03LogUp := by
  have hBridge1 : (32 : Rat) = N3.frac (32) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (32 : Int)
  have hInt2 : 0 ≤ (5 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5 rfl
  have hInt3 : ((2 : Int) ^ 5) = 32 := rfl
  have hBridge4 : pow2z (5 : Int) = (32 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (5 : Int) = (32 : Rat) := hBridge4
  have hBridge6 : pow2z (5 : Int) = N3.frac (32) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS002G012082F03LogK = pow2z (5 : Int) := by simp only [q11EdgeS002G012082F03LogK]
  have hBridge8 : pow2z q11EdgeS002G012082F03LogK = N3.frac (32) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G012082F03LogArgument = N3.frac (54862776760378430895017902574377780725609001) (1578322228818132263465305328127000025000000) := rfl
  have hInt10 : (1578322228818132263465305328127000025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (50506311322180232430889770500064000800000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (54862776760378430895017902574377780725609001 : Int) * 1 * (50506311322180232430889770500064000800000000 : Int) = (54862776760378430895017902574377780725609001 : Int) * 1578322228818132263465305328127000025000000 * (32 : Int) := rfl
  have hBridge15 : (q11EdgeS002G012082F03LogArgument / pow2z q11EdgeS002G012082F03LogK) = N3.frac (54862776760378430895017902574377780725609001) (50506311322180232430889770500064000800000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (50506311322180232430889770500064000800000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((1194350951416 : Int)-1) * 50506311322180232430889770500064000800000000 < (54862776760378430895017902574377780725609001 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6845259202826996473054922109429966427211775 rfl
  have hInt18 : (54862776760378430895017902574377780725609001 : Int) * 1099511627776 ≤ (1194350951416 : Int) * 50506311322180232430889770500064000800000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 43661052119353235957834848390634034372788224 rfl
  have hBridge19 : (rup (q11EdgeS002G012082F03LogArgument / pow2z q11EdgeS002G012082F03LogK)) = N3.frac (1194350951416) 1099511627776 := root129_rup_cert (1194350951416 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS002G012082F03LogUp = N3.frac (149293868927) (137438953472) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1194350951416 : Int) * 137438953472 = (149293868927 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS002G012082F03LogArgument / pow2z q11EdgeS002G012082F03LogK)) = q11EdgeS002G012082F03LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS002G012082F03LogY_exact : logCoordinate q11EdgeS002G012082F03LogDown = q11EdgeS002G012082F03LogY := by
  have hBridge1 : q11EdgeS002G012082F03LogDown = N3.frac (1194350951415) (1099511627776) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((1194350951415 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (94839323639 : Int) * 1099511627776 * 1 := rfl
  have hBridge7 : (q11EdgeS002G012082F03LogDown - (1 : Rat)) = N3.frac (94839323639) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((1194350951415 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (2293862579191 : Int) * 1099511627776 * 1 := rfl
  have hBridge13 : (q11EdgeS002G012082F03LogDown + (1 : Rat)) = N3.frac (2293862579191) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (2293862579191 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2293862579191 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (94839323639 : Int) * 1099511627776 * (2293862579191 : Int) = (94839323639 : Int) * 1099511627776 * (2293862579191 : Int) := rfl
  have hBridge19 : ((q11EdgeS002G012082F03LogDown - (1 : Rat)) / (q11EdgeS002G012082F03LogDown + (1 : Rat))) = N3.frac (94839323639) (2293862579191) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS002G012082F03LogDown = ((q11EdgeS002G012082F03LogDown - (1 : Rat)) / (q11EdgeS002G012082F03LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS002G012082F03LogDown = N3.frac (94839323639) (2293862579191) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS002G012082F03LogY = N3.frac (94839323639) (2293862579191) := rfl
  have hInt23 : (2293862579191 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (2293862579191 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (94839323639 : Int) * 2293862579191 = (94839323639 : Int) * 2293862579191 := rfl
  have hBridge26 : logCoordinate q11EdgeS002G012082F03LogDown = q11EdgeS002G012082F03LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS002G012082F03LogH0 : Rat := ((13983788560585978855124604092527998406984139709196042446871166768832911917058683260962425051977303360089300232600849065370888748 : Rat) / 13975816991813243906569242750779672163688277004820877038334395171464641478534135312735077113020248345381004751138592349562029465)
def q11EdgeS002G012082F03LogH1 : Rat := ((886271739208398929170888541533137457381457881498344363852664455865149589971635173998435850423523477923 : Rat) / 2656087707204923674038363518044525267907040534130186822077475594630531071301532565040638046710007832265)
def q11EdgeS002G012082F03LogH2 : Rat := ((101080706228214256931852763239301376580168970942594534927119341019230826336608 : Rat) / 504786368660785357416286121099986876624312675657232856102550541168221976611065)
def q11EdgeS002G012082F03LogH3 : Rat := ((2744622446954154169428885699736381959392616077221199 : Rat) / 19186812038965785970680921543611754651319272290857173)
def q11EdgeS002G012082F03LogH4 : Rat := ((57960811330115381066180180 : Rat) / 520918747689065887875233619)
def q11EdgeS002G012082F03LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS002G012082F03LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS002G012082F03LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS002G012082F03LogP1 : Rat := ((8994497308302984202321 : Rat) / 5261805532212786746214481)
def q11EdgeS002G012082F03LogP2 : Rat := ((80900981829069628048377323130592092661787041 : Rat) / 27686597458825087980780550567982329944183654099361)
def q11EdgeS002G012082F03LogP3 : Rat := ((727663663300635405072157503490162481139677802451347292255759922161 : Rat) / 145681491676994331144671319220775433369210007404684806956003042184191046641)
def q11EdgeS002G012082F03LogP4 : Rat := ((6544968860907454140194129951112505399734874418954786507126193545127258723321631635535681 : Rat) / 766547678847019819347291058598708591026562924712896629748189204799576066753689051959780100060608321)
def q11EdgeS002G012082F03LogP5 : Rat := ((58868704802358944870647385435553208790375229050073367582773395010360588637691374164712313293063724905318515601 : Rat) / 4033424817262119453555337013212026598467035210626515739779046225530921061626013077268420523238166910643868615047212799296401)
def q11EdgeS002G012082F03LogP6 : Rat := ((529494406888100489254971463388074056558847256119472106001763914438301763639125596738292587585191996642885500848409413807800778909921 : Rat) / 21223097017234168577728233380059933581237736976797363393056906971778071806816924953659680829960923886490332582702029593128239121846105506707037382881)
theorem q11EdgeS002G012082F03LogH6_exact : hsum (q11EdgeS002G012082F03LogY ^ 2) 6 0 = q11EdgeS002G012082F03LogH6 := by
  have hBridge1 : q11EdgeS002G012082F03LogY = N3.frac (94839323639) (2293862579191) := rfl
  have hInt2 : (2293862579191 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2293862579191 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5261805532212786746214481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (94839323639 : Int) * (94839323639 : Int) * (5261805532212786746214481 : Int) = (8994497308302984202321 : Int) * 2293862579191 * 2293862579191 := rfl
  have hBridge6 : (q11EdgeS002G012082F03LogY * q11EdgeS002G012082F03LogY) = N3.frac (8994497308302984202321) (5261805532212786746214481) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G012082F03LogY ^ 2) = (q11EdgeS002G012082F03LogY * q11EdgeS002G012082F03LogY) := pow_two q11EdgeS002G012082F03LogY
  have hBridge8 : (q11EdgeS002G012082F03LogY ^ 2) = N3.frac (8994497308302984202321) (5261805532212786746214481) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G012082F03LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS002G012082F03LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS002G012082F03LogH5_exact : hsum (q11EdgeS002G012082F03LogY ^ 2) 5 1 = q11EdgeS002G012082F03LogH5 := by
  have hBridge1 : q11EdgeS002G012082F03LogY = N3.frac (94839323639) (2293862579191) := rfl
  have hInt2 : (2293862579191 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2293862579191 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5261805532212786746214481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (94839323639 : Int) * (94839323639 : Int) * (5261805532212786746214481 : Int) = (8994497308302984202321 : Int) * 2293862579191 * 2293862579191 := rfl
  have hBridge6 : (q11EdgeS002G012082F03LogY * q11EdgeS002G012082F03LogY) = N3.frac (8994497308302984202321) (5261805532212786746214481) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G012082F03LogY ^ 2) = (q11EdgeS002G012082F03LogY * q11EdgeS002G012082F03LogY) := pow_two q11EdgeS002G012082F03LogY
  have hBridge8 : (q11EdgeS002G012082F03LogY ^ 2) = N3.frac (8994497308302984202321) (5261805532212786746214481) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G012082F03LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G012082F03LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (5261805532212786746214481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (8994497308302984202321 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 5261805532212786746214481 * 1 := rfl
  have hBridge23 : ((q11EdgeS002G012082F03LogY ^ 2) * q11EdgeS002G012082F03LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS002G012082F03LogY ^ 2) * q11EdgeS002G012082F03LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS002G012082F03LogY ^ 2) * q11EdgeS002G012082F03LogH6)) = q11EdgeS002G012082F03LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G012082F03LogY ^ 2) 5 0 q11EdgeS002G012082F03LogH6 q11EdgeS002G012082F03LogH5 q11EdgeS002G012082F03LogH6_exact hBridge32
theorem q11EdgeS002G012082F03LogH4_exact : hsum (q11EdgeS002G012082F03LogY ^ 2) 4 2 = q11EdgeS002G012082F03LogH4 := by
  have hBridge1 : q11EdgeS002G012082F03LogY = N3.frac (94839323639) (2293862579191) := rfl
  have hInt2 : (2293862579191 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2293862579191 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5261805532212786746214481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (94839323639 : Int) * (94839323639 : Int) * (5261805532212786746214481 : Int) = (8994497308302984202321 : Int) * 2293862579191 * 2293862579191 := rfl
  have hBridge6 : (q11EdgeS002G012082F03LogY * q11EdgeS002G012082F03LogY) = N3.frac (8994497308302984202321) (5261805532212786746214481) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G012082F03LogY ^ 2) = (q11EdgeS002G012082F03LogY * q11EdgeS002G012082F03LogY) := pow_two q11EdgeS002G012082F03LogY
  have hBridge8 : (q11EdgeS002G012082F03LogY ^ 2) = N3.frac (8994497308302984202321) (5261805532212786746214481) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G012082F03LogH4 = N3.frac (57960811330115381066180180) (520918747689065887875233619) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G012082F03LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (5261805532212786746214481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (57879860854340654208359291 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (8994497308302984202321 : Int) * (1 : Int) * (57879860854340654208359291 : Int) = (8994497308302984202321 : Int) * 5261805532212786746214481 * 11 := rfl
  have hBridge23 : ((q11EdgeS002G012082F03LogY ^ 2) * q11EdgeS002G012082F03LogH5) = N3.frac (8994497308302984202321) (57879860854340654208359291) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (57879860854340654208359291 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (520918747689065887875233619 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 57879860854340654208359291 + (8994497308302984202321 : Int) * 9) * (520918747689065887875233619 : Int) = (57960811330115381066180180 : Int) * 9 * 57879860854340654208359291 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS002G012082F03LogY ^ 2) * q11EdgeS002G012082F03LogH5)) = N3.frac (57960811330115381066180180) (520918747689065887875233619) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (520918747689065887875233619 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (520918747689065887875233619 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (57960811330115381066180180 : Int) * 520918747689065887875233619 = (57960811330115381066180180 : Int) * 520918747689065887875233619 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS002G012082F03LogY ^ 2) * q11EdgeS002G012082F03LogH5)) = q11EdgeS002G012082F03LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G012082F03LogY ^ 2) 4 1 q11EdgeS002G012082F03LogH5 q11EdgeS002G012082F03LogH4 q11EdgeS002G012082F03LogH5_exact hBridge32
theorem q11EdgeS002G012082F03LogH3_exact : hsum (q11EdgeS002G012082F03LogY ^ 2) 3 3 = q11EdgeS002G012082F03LogH3 := by
  have hBridge1 : q11EdgeS002G012082F03LogY = N3.frac (94839323639) (2293862579191) := rfl
  have hInt2 : (2293862579191 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2293862579191 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5261805532212786746214481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (94839323639 : Int) * (94839323639 : Int) * (5261805532212786746214481 : Int) = (8994497308302984202321 : Int) * 2293862579191 * 2293862579191 := rfl
  have hBridge6 : (q11EdgeS002G012082F03LogY * q11EdgeS002G012082F03LogY) = N3.frac (8994497308302984202321) (5261805532212786746214481) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G012082F03LogY ^ 2) = (q11EdgeS002G012082F03LogY * q11EdgeS002G012082F03LogY) := pow_two q11EdgeS002G012082F03LogY
  have hBridge8 : (q11EdgeS002G012082F03LogY ^ 2) = N3.frac (8994497308302984202321) (5261805532212786746214481) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G012082F03LogH3 = N3.frac (2744622446954154169428885699736381959392616077221199) (19186812038965785970680921543611754651319272290857173) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G012082F03LogH4 = N3.frac (57960811330115381066180180) (520918747689065887875233619) := rfl
  have hInt19 : (5261805532212786746214481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (520918747689065887875233619 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (2740973148423683710097274506230250664474181755836739 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (8994497308302984202321 : Int) * (57960811330115381066180180 : Int) * (2740973148423683710097274506230250664474181755836739 : Int) = (521328361495779904515884786590184988347760197780 : Int) * 5261805532212786746214481 * 520918747689065887875233619 := rfl
  have hBridge23 : ((q11EdgeS002G012082F03LogY ^ 2) * q11EdgeS002G012082F03LogH4) = N3.frac (521328361495779904515884786590184988347760197780) (2740973148423683710097274506230250664474181755836739) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2740973148423683710097274506230250664474181755836739 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (19186812038965785970680921543611754651319272290857173 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 2740973148423683710097274506230250664474181755836739 + (521328361495779904515884786590184988347760197780 : Int) * 7) * (19186812038965785970680921543611754651319272290857173 : Int) = (2744622446954154169428885699736381959392616077221199 : Int) * 7 * 2740973148423683710097274506230250664474181755836739 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS002G012082F03LogY ^ 2) * q11EdgeS002G012082F03LogH4)) = N3.frac (2744622446954154169428885699736381959392616077221199) (19186812038965785970680921543611754651319272290857173) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (19186812038965785970680921543611754651319272290857173 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (19186812038965785970680921543611754651319272290857173 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (2744622446954154169428885699736381959392616077221199 : Int) * 19186812038965785970680921543611754651319272290857173 = (2744622446954154169428885699736381959392616077221199 : Int) * 19186812038965785970680921543611754651319272290857173 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS002G012082F03LogY ^ 2) * q11EdgeS002G012082F03LogH4)) = q11EdgeS002G012082F03LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G012082F03LogY ^ 2) 3 2 q11EdgeS002G012082F03LogH4 q11EdgeS002G012082F03LogH3 q11EdgeS002G012082F03LogH4_exact hBridge32
theorem q11EdgeS002G012082F03LogH2_exact : hsum (q11EdgeS002G012082F03LogY ^ 2) 2 4 = q11EdgeS002G012082F03LogH2 := by
  have hBridge1 : q11EdgeS002G012082F03LogY = N3.frac (94839323639) (2293862579191) := rfl
  have hInt2 : (2293862579191 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2293862579191 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5261805532212786746214481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (94839323639 : Int) * (94839323639 : Int) * (5261805532212786746214481 : Int) = (8994497308302984202321 : Int) * 2293862579191 * 2293862579191 := rfl
  have hBridge6 : (q11EdgeS002G012082F03LogY * q11EdgeS002G012082F03LogY) = N3.frac (8994497308302984202321) (5261805532212786746214481) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G012082F03LogY ^ 2) = (q11EdgeS002G012082F03LogY * q11EdgeS002G012082F03LogY) := pow_two q11EdgeS002G012082F03LogY
  have hBridge8 : (q11EdgeS002G012082F03LogY ^ 2) = N3.frac (8994497308302984202321) (5261805532212786746214481) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G012082F03LogH2 = N3.frac (101080706228214256931852763239301376580168970942594534927119341019230826336608) (504786368660785357416286121099986876624312675657232856102550541168221976611065) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G012082F03LogH3 = N3.frac (2744622446954154169428885699736381959392616077221199) (19186812038965785970680921543611754651319272290857173) := rfl
  have hInt19 : (5261805532212786746214481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (19186812038965785970680921543611754651319272290857173 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (100957273732157071483257224219997375324862535131446571220510108233644395322213 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (8994497308302984202321 : Int) * (2744622446954154169428885699736381959392616077221199 : Int) * (100957273732157071483257224219997375324862535131446571220510108233644395322213 : Int) = (24686499211437089719107803860800251061287162229592741321846557117286202879 : Int) * 5261805532212786746214481 * 19186812038965785970680921543611754651319272290857173 := rfl
  have hBridge23 : ((q11EdgeS002G012082F03LogY ^ 2) * q11EdgeS002G012082F03LogH3) = N3.frac (24686499211437089719107803860800251061287162229592741321846557117286202879) (100957273732157071483257224219997375324862535131446571220510108233644395322213) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (100957273732157071483257224219997375324862535131446571220510108233644395322213 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (504786368660785357416286121099986876624312675657232856102550541168221976611065 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 100957273732157071483257224219997375324862535131446571220510108233644395322213 + (24686499211437089719107803860800251061287162229592741321846557117286202879 : Int) * 5) * (504786368660785357416286121099986876624312675657232856102550541168221976611065 : Int) = (101080706228214256931852763239301376580168970942594534927119341019230826336608 : Int) * 5 * 100957273732157071483257224219997375324862535131446571220510108233644395322213 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS002G012082F03LogY ^ 2) * q11EdgeS002G012082F03LogH3)) = N3.frac (101080706228214256931852763239301376580168970942594534927119341019230826336608) (504786368660785357416286121099986876624312675657232856102550541168221976611065) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (504786368660785357416286121099986876624312675657232856102550541168221976611065 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (504786368660785357416286121099986876624312675657232856102550541168221976611065 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (101080706228214256931852763239301376580168970942594534927119341019230826336608 : Int) * 504786368660785357416286121099986876624312675657232856102550541168221976611065 = (101080706228214256931852763239301376580168970942594534927119341019230826336608 : Int) * 504786368660785357416286121099986876624312675657232856102550541168221976611065 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS002G012082F03LogY ^ 2) * q11EdgeS002G012082F03LogH3)) = q11EdgeS002G012082F03LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G012082F03LogY ^ 2) 2 3 q11EdgeS002G012082F03LogH3 q11EdgeS002G012082F03LogH2 q11EdgeS002G012082F03LogH3_exact hBridge32
theorem q11EdgeS002G012082F03LogH1_exact : hsum (q11EdgeS002G012082F03LogY ^ 2) 1 5 = q11EdgeS002G012082F03LogH1 := by
  have hBridge1 : q11EdgeS002G012082F03LogY = N3.frac (94839323639) (2293862579191) := rfl
  have hInt2 : (2293862579191 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2293862579191 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5261805532212786746214481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (94839323639 : Int) * (94839323639 : Int) * (5261805532212786746214481 : Int) = (8994497308302984202321 : Int) * 2293862579191 * 2293862579191 := rfl
  have hBridge6 : (q11EdgeS002G012082F03LogY * q11EdgeS002G012082F03LogY) = N3.frac (8994497308302984202321) (5261805532212786746214481) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G012082F03LogY ^ 2) = (q11EdgeS002G012082F03LogY * q11EdgeS002G012082F03LogY) := pow_two q11EdgeS002G012082F03LogY
  have hBridge8 : (q11EdgeS002G012082F03LogY ^ 2) = N3.frac (8994497308302984202321) (5261805532212786746214481) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G012082F03LogH1 = N3.frac (886271739208398929170888541533137457381457881498344363852664455865149589971635173998435850423523477923) (2656087707204923674038363518044525267907040534130186822077475594630531071301532565040638046710007832265) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G012082F03LogH2 = N3.frac (101080706228214256931852763239301376580168970942594534927119341019230826336608) (504786368660785357416286121099986876624312675657232856102550541168221976611065) := rfl
  have hInt19 : (5261805532212786746214481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (504786368660785357416286121099986876624312675657232856102550541168221976611065 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (2656087707204923674038363518044525267907040534130186822077475594630531071301532565040638046710007832265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (8994497308302984202321 : Int) * (101080706228214256931852763239301376580168970942594534927119341019230826336608 : Int) * (2656087707204923674038363518044525267907040534130186822077475594630531071301532565040638046710007832265 : Int) = (909170140091037824767368851629034745777703454948756493505924321639232871124318984889834853520867168 : Int) * 5261805532212786746214481 * 504786368660785357416286121099986876624312675657232856102550541168221976611065 := rfl
  have hBridge23 : ((q11EdgeS002G012082F03LogY ^ 2) * q11EdgeS002G012082F03LogH2) = N3.frac (909170140091037824767368851629034745777703454948756493505924321639232871124318984889834853520867168) (2656087707204923674038363518044525267907040534130186822077475594630531071301532565040638046710007832265) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2656087707204923674038363518044525267907040534130186822077475594630531071301532565040638046710007832265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2656087707204923674038363518044525267907040534130186822077475594630531071301532565040638046710007832265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 2656087707204923674038363518044525267907040534130186822077475594630531071301532565040638046710007832265 + (909170140091037824767368851629034745777703454948756493505924321639232871124318984889834853520867168 : Int) * 3) * (2656087707204923674038363518044525267907040534130186822077475594630531071301532565040638046710007832265 : Int) = (886271739208398929170888541533137457381457881498344363852664455865149589971635173998435850423523477923 : Int) * 3 * 2656087707204923674038363518044525267907040534130186822077475594630531071301532565040638046710007832265 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS002G012082F03LogY ^ 2) * q11EdgeS002G012082F03LogH2)) = N3.frac (886271739208398929170888541533137457381457881498344363852664455865149589971635173998435850423523477923) (2656087707204923674038363518044525267907040534130186822077475594630531071301532565040638046710007832265) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (2656087707204923674038363518044525267907040534130186822077475594630531071301532565040638046710007832265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (2656087707204923674038363518044525267907040534130186822077475594630531071301532565040638046710007832265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (886271739208398929170888541533137457381457881498344363852664455865149589971635173998435850423523477923 : Int) * 2656087707204923674038363518044525267907040534130186822077475594630531071301532565040638046710007832265 = (886271739208398929170888541533137457381457881498344363852664455865149589971635173998435850423523477923 : Int) * 2656087707204923674038363518044525267907040534130186822077475594630531071301532565040638046710007832265 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS002G012082F03LogY ^ 2) * q11EdgeS002G012082F03LogH2)) = q11EdgeS002G012082F03LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G012082F03LogY ^ 2) 1 4 q11EdgeS002G012082F03LogH2 q11EdgeS002G012082F03LogH1 q11EdgeS002G012082F03LogH2_exact hBridge32
theorem q11EdgeS002G012082F03LogH0_exact : hsum (q11EdgeS002G012082F03LogY ^ 2) 0 6 = q11EdgeS002G012082F03LogH0 := by
  have hBridge1 : q11EdgeS002G012082F03LogY = N3.frac (94839323639) (2293862579191) := rfl
  have hInt2 : (2293862579191 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2293862579191 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5261805532212786746214481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (94839323639 : Int) * (94839323639 : Int) * (5261805532212786746214481 : Int) = (8994497308302984202321 : Int) * 2293862579191 * 2293862579191 := rfl
  have hBridge6 : (q11EdgeS002G012082F03LogY * q11EdgeS002G012082F03LogY) = N3.frac (8994497308302984202321) (5261805532212786746214481) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G012082F03LogY ^ 2) = (q11EdgeS002G012082F03LogY * q11EdgeS002G012082F03LogY) := pow_two q11EdgeS002G012082F03LogY
  have hBridge8 : (q11EdgeS002G012082F03LogY ^ 2) = N3.frac (8994497308302984202321) (5261805532212786746214481) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G012082F03LogH0 = N3.frac (13983788560585978855124604092527998406984139709196042446871166768832911917058683260962425051977303360089300232600849065370888748) (13975816991813243906569242750779672163688277004820877038334395171464641478534135312735077113020248345381004751138592349562029465) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G012082F03LogH1 = N3.frac (886271739208398929170888541533137457381457881498344363852664455865149589971635173998435850423523477923) (2656087707204923674038363518044525267907040534130186822077475594630531071301532565040638046710007832265) := rfl
  have hInt19 : (5261805532212786746214481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (2656087707204923674038363518044525267907040534130186822077475594630531071301532565040638046710007832265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (13975816991813243906569242750779672163688277004820877038334395171464641478534135312735077113020248345381004751138592349562029465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (8994497308302984202321 : Int) * (886271739208398929170888541533137457381457881498344363852664455865149589971635173998435850423523477923 : Int) * (13975816991813243906569242750779672163688277004820877038334395171464641478534135312735077113020248345381004751138592349562029465 : Int) = (7971568772734948555361341748326243295862704375165408536771597368270438524547948227347938957055014708295481462256715808859283 : Int) * 5261805532212786746214481 * 2656087707204923674038363518044525267907040534130186822077475594630531071301532565040638046710007832265 := rfl
  have hBridge23 : ((q11EdgeS002G012082F03LogY ^ 2) * q11EdgeS002G012082F03LogH1) = N3.frac (7971568772734948555361341748326243295862704375165408536771597368270438524547948227347938957055014708295481462256715808859283) (13975816991813243906569242750779672163688277004820877038334395171464641478534135312735077113020248345381004751138592349562029465) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (13975816991813243906569242750779672163688277004820877038334395171464641478534135312735077113020248345381004751138592349562029465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (13975816991813243906569242750779672163688277004820877038334395171464641478534135312735077113020248345381004751138592349562029465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 13975816991813243906569242750779672163688277004820877038334395171464641478534135312735077113020248345381004751138592349562029465 + (7971568772734948555361341748326243295862704375165408536771597368270438524547948227347938957055014708295481462256715808859283 : Int) * 1) * (13975816991813243906569242750779672163688277004820877038334395171464641478534135312735077113020248345381004751138592349562029465 : Int) = (13983788560585978855124604092527998406984139709196042446871166768832911917058683260962425051977303360089300232600849065370888748 : Int) * 1 * 13975816991813243906569242750779672163688277004820877038334395171464641478534135312735077113020248345381004751138592349562029465 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS002G012082F03LogY ^ 2) * q11EdgeS002G012082F03LogH1)) = N3.frac (13983788560585978855124604092527998406984139709196042446871166768832911917058683260962425051977303360089300232600849065370888748) (13975816991813243906569242750779672163688277004820877038334395171464641478534135312735077113020248345381004751138592349562029465) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (13975816991813243906569242750779672163688277004820877038334395171464641478534135312735077113020248345381004751138592349562029465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (13975816991813243906569242750779672163688277004820877038334395171464641478534135312735077113020248345381004751138592349562029465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (13983788560585978855124604092527998406984139709196042446871166768832911917058683260962425051977303360089300232600849065370888748 : Int) * 13975816991813243906569242750779672163688277004820877038334395171464641478534135312735077113020248345381004751138592349562029465 = (13983788560585978855124604092527998406984139709196042446871166768832911917058683260962425051977303360089300232600849065370888748 : Int) * 13975816991813243906569242750779672163688277004820877038334395171464641478534135312735077113020248345381004751138592349562029465 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS002G012082F03LogY ^ 2) * q11EdgeS002G012082F03LogH1)) = q11EdgeS002G012082F03LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G012082F03LogY ^ 2) 0 5 q11EdgeS002G012082F03LogH1 q11EdgeS002G012082F03LogH0 q11EdgeS002G012082F03LogH1_exact hBridge32
theorem q11EdgeS002G012082F03LogP0_exact : (q11EdgeS002G012082F03LogY ^ 2) ^ (0 : Nat) = q11EdgeS002G012082F03LogP0 := by
  have hBridge1 : q11EdgeS002G012082F03LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS002G012082F03LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS002G012082F03LogP1_exact : (q11EdgeS002G012082F03LogY ^ 2) ^ (1 : Nat) = q11EdgeS002G012082F03LogP1 := by
  have hBridge1 : q11EdgeS002G012082F03LogP1 = N3.frac (8994497308302984202321) (5261805532212786746214481) := rfl
  have hBridge2 : q11EdgeS002G012082F03LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS002G012082F03LogY = N3.frac (94839323639) (2293862579191) := rfl
  have hInt4 : (2293862579191 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2293862579191 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5261805532212786746214481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (94839323639 : Int) * (94839323639 : Int) * (5261805532212786746214481 : Int) = (8994497308302984202321 : Int) * 2293862579191 * 2293862579191 := rfl
  have hBridge8 : (q11EdgeS002G012082F03LogY * q11EdgeS002G012082F03LogY) = N3.frac (8994497308302984202321) (5261805532212786746214481) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G012082F03LogY ^ 2) = (q11EdgeS002G012082F03LogY * q11EdgeS002G012082F03LogY) := pow_two q11EdgeS002G012082F03LogY
  have hBridge10 : (q11EdgeS002G012082F03LogY ^ 2) = N3.frac (8994497308302984202321) (5261805532212786746214481) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5261805532212786746214481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (5261805532212786746214481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (8994497308302984202321 : Int) * (5261805532212786746214481 : Int) = (8994497308302984202321 : Int) * 1 * 5261805532212786746214481 := rfl
  have hBridge15 : (q11EdgeS002G012082F03LogP0 * (q11EdgeS002G012082F03LogY ^ 2)) = N3.frac (8994497308302984202321) (5261805532212786746214481) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (5261805532212786746214481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (5261805532212786746214481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (8994497308302984202321 : Int) * 5261805532212786746214481 = (8994497308302984202321 : Int) * 5261805532212786746214481 := rfl
  have hBridge19 : (q11EdgeS002G012082F03LogP0 * (q11EdgeS002G012082F03LogY ^ 2)) = q11EdgeS002G012082F03LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G012082F03LogY ^ 2) 0 q11EdgeS002G012082F03LogP0 q11EdgeS002G012082F03LogP1 q11EdgeS002G012082F03LogP0_exact hBridge19
theorem q11EdgeS002G012082F03LogP2_exact : (q11EdgeS002G012082F03LogY ^ 2) ^ (2 : Nat) = q11EdgeS002G012082F03LogP2 := by
  have hBridge1 : q11EdgeS002G012082F03LogP2 = N3.frac (80900981829069628048377323130592092661787041) (27686597458825087980780550567982329944183654099361) := rfl
  have hBridge2 : q11EdgeS002G012082F03LogP1 = N3.frac (8994497308302984202321) (5261805532212786746214481) := rfl
  have hBridge3 : q11EdgeS002G012082F03LogY = N3.frac (94839323639) (2293862579191) := rfl
  have hInt4 : (2293862579191 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2293862579191 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5261805532212786746214481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (94839323639 : Int) * (94839323639 : Int) * (5261805532212786746214481 : Int) = (8994497308302984202321 : Int) * 2293862579191 * 2293862579191 := rfl
  have hBridge8 : (q11EdgeS002G012082F03LogY * q11EdgeS002G012082F03LogY) = N3.frac (8994497308302984202321) (5261805532212786746214481) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G012082F03LogY ^ 2) = (q11EdgeS002G012082F03LogY * q11EdgeS002G012082F03LogY) := pow_two q11EdgeS002G012082F03LogY
  have hBridge10 : (q11EdgeS002G012082F03LogY ^ 2) = N3.frac (8994497308302984202321) (5261805532212786746214481) := hBridge9.trans hBridge8
  have hInt11 : (5261805532212786746214481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5261805532212786746214481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (27686597458825087980780550567982329944183654099361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (8994497308302984202321 : Int) * (8994497308302984202321 : Int) * (27686597458825087980780550567982329944183654099361 : Int) = (80900981829069628048377323130592092661787041 : Int) * 5261805532212786746214481 * 5261805532212786746214481 := rfl
  have hBridge15 : (q11EdgeS002G012082F03LogP1 * (q11EdgeS002G012082F03LogY ^ 2)) = N3.frac (80900981829069628048377323130592092661787041) (27686597458825087980780550567982329944183654099361) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (27686597458825087980780550567982329944183654099361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (27686597458825087980780550567982329944183654099361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (80900981829069628048377323130592092661787041 : Int) * 27686597458825087980780550567982329944183654099361 = (80900981829069628048377323130592092661787041 : Int) * 27686597458825087980780550567982329944183654099361 := rfl
  have hBridge19 : (q11EdgeS002G012082F03LogP1 * (q11EdgeS002G012082F03LogY ^ 2)) = q11EdgeS002G012082F03LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G012082F03LogY ^ 2) 1 q11EdgeS002G012082F03LogP1 q11EdgeS002G012082F03LogP2 q11EdgeS002G012082F03LogP1_exact hBridge19
theorem q11EdgeS002G012082F03LogP3_exact : (q11EdgeS002G012082F03LogY ^ 2) ^ (3 : Nat) = q11EdgeS002G012082F03LogP3 := by
  have hBridge1 : q11EdgeS002G012082F03LogP3 = N3.frac (727663663300635405072157503490162481139677802451347292255759922161) (145681491676994331144671319220775433369210007404684806956003042184191046641) := rfl
  have hBridge2 : q11EdgeS002G012082F03LogP2 = N3.frac (80900981829069628048377323130592092661787041) (27686597458825087980780550567982329944183654099361) := rfl
  have hBridge3 : q11EdgeS002G012082F03LogY = N3.frac (94839323639) (2293862579191) := rfl
  have hInt4 : (2293862579191 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2293862579191 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5261805532212786746214481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (94839323639 : Int) * (94839323639 : Int) * (5261805532212786746214481 : Int) = (8994497308302984202321 : Int) * 2293862579191 * 2293862579191 := rfl
  have hBridge8 : (q11EdgeS002G012082F03LogY * q11EdgeS002G012082F03LogY) = N3.frac (8994497308302984202321) (5261805532212786746214481) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G012082F03LogY ^ 2) = (q11EdgeS002G012082F03LogY * q11EdgeS002G012082F03LogY) := pow_two q11EdgeS002G012082F03LogY
  have hBridge10 : (q11EdgeS002G012082F03LogY ^ 2) = N3.frac (8994497308302984202321) (5261805532212786746214481) := hBridge9.trans hBridge8
  have hInt11 : (27686597458825087980780550567982329944183654099361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5261805532212786746214481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (145681491676994331144671319220775433369210007404684806956003042184191046641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (80900981829069628048377323130592092661787041 : Int) * (8994497308302984202321 : Int) * (145681491676994331144671319220775433369210007404684806956003042184191046641 : Int) = (727663663300635405072157503490162481139677802451347292255759922161 : Int) * 27686597458825087980780550567982329944183654099361 * 5261805532212786746214481 := rfl
  have hBridge15 : (q11EdgeS002G012082F03LogP2 * (q11EdgeS002G012082F03LogY ^ 2)) = N3.frac (727663663300635405072157503490162481139677802451347292255759922161) (145681491676994331144671319220775433369210007404684806956003042184191046641) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (145681491676994331144671319220775433369210007404684806956003042184191046641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (145681491676994331144671319220775433369210007404684806956003042184191046641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (727663663300635405072157503490162481139677802451347292255759922161 : Int) * 145681491676994331144671319220775433369210007404684806956003042184191046641 = (727663663300635405072157503490162481139677802451347292255759922161 : Int) * 145681491676994331144671319220775433369210007404684806956003042184191046641 := rfl
  have hBridge19 : (q11EdgeS002G012082F03LogP2 * (q11EdgeS002G012082F03LogY ^ 2)) = q11EdgeS002G012082F03LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G012082F03LogY ^ 2) 2 q11EdgeS002G012082F03LogP2 q11EdgeS002G012082F03LogP3 q11EdgeS002G012082F03LogP2_exact hBridge19
theorem q11EdgeS002G012082F03LogP4_exact : (q11EdgeS002G012082F03LogY ^ 2) ^ (4 : Nat) = q11EdgeS002G012082F03LogP4 := by
  have hBridge1 : q11EdgeS002G012082F03LogP4 = N3.frac (6544968860907454140194129951112505399734874418954786507126193545127258723321631635535681) (766547678847019819347291058598708591026562924712896629748189204799576066753689051959780100060608321) := rfl
  have hBridge2 : q11EdgeS002G012082F03LogP3 = N3.frac (727663663300635405072157503490162481139677802451347292255759922161) (145681491676994331144671319220775433369210007404684806956003042184191046641) := rfl
  have hBridge3 : q11EdgeS002G012082F03LogY = N3.frac (94839323639) (2293862579191) := rfl
  have hInt4 : (2293862579191 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2293862579191 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5261805532212786746214481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (94839323639 : Int) * (94839323639 : Int) * (5261805532212786746214481 : Int) = (8994497308302984202321 : Int) * 2293862579191 * 2293862579191 := rfl
  have hBridge8 : (q11EdgeS002G012082F03LogY * q11EdgeS002G012082F03LogY) = N3.frac (8994497308302984202321) (5261805532212786746214481) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G012082F03LogY ^ 2) = (q11EdgeS002G012082F03LogY * q11EdgeS002G012082F03LogY) := pow_two q11EdgeS002G012082F03LogY
  have hBridge10 : (q11EdgeS002G012082F03LogY ^ 2) = N3.frac (8994497308302984202321) (5261805532212786746214481) := hBridge9.trans hBridge8
  have hInt11 : (145681491676994331144671319220775433369210007404684806956003042184191046641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5261805532212786746214481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (766547678847019819347291058598708591026562924712896629748189204799576066753689051959780100060608321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (727663663300635405072157503490162481139677802451347292255759922161 : Int) * (8994497308302984202321 : Int) * (766547678847019819347291058598708591026562924712896629748189204799576066753689051959780100060608321 : Int) = (6544968860907454140194129951112505399734874418954786507126193545127258723321631635535681 : Int) * 145681491676994331144671319220775433369210007404684806956003042184191046641 * 5261805532212786746214481 := rfl
  have hBridge15 : (q11EdgeS002G012082F03LogP3 * (q11EdgeS002G012082F03LogY ^ 2)) = N3.frac (6544968860907454140194129951112505399734874418954786507126193545127258723321631635535681) (766547678847019819347291058598708591026562924712896629748189204799576066753689051959780100060608321) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (766547678847019819347291058598708591026562924712896629748189204799576066753689051959780100060608321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (766547678847019819347291058598708591026562924712896629748189204799576066753689051959780100060608321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (6544968860907454140194129951112505399734874418954786507126193545127258723321631635535681 : Int) * 766547678847019819347291058598708591026562924712896629748189204799576066753689051959780100060608321 = (6544968860907454140194129951112505399734874418954786507126193545127258723321631635535681 : Int) * 766547678847019819347291058598708591026562924712896629748189204799576066753689051959780100060608321 := rfl
  have hBridge19 : (q11EdgeS002G012082F03LogP3 * (q11EdgeS002G012082F03LogY ^ 2)) = q11EdgeS002G012082F03LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G012082F03LogY ^ 2) 3 q11EdgeS002G012082F03LogP3 q11EdgeS002G012082F03LogP4 q11EdgeS002G012082F03LogP3_exact hBridge19
theorem q11EdgeS002G012082F03LogP5_exact : (q11EdgeS002G012082F03LogY ^ 2) ^ (5 : Nat) = q11EdgeS002G012082F03LogP5 := by
  have hBridge1 : q11EdgeS002G012082F03LogP5 = N3.frac (58868704802358944870647385435553208790375229050073367582773395010360588637691374164712313293063724905318515601) (4033424817262119453555337013212026598467035210626515739779046225530921061626013077268420523238166910643868615047212799296401) := rfl
  have hBridge2 : q11EdgeS002G012082F03LogP4 = N3.frac (6544968860907454140194129951112505399734874418954786507126193545127258723321631635535681) (766547678847019819347291058598708591026562924712896629748189204799576066753689051959780100060608321) := rfl
  have hBridge3 : q11EdgeS002G012082F03LogY = N3.frac (94839323639) (2293862579191) := rfl
  have hInt4 : (2293862579191 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2293862579191 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5261805532212786746214481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (94839323639 : Int) * (94839323639 : Int) * (5261805532212786746214481 : Int) = (8994497308302984202321 : Int) * 2293862579191 * 2293862579191 := rfl
  have hBridge8 : (q11EdgeS002G012082F03LogY * q11EdgeS002G012082F03LogY) = N3.frac (8994497308302984202321) (5261805532212786746214481) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G012082F03LogY ^ 2) = (q11EdgeS002G012082F03LogY * q11EdgeS002G012082F03LogY) := pow_two q11EdgeS002G012082F03LogY
  have hBridge10 : (q11EdgeS002G012082F03LogY ^ 2) = N3.frac (8994497308302984202321) (5261805532212786746214481) := hBridge9.trans hBridge8
  have hInt11 : (766547678847019819347291058598708591026562924712896629748189204799576066753689051959780100060608321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5261805532212786746214481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4033424817262119453555337013212026598467035210626515739779046225530921061626013077268420523238166910643868615047212799296401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (6544968860907454140194129951112505399734874418954786507126193545127258723321631635535681 : Int) * (8994497308302984202321 : Int) * (4033424817262119453555337013212026598467035210626515739779046225530921061626013077268420523238166910643868615047212799296401 : Int) = (58868704802358944870647385435553208790375229050073367582773395010360588637691374164712313293063724905318515601 : Int) * 766547678847019819347291058598708591026562924712896629748189204799576066753689051959780100060608321 * 5261805532212786746214481 := rfl
  have hBridge15 : (q11EdgeS002G012082F03LogP4 * (q11EdgeS002G012082F03LogY ^ 2)) = N3.frac (58868704802358944870647385435553208790375229050073367582773395010360588637691374164712313293063724905318515601) (4033424817262119453555337013212026598467035210626515739779046225530921061626013077268420523238166910643868615047212799296401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (4033424817262119453555337013212026598467035210626515739779046225530921061626013077268420523238166910643868615047212799296401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (4033424817262119453555337013212026598467035210626515739779046225530921061626013077268420523238166910643868615047212799296401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (58868704802358944870647385435553208790375229050073367582773395010360588637691374164712313293063724905318515601 : Int) * 4033424817262119453555337013212026598467035210626515739779046225530921061626013077268420523238166910643868615047212799296401 = (58868704802358944870647385435553208790375229050073367582773395010360588637691374164712313293063724905318515601 : Int) * 4033424817262119453555337013212026598467035210626515739779046225530921061626013077268420523238166910643868615047212799296401 := rfl
  have hBridge19 : (q11EdgeS002G012082F03LogP4 * (q11EdgeS002G012082F03LogY ^ 2)) = q11EdgeS002G012082F03LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G012082F03LogY ^ 2) 4 q11EdgeS002G012082F03LogP4 q11EdgeS002G012082F03LogP5 q11EdgeS002G012082F03LogP4_exact hBridge19
theorem q11EdgeS002G012082F03LogP6_exact : (q11EdgeS002G012082F03LogY ^ 2) ^ (6 : Nat) = q11EdgeS002G012082F03LogP6 := by
  have hBridge1 : q11EdgeS002G012082F03LogP6 = N3.frac (529494406888100489254971463388074056558847256119472106001763914438301763639125596738292587585191996642885500848409413807800778909921) (21223097017234168577728233380059933581237736976797363393056906971778071806816924953659680829960923886490332582702029593128239121846105506707037382881) := rfl
  have hBridge2 : q11EdgeS002G012082F03LogP5 = N3.frac (58868704802358944870647385435553208790375229050073367582773395010360588637691374164712313293063724905318515601) (4033424817262119453555337013212026598467035210626515739779046225530921061626013077268420523238166910643868615047212799296401) := rfl
  have hBridge3 : q11EdgeS002G012082F03LogY = N3.frac (94839323639) (2293862579191) := rfl
  have hInt4 : (2293862579191 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2293862579191 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5261805532212786746214481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (94839323639 : Int) * (94839323639 : Int) * (5261805532212786746214481 : Int) = (8994497308302984202321 : Int) * 2293862579191 * 2293862579191 := rfl
  have hBridge8 : (q11EdgeS002G012082F03LogY * q11EdgeS002G012082F03LogY) = N3.frac (8994497308302984202321) (5261805532212786746214481) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G012082F03LogY ^ 2) = (q11EdgeS002G012082F03LogY * q11EdgeS002G012082F03LogY) := pow_two q11EdgeS002G012082F03LogY
  have hBridge10 : (q11EdgeS002G012082F03LogY ^ 2) = N3.frac (8994497308302984202321) (5261805532212786746214481) := hBridge9.trans hBridge8
  have hInt11 : (4033424817262119453555337013212026598467035210626515739779046225530921061626013077268420523238166910643868615047212799296401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5261805532212786746214481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (21223097017234168577728233380059933581237736976797363393056906971778071806816924953659680829960923886490332582702029593128239121846105506707037382881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (58868704802358944870647385435553208790375229050073367582773395010360588637691374164712313293063724905318515601 : Int) * (8994497308302984202321 : Int) * (21223097017234168577728233380059933581237736976797363393056906971778071806816924953659680829960923886490332582702029593128239121846105506707037382881 : Int) = (529494406888100489254971463388074056558847256119472106001763914438301763639125596738292587585191996642885500848409413807800778909921 : Int) * 4033424817262119453555337013212026598467035210626515739779046225530921061626013077268420523238166910643868615047212799296401 * 5261805532212786746214481 := rfl
  have hBridge15 : (q11EdgeS002G012082F03LogP5 * (q11EdgeS002G012082F03LogY ^ 2)) = N3.frac (529494406888100489254971463388074056558847256119472106001763914438301763639125596738292587585191996642885500848409413807800778909921) (21223097017234168577728233380059933581237736976797363393056906971778071806816924953659680829960923886490332582702029593128239121846105506707037382881) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (21223097017234168577728233380059933581237736976797363393056906971778071806816924953659680829960923886490332582702029593128239121846105506707037382881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (21223097017234168577728233380059933581237736976797363393056906971778071806816924953659680829960923886490332582702029593128239121846105506707037382881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (529494406888100489254971463388074056558847256119472106001763914438301763639125596738292587585191996642885500848409413807800778909921 : Int) * 21223097017234168577728233380059933581237736976797363393056906971778071806816924953659680829960923886490332582702029593128239121846105506707037382881 = (529494406888100489254971463388074056558847256119472106001763914438301763639125596738292587585191996642885500848409413807800778909921 : Int) * 21223097017234168577728233380059933581237736976797363393056906971778071806816924953659680829960923886490332582702029593128239121846105506707037382881 := rfl
  have hBridge19 : (q11EdgeS002G012082F03LogP5 * (q11EdgeS002G012082F03LogY ^ 2)) = q11EdgeS002G012082F03LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G012082F03LogY ^ 2) 5 q11EdgeS002G012082F03LogP5 q11EdgeS002G012082F03LogP6 q11EdgeS002G012082F03LogP5_exact hBridge19
def q11EdgeS002G012082F03LogPositive : QI := ⟨((1950793495747 : Rat) / 549755813888), ((487698373937 : Rat) / 137438953472)⟩
theorem q11EdgeS002G012082F03LogPositive_exact : logPos q11EdgeS002G012082F03LogArgument q11EdgeS002G012082F03LogK = q11EdgeS002G012082F03LogPositive := by
  refine q11LogPos082_exact q11EdgeS002G012082F03LogArgument q11EdgeS002G012082F03LogK q11EdgeS002G012082F03LogDown q11EdgeS002G012082F03LogUp q11EdgeS002G012082F03LogY q11EdgeS002G012082F03LogH0 q11EdgeS002G012082F03LogP6 q11EdgeS002G012082F03LogPositive
    q11EdgeS002G012082F03LogDown_exact q11EdgeS002G012082F03LogUp_exact q11EdgeS002G012082F03LogY_exact q11EdgeS002G012082F03LogH0_exact q11EdgeS002G012082F03LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G012082F03LogDown = N3.frac (1194350951415) (1099511627776) := rfl
  have hBridge5 : q11EdgeS002G012082F03LogUp = N3.frac (149293868927) (137438953472) := rfl
  have hBridge6 : q11EdgeS002G012082F03LogY = N3.frac (94839323639) (2293862579191) := rfl
  have hBridge7 : q11EdgeS002G012082F03LogH0 = N3.frac (13983788560585978855124604092527998406984139709196042446871166768832911917058683260962425051977303360089300232600849065370888748) (13975816991813243906569242750779672163688277004820877038334395171464641478534135312735077113020248345381004751138592349562029465) := rfl
  have hBridge8 : q11EdgeS002G012082F03LogP6 = N3.frac (529494406888100489254971463388074056558847256119472106001763914438301763639125596738292587585191996642885500848409413807800778909921) (21223097017234168577728233380059933581237736976797363393056906971778071806816924953659680829960923886490332582702029593128239121846105506707037382881) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt11 : (0 : Int) * 1099511627776 < (1194350951415 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1194350951414 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS002G012082F03LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt14 : 0 < (2293862579191 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2293862579190 rfl
  have hInt15 : (0 : Int) * 2293862579191 ≤ (94839323639 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 94839323639 rfl
  have hBridge16 : (0 : Rat) ≤ q11EdgeS002G012082F03LogY := by simpa only [hBridge1, hBridge6] using N3.le hInt13 hInt14 hInt15
  have hInt17 : (2293862579191 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (13975816991813243906569242750779672163688277004820877038334395171464641478534135312735077113020248345381004751138592349562029465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (32058603611142130599315287804535238415571418625609273344116405086742899187010431290405475374968901077343021730025796540863497567825237862815 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (94839323639 : Int) * (13983788560585978855124604092527998406984139709196042446871166768832911917058683260962425051977303360089300232600849065370888748 : Int) * (32058603611142130599315287804535238415571418625609273344116405086742899187010431290405475374968901077343021730025796540863497567825237862815 : Int) = (1326213048996759608126773021203006742588845263820434814116796048126886431616708386741607324122756870249991300700669903216900385540635513972 : Int) * 2293862579191 * 13975816991813243906569242750779672163688277004820877038334395171464641478534135312735077113020248345381004751138592349562029465 := rfl
  have hBridge21 : (q11EdgeS002G012082F03LogY * q11EdgeS002G012082F03LogH0) = N3.frac (1326213048996759608126773021203006742588845263820434814116796048126886431616708386741607324122756870249991300700669903216900385540635513972) (32058603611142130599315287804535238415571418625609273344116405086742899187010431290405475374968901077343021730025796540863497567825237862815) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (32058603611142130599315287804535238415571418625609273344116405086742899187010431290405475374968901077343021730025796540863497567825237862815 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (32058603611142130599315287804535238415571418625609273344116405086742899187010431290405475374968901077343021730025796540863497567825237862815 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2 : Int) * (1326213048996759608126773021203006742588845263820434814116796048126886431616708386741607324122756870249991300700669903216900385540635513972 : Int) * (32058603611142130599315287804535238415571418625609273344116405086742899187010431290405475374968901077343021730025796540863497567825237862815 : Int) = (2652426097993519216253546042406013485177690527640869628233592096253772863233416773483214648245513740499982601401339806433800771081271027944 : Int) * 1 * 32058603611142130599315287804535238415571418625609273344116405086742899187010431290405475374968901077343021730025796540863497567825237862815 := rfl
  have hBridge26 : ((2 : Rat) * (q11EdgeS002G012082F03LogY * q11EdgeS002G012082F03LogH0)) = N3.frac (2652426097993519216253546042406013485177690527640869628233592096253772863233416773483214648245513740499982601401339806433800771081271027944) (32058603611142130599315287804535238415571418625609273344116405086742899187010431290405475374968901077343021730025796540863497567825237862815) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge21).trans (N3.mul hInt22 hInt23 hInt24 hInt25)
  have hInt27 : (2293862579191 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (21223097017234168577728233380059933581237736976797363393056906971778071806816924953659680829960923886490332582702029593128239121846105506707037382881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (48682868062373588910920173580644258994818148667736470915766003728119797242041872970153283623080024374009954019044261914323550922054096490993712720325865250229271 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (94839323639 : Int) * (529494406888100489254971463388074056558847256119472106001763914438301763639125596738292587585191996642885500848409413807800778909921 : Int) * (48682868062373588910920173580644258994818148667736470915766003728119797242041872970153283623080024374009954019044261914323550922054096490993712720325865250229271 : Int) = (50216891419900913158406480605970994902884105571881738310934202186285605859315514872031933498266777253567219521782909474492293413874283346922519 : Int) * 2293862579191 * 21223097017234168577728233380059933581237736976797363393056906971778071806816924953659680829960923886490332582702029593128239121846105506707037382881 := rfl
  have hBridge31 : (q11EdgeS002G012082F03LogY * q11EdgeS002G012082F03LogP6) = N3.frac (50216891419900913158406480605970994902884105571881738310934202186285605859315514872031933498266777253567219521782909474492293413874283346922519) (48682868062373588910920173580644258994818148667736470915766003728119797242041872970153283623080024374009954019044261914323550922054096490993712720325865250229271) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge8).trans (N3.mul hInt27 hInt28 hInt29 hInt30)
  have hInt32 : (2293862579191 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2293862579191 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (5261805532212786746214481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (94839323639 : Int) * (94839323639 : Int) * (5261805532212786746214481 : Int) = (8994497308302984202321 : Int) * 2293862579191 * 2293862579191 := rfl
  have hBridge36 : (q11EdgeS002G012082F03LogY * q11EdgeS002G012082F03LogY) = N3.frac (8994497308302984202321) (5261805532212786746214481) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt32 hInt33 hInt34 hInt35)
  have hBridge37 : (q11EdgeS002G012082F03LogY ^ 2) = (q11EdgeS002G012082F03LogY * q11EdgeS002G012082F03LogY) := pow_two q11EdgeS002G012082F03LogY
  have hBridge38 : (q11EdgeS002G012082F03LogY ^ 2) = N3.frac (8994497308302984202321) (5261805532212786746214481) := hBridge37.trans hBridge36
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (5261805532212786746214481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (5261805532212786746214481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((1 : Int) * 5261805532212786746214481 - (8994497308302984202321 : Int) * 1) * (5261805532212786746214481 : Int) = (5252811034904483762012160 : Int) * 1 * 5261805532212786746214481 := rfl
  have hBridge43 : ((1 : Rat) - (q11EdgeS002G012082F03LogY ^ 2)) = N3.frac (5252811034904483762012160) (5261805532212786746214481) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge38).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (48682868062373588910920173580644258994818148667736470915766003728119797242041872970153283623080024374009954019044261914323550922054096490993712720325865250229271 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (5261805532212786746214481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (48599649873661216552212071759198796547411443629154288771139401202573438202977094437128274015744426176901435730557565446005421029918755995391206849015441847746560 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (5252811034904483762012160 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (50216891419900913158406480605970994902884105571881738310934202186285605859315514872031933498266777253567219521782909474492293413874283346922519 : Int) * 5261805532212786746214481 * (48599649873661216552212071759198796547411443629154288771139401202573438202977094437128274015744426176901435730557565446005421029918755995391206849015441847746560 : Int) = (50216891419900913158406480605970994902884105571881738310934202186285605859315514872031933498266777253567219521782909474492293413874283346922519 : Int) * 48682868062373588910920173580644258994818148667736470915766003728119797242041872970153283623080024374009954019044261914323550922054096490993712720325865250229271 * (5252811034904483762012160 : Int) := rfl
  have hBridge49 : ((q11EdgeS002G012082F03LogY * q11EdgeS002G012082F03LogP6) / ((1 : Rat) - (q11EdgeS002G012082F03LogY ^ 2))) = N3.frac (50216891419900913158406480605970994902884105571881738310934202186285605859315514872031933498266777253567219521782909474492293413874283346922519) (48599649873661216552212071759198796547411443629154288771139401202573438202977094437128274015744426176901435730557565446005421029918755995391206849015441847746560) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge31 hBridge43).trans (N3.div hInt44 hInt47 hInt45 hInt46 hInt48)
  have hInt50 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (48599649873661216552212071759198796547411443629154288771139401202573438202977094437128274015744426176901435730557565446005421029918755995391206849015441847746560 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (24299824936830608276106035879599398273705721814577144385569700601286719101488547218564137007872213088450717865278782723002710514959377997695603424507720923873280 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (2 : Int) * (50216891419900913158406480605970994902884105571881738310934202186285605859315514872031933498266777253567219521782909474492293413874283346922519 : Int) * (24299824936830608276106035879599398273705721814577144385569700601286719101488547218564137007872213088450717865278782723002710514959377997695603424507720923873280 : Int) = (50216891419900913158406480605970994902884105571881738310934202186285605859315514872031933498266777253567219521782909474492293413874283346922519 : Int) * 1 * 48599649873661216552212071759198796547411443629154288771139401202573438202977094437128274015744426176901435730557565446005421029918755995391206849015441847746560 := rfl
  have hBridge54 : ((2 : Rat) * ((q11EdgeS002G012082F03LogY * q11EdgeS002G012082F03LogP6) / ((1 : Rat) - (q11EdgeS002G012082F03LogY ^ 2)))) = N3.frac (50216891419900913158406480605970994902884105571881738310934202186285605859315514872031933498266777253567219521782909474492293413874283346922519) (24299824936830608276106035879599398273705721814577144385569700601286719101488547218564137007872213088450717865278782723002710514959377997695603424507720923873280) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge49).trans (N3.mul hInt50 hInt51 hInt52 hInt53)
  have hInt55 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge56 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt55
  have hBridge57 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge58 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hBridge60 : (q11EdgeS002G012082F03LogK : Rat) = (5 : Rat) := by simp only [q11EdgeS002G012082F03LogK, Int.cast_ofNat]
  have hBridge61 : (q11EdgeS002G012082F03LogK : Rat) = N3.frac (5) (1) := hBridge60.trans hBridge59
  have hInt62 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : (0 : Int) * 1 ≤ (5 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5 rfl
  have hBridge65 : (0 : Rat) ≤ (q11EdgeS002G012082F03LogK : Rat) := by simpa only [hBridge1, hBridge61] using N3.le hInt62 hInt63 hInt64
  have hInt66 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt67 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : ((149293868927 : Int) * 1099511627776 - (1194350951415 : Int) * 137438953472) * (1099511627776 : Int) = (1 : Int) * 137438953472 * 1099511627776 := rfl
  have hBridge70 : (q11EdgeS002G012082F03LogUp - q11EdgeS002G012082F03LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt66 hInt67 hInt68 hInt69)
  have hInt71 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1194350951415 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (1194350951415 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (1 : Int) * 1099511627776 * (1194350951415 : Int) = (1 : Int) * 1099511627776 * (1194350951415 : Int) := rfl
  have hBridge76 : ((q11EdgeS002G012082F03LogUp - q11EdgeS002G012082F03LogDown) / q11EdgeS002G012082F03LogDown) = N3.frac (1) (1194350951415) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge70 hBridge4).trans (N3.div hInt71 hInt74 hInt72 hInt73 hInt75)
  have hInt77 : (32058603611142130599315287804535238415571418625609273344116405086742899187010431290405475374968901077343021730025796540863497567825237862815 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt78 : (24299824936830608276106035879599398273705721814577144385569700601286719101488547218564137007872213088450717865278782723002710514959377997695603424507720923873280 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (5613259560407870511780494288187461001226021739167320353066600838897232112443854407488315648818481223432115826879398809013626128955616317467684391061283533414727680 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : ((2652426097993519216253546042406013485177690527640869628233592096253772863233416773483214648245513740499982601401339806433800771081271027944 : Int) * 24299824936830608276106035879599398273705721814577144385569700601286719101488547218564137007872213088450717865278782723002710514959377997695603424507720923873280 - (50216891419900913158406480605970994902884105571881738310934202186285605859315514872031933498266777253567219521782909474492293413874283346922519 : Int) * 32058603611142130599315287804535238415571418625609273344116405086742899187010431290405475374968901077343021730025796540863497567825237862815) * (5613259560407870511780494288187461001226021739167320353066600838897232112443854407488315648818481223432115826879398809013626128955616317467684391061283533414727680 : Int) = (464423102560299966239900455565063713969416779440738439548205944754297847800688082007845935948295447692659566673766556724419056111149404184316534013998696895158079 : Int) * 32058603611142130599315287804535238415571418625609273344116405086742899187010431290405475374968901077343021730025796540863497567825237862815 * 24299824936830608276106035879599398273705721814577144385569700601286719101488547218564137007872213088450717865278782723002710514959377997695603424507720923873280 := rfl
  have hBridge81 : (((2 : Rat) * (q11EdgeS002G012082F03LogY * q11EdgeS002G012082F03LogH0)) - ((2 : Rat) * ((q11EdgeS002G012082F03LogY * q11EdgeS002G012082F03LogP6) / ((1 : Rat) - (q11EdgeS002G012082F03LogY ^ 2))))) = N3.frac (464423102560299966239900455565063713969416779440738439548205944754297847800688082007845935948295447692659566673766556724419056111149404184316534013998696895158079) (5613259560407870511780494288187461001226021739167320353066600838897232112443854407488315648818481223432115826879398809013626128955616317467684391061283533414727680) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge26 hBridge54).trans (N3.sub hInt77 hInt78 hInt79 hInt80)
  have hInt82 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt83 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (5 : Int) * (693147180559945309417 : Int) * (200000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge86 : ((q11EdgeS002G012082F03LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge57).trans (N3.mul hInt82 hInt83 hInt84 hInt85)
  have hInt87 : (5613259560407870511780494288187461001226021739167320353066600838897232112443854407488315648818481223432115826879398809013626128955616317467684391061283533414727680 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (107064429481656465755090604556798191093941149504991919576007859018273012398602569722906411148423790424959484613025642566940805987465216016153037854409857433600000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : ((464423102560299966239900455565063713969416779440738439548205944754297847800688082007845935948295447692659566673766556724419056111149404184316534013998696895158079 : Int) * 200000000000000000000 + (693147180559945309417 : Int) * 5613259560407870511780494288187461001226021739167320353066600838897232112443854407488315648818481223432115826879398809013626128955616317467684391061283533414727680) * (107064429481656465755090604556798191093941149504991919576007859018273012398602569722906411148423790424959484613025642566940805987465216016153037854409857433600000000000000000000 : Int) = (379915204864495606392317289582944647306252087158374471462666852536272984471395550875655045925064448283508348397472153023243438314266953258398247293598391151160956839277186332931 : Int) * 5613259560407870511780494288187461001226021739167320353066600838897232112443854407488315648818481223432115826879398809013626128955616317467684391061283533414727680 * 200000000000000000000 := rfl
  have hBridge91 : ((((2 : Rat) * (q11EdgeS002G012082F03LogY * q11EdgeS002G012082F03LogH0)) - ((2 : Rat) * ((q11EdgeS002G012082F03LogY * q11EdgeS002G012082F03LogP6) / ((1 : Rat) - (q11EdgeS002G012082F03LogY ^ 2))))) + ((q11EdgeS002G012082F03LogK : Rat) * L2.lo)) = N3.frac (379915204864495606392317289582944647306252087158374471462666852536272984471395550875655045925064448283508348397472153023243438314266953258398247293598391151160956839277186332931) (107064429481656465755090604556798191093941149504991919576007859018273012398602569722906411148423790424959484613025642566940805987465216016153037854409857433600000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge81 hBridge86).trans (N3.add hInt87 hInt88 hInt89 hInt90)
  have hInt92 : (32058603611142130599315287804535238415571418625609273344116405086742899187010431290405475374968901077343021730025796540863497567825237862815 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (24299824936830608276106035879599398273705721814577144385569700601286719101488547218564137007872213088450717865278782723002710514959377997695603424507720923873280 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (5613259560407870511780494288187461001226021739167320353066600838897232112443854407488315648818481223432115826879398809013626128955616317467684391061283533414727680 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : ((2652426097993519216253546042406013485177690527640869628233592096253772863233416773483214648245513740499982601401339806433800771081271027944 : Int) * 24299824936830608276106035879599398273705721814577144385569700601286719101488547218564137007872213088450717865278782723002710514959377997695603424507720923873280 + (50216891419900913158406480605970994902884105571881738310934202186285605859315514872031933498266777253567219521782909474492293413874283346922519 : Int) * 32058603611142130599315287804535238415571418625609273344116405086742899187010431290405475374968901077343021730025796540863497567825237862815) * (5613259560407870511780494288187461001226021739167320353066600838897232112443854407488315648818481223432115826879398809013626128955616317467684391061283533414727680 : Int) = (464423102560299989440104291559285593153210819399338084680662718963660947452289492071795842952063318571412842873017647872474475174853581399756091223917603173361857 : Int) * 32058603611142130599315287804535238415571418625609273344116405086742899187010431290405475374968901077343021730025796540863497567825237862815 * 24299824936830608276106035879599398273705721814577144385569700601286719101488547218564137007872213088450717865278782723002710514959377997695603424507720923873280 := rfl
  have hBridge96 : (((2 : Rat) * (q11EdgeS002G012082F03LogY * q11EdgeS002G012082F03LogH0)) + ((2 : Rat) * ((q11EdgeS002G012082F03LogY * q11EdgeS002G012082F03LogP6) / ((1 : Rat) - (q11EdgeS002G012082F03LogY ^ 2))))) = N3.frac (464423102560299989440104291559285593153210819399338084680662718963660947452289492071795842952063318571412842873017647872474475174853581399756091223917603173361857) (5613259560407870511780494288187461001226021739167320353066600838897232112443854407488315648818481223432115826879398809013626128955616317467684391061283533414727680) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge26 hBridge54).trans (N3.add hInt92 hInt93 hInt94 hInt95)
  have hInt97 : (5613259560407870511780494288187461001226021739167320353066600838897232112443854407488315648818481223432115826879398809013626128955616317467684391061283533414727680 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1194350951415 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (5613259560407870511780494288187461001226021739167320353066600838897232112443854407488315648818481223432115826879398809013626128955616317467684391061283533414727680 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : ((464423102560299989440104291559285593153210819399338084680662718963660947452289492071795842952063318571412842873017647872474475174853581399756091223917603173361857 : Int) * 1194350951415 + (1 : Int) * 5613259560407870511780494288187461001226021739167320353066600838897232112443854407488315648818481223432115826879398809013626128955616317467684391061283533414727680) * (5613259560407870511780494288187461001226021739167320353066600838897232112443854407488315648818481223432115826879398809013626128955616317467684391061283533414727680 : Int) = (464423102564999830432199282992051717223211680906732375032426075877574274858869504280211750464490722358158861591541293991873835597402356641278777123496017577568449 : Int) * 5613259560407870511780494288187461001226021739167320353066600838897232112443854407488315648818481223432115826879398809013626128955616317467684391061283533414727680 * 1194350951415 := rfl
  have hBridge101 : ((((2 : Rat) * (q11EdgeS002G012082F03LogY * q11EdgeS002G012082F03LogH0)) + ((2 : Rat) * ((q11EdgeS002G012082F03LogY * q11EdgeS002G012082F03LogP6) / ((1 : Rat) - (q11EdgeS002G012082F03LogY ^ 2))))) + ((q11EdgeS002G012082F03LogUp - q11EdgeS002G012082F03LogDown) / q11EdgeS002G012082F03LogDown)) = N3.frac (464423102564999830432199282992051717223211680906732375032426075877574274858869504280211750464490722358158861591541293991873835597402356641278777123496017577568449) (5613259560407870511780494288187461001226021739167320353066600838897232112443854407488315648818481223432115826879398809013626128955616317467684391061283533414727680) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge96 hBridge76).trans (N3.add hInt97 hInt98 hInt99 hInt100)
  have hInt102 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (5 : Int) * (693147180559945309418 : Int) * (100000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge106 : ((q11EdgeS002G012082F03LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge58).trans (N3.mul hInt102 hInt103 hInt104 hInt105)
  have hInt107 : (5613259560407870511780494288187461001226021739167320353066600838897232112443854407488315648818481223432115826879398809013626128955616317467684391061283533414727680 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (107064429481656465755090604556798191093941149504991919576007859018273012398602569722906411148423790424959484613025642566940805987465216016153037854409857433600000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : ((464423102564999830432199282992051717223211680906732375032426075877574274858869504280211750464490722358158861591541293991873835597402356641278777123496017577568449 : Int) * 100000000000000000000 + (346573590279972654709 : Int) * 5613259560407870511780494288187461001226021739167320353066600838897232112443854407488315648818481223432115826879398809013626128955616317467684391061283533414727680) * (107064429481656465755090604556798191093941149504991919576007859018273012398602569722906411148423790424959484613025642566940805987465216016153037854409857433600000000000000000000 : Int) = (379915204864585249188268467661196054086737190248792929266208994256455651799724912342384247720230741364848010437455275722687548395379813871306236294954046864618995015914958276349 : Int) * 5613259560407870511780494288187461001226021739167320353066600838897232112443854407488315648818481223432115826879398809013626128955616317467684391061283533414727680 * 100000000000000000000 := rfl
  have hBridge111 : (((((2 : Rat) * (q11EdgeS002G012082F03LogY * q11EdgeS002G012082F03LogH0)) + ((2 : Rat) * ((q11EdgeS002G012082F03LogY * q11EdgeS002G012082F03LogP6) / ((1 : Rat) - (q11EdgeS002G012082F03LogY ^ 2))))) + ((q11EdgeS002G012082F03LogUp - q11EdgeS002G012082F03LogDown) / q11EdgeS002G012082F03LogDown)) + ((q11EdgeS002G012082F03LogK : Rat) * L2.hi)) = N3.frac (379915204864585249188268467661196054086737190248792929266208994256455651799724912342384247720230741364848010437455275722687548395379813871306236294954046864618995015914958276349) (107064429481656465755090604556798191093941149504991919576007859018273012398602569722906411148423790424959484613025642566940805987465216016153037854409857433600000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge101 hBridge106).trans (N3.add hInt107 hInt108 hInt109 hInt110)
  have hInt112 : 0 < (107064429481656465755090604556798191093941149504991919576007859018273012398602569722906411148423790424959484613025642566940805987465216016153037854409857433600000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt113 : (3901586991494 : Int) * 107064429481656465755090604556798191093941149504991919576007859018273012398602569722906411148423790424959484613025642566940805987465216016153037854409857433600000000000000000000 ≤ (379915204864495606392317289582944647306252087158374471462666852536272984471395550875655045925064448283508348397472153023243438314266953258398247293598391151160956839277186332931 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 56509608580185081867935691492291704632250594743983916152164424641332318683903825032249265653993944414426426790989688212749189910208954374101193850862256732939156182224083091456 rfl
  have hInt114 : (379915204864495606392317289582944647306252087158374471462666852536272984471395550875655045925064448283508348397472153023243438314266953258398247293598391151160956839277186332931 : Int) * 1099511627776 < ((3901586991494 : Int)+1) * 107064429481656465755090604556798191093941149504991919576007859018273012398602569722906411148423790424959484613025642566940805987465216016153037854409857433600000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 50554820901471383887154913064506486461690554761008003423843434376940693714698744690657145494429846010533057822035954354191616077256261642051844003547600700660843817775916908543 rfl
  have hBridge115 : (rdn ((((2 : Rat) * (q11EdgeS002G012082F03LogY * q11EdgeS002G012082F03LogH0)) - ((2 : Rat) * ((q11EdgeS002G012082F03LogY * q11EdgeS002G012082F03LogP6) / ((1 : Rat) - (q11EdgeS002G012082F03LogY ^ 2))))) + ((q11EdgeS002G012082F03LogK : Rat) * L2.lo))) = N3.frac (3901586991494) 1099511627776 := root129_rdn_cert (3901586991494 : Int) hInt112 hBridge91 hInt113 hInt114
  have hInt116 : 0 < (107064429481656465755090604556798191093941149504991919576007859018273012398602569722906411148423790424959484613025642566940805987465216016153037854409857433600000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt117 : ((3901586991496 : Int)-1) * 107064429481656465755090604556798191093941149504991919576007859018273012398602569722906411148423790424959484613025642566940805987465216016153037854409857433600000000000000000000 < (379915204864585249188268467661196054086737190248792929266208994256455651799724912342384247720230741364848010437455275722687548395379813871306236294954046864618995015914958276349 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 48008475593200247155896859908592723403476093807181857947481831855968571223416787705815088977228734321026977011292731265941149989003762153209840204534584765886800415612232269823 rfl
  have hInt118 : (379915204864585249188268467661196054086737190248792929266208994256455651799724912342384247720230741364848010437455275722687548395379813871306236294954046864618995015914958276349 : Int) * 1099511627776 ≤ (3901586991496 : Int) * 107064429481656465755090604556798191093941149504991919576007859018273012398602569722906411148423790424959484613025642566940805987465216016153037854409857433600000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 59055953888456218599193744648205467690465055697810061628526027162304441175185782017091322171195056103932507601732911300999655998461453862943197649875272667713199584387767730176 rfl
  have hBridge119 : (rup (((((2 : Rat) * (q11EdgeS002G012082F03LogY * q11EdgeS002G012082F03LogH0)) + ((2 : Rat) * ((q11EdgeS002G012082F03LogY * q11EdgeS002G012082F03LogP6) / ((1 : Rat) - (q11EdgeS002G012082F03LogY ^ 2))))) + ((q11EdgeS002G012082F03LogUp - q11EdgeS002G012082F03LogDown) / q11EdgeS002G012082F03LogDown)) + ((q11EdgeS002G012082F03LogK : Rat) * L2.hi))) = N3.frac (3901586991496) 1099511627776 := root129_rup_cert (3901586991496 : Int) hInt116 hBridge111 hInt117 hInt118
  have hBridge120 : q11EdgeS002G012082F03LogPositive.lo = N3.frac (1950793495747) (549755813888) := rfl
  have hBridge121 : q11EdgeS002G012082F03LogPositive.hi = N3.frac (487698373937) (137438953472) := rfl
  have hInt122 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt123 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (3901586991494 : Int) * 549755813888 = (1950793495747 : Int) * 1099511627776 := rfl
  have hBridge125 : (rdn ((((2 : Rat) * (q11EdgeS002G012082F03LogY * q11EdgeS002G012082F03LogH0)) - ((2 : Rat) * ((q11EdgeS002G012082F03LogY * q11EdgeS002G012082F03LogP6) / ((1 : Rat) - (q11EdgeS002G012082F03LogY ^ 2))))) + ((q11EdgeS002G012082F03LogK : Rat) * L2.lo))) = q11EdgeS002G012082F03LogPositive.lo := by simpa only [hBridge115, hBridge120] using N3.eq hInt122 hInt123 hInt124
  have hInt126 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt127 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (3901586991496 : Int) * 137438953472 = (487698373937 : Int) * 1099511627776 := rfl
  have hBridge129 : (rup (((((2 : Rat) * (q11EdgeS002G012082F03LogY * q11EdgeS002G012082F03LogH0)) + ((2 : Rat) * ((q11EdgeS002G012082F03LogY * q11EdgeS002G012082F03LogP6) / ((1 : Rat) - (q11EdgeS002G012082F03LogY ^ 2))))) + ((q11EdgeS002G012082F03LogUp - q11EdgeS002G012082F03LogDown) / q11EdgeS002G012082F03LogDown)) + ((q11EdgeS002G012082F03LogK : Rat) * L2.hi))) = q11EdgeS002G012082F03LogPositive.hi := by simpa only [hBridge119, hBridge121] using N3.eq hInt126 hInt127 hInt128
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge65, abs_of_nonneg hBridge16]
  exact ⟨hBridge125, hBridge129⟩
def q11EdgeS002G012082F03LogValue : QI := ⟨((1950793495747 : Rat) / 549755813888), ((487698373937 : Rat) / 137438953472)⟩
theorem q11EdgeS002G012082F03LogValue_exact : logI q11EdgeS002G012082F03LogArgument = q11EdgeS002G012082F03LogValue := by
  refine q11LogI082_exact q11EdgeS002G012082F03LogArgument q11EdgeS002G012082F03LogK q11EdgeS002G012082F03LogPositive q11EdgeS002G012082F03LogValue q11EdgeS002G012082F03LogK_exact q11EdgeS002G012082F03LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G012082F03LogArgument = N3.frac (54862776760378430895017902574377780725609001) (1578322228818132263465305328127000025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (1578322228818132263465305328127000025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1578322228818132263465305328127000024999999 rfl
  have hInt7 : (0 : Int) * 1578322228818132263465305328127000025000000 < (54862776760378430895017902574377780725609001 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 54862776760378430895017902574377780725609000 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS002G012082F03LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS002G012082F03LogPositive.lo = N3.frac (1950793495747) (549755813888) := rfl
  have hBridge10 : q11EdgeS002G012082F03LogPositive.hi = N3.frac (487698373937) (137438953472) := rfl
  have hBridge11 : q11EdgeS002G012082F03LogValue.lo = N3.frac (1950793495747) (549755813888) := rfl
  have hBridge12 : q11EdgeS002G012082F03LogValue.hi = N3.frac (487698373937) (137438953472) := rfl
  have hInt13 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1950793495747 : Int) * 549755813888 = (1950793495747 : Int) * 549755813888 := rfl
  have hBridge16 : q11EdgeS002G012082F03LogPositive.lo = q11EdgeS002G012082F03LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (487698373937 : Int) * 137438953472 = (487698373937 : Int) * 137438953472 := rfl
  have hBridge20 : q11EdgeS002G012082F03LogPositive.hi = q11EdgeS002G012082F03LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS002G012082F03AtanMagnitude : Rat := ((7404147120550502679501 : Rat) / 203426098675000000000)
def q11EdgeS002G012082F03AtanReduced : Rat := ((203426098675000000000 : Rat) / 7404147120550502679501)
def q11EdgeS002G012082F03AtanRatio : Rat := ((203426098675000000000 : Rat) / 7404147120550502679501)
def q11EdgeS002G012082F03AtanDown : Rat := ((3776082465 : Rat) / 137438953472)
def q11EdgeS002G012082F03AtanUp : Rat := ((30208659721 : Rat) / 1099511627776)
def q11EdgeS002G012082F03AtanIndex : Nat := 0
theorem q11EdgeS002G012082F03AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS002G012082F03AtanArgument = q11EdgeS002G012082F03AtanMagnitude := by
  have hBridge1 : q11EdgeS002G012082F03AtanArgument = N3.frac (7404147120550502679501) (203426098675000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (203426098675000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 203426098674999999999 rfl
  have hInt5 : (0 : Int) * 203426098675000000000 ≤ (7404147120550502679501 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 7404147120550502679501 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS002G012082F03AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS002G012082F03AtanMagnitude = N3.frac (7404147120550502679501) (203426098675000000000) := rfl
  have hInt8 : (203426098675000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (203426098675000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (7404147120550502679501 : Int) * 203426098675000000000 = (7404147120550502679501 : Int) * 203426098675000000000 := rfl
  have hBridge11 : q11EdgeS002G012082F03AtanArgument = q11EdgeS002G012082F03AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS002G012082F03AtanReduced_exact : q11AtanPArg082 q11EdgeS002G012082F03AtanMagnitude = q11EdgeS002G012082F03AtanReduced := by
  have hBridge1 : q11EdgeS002G012082F03AtanMagnitude = N3.frac (7404147120550502679501) (203426098675000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (203426098675000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 203426098674999999999 rfl
  have hInt5 : (1 : Int) * 203426098675000000000 < (7404147120550502679501 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7200721021875502679500 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS002G012082F03AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (203426098675000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (7404147120550502679501 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (7404147120550502679501 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 203426098675000000000 * (7404147120550502679501 : Int) = (203426098675000000000 : Int) * 1 * (7404147120550502679501 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS002G012082F03AtanMagnitude) = N3.frac (203426098675000000000) (7404147120550502679501) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS002G012082F03AtanReduced = N3.frac (203426098675000000000) (7404147120550502679501) := rfl
  have hInt14 : (7404147120550502679501 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7404147120550502679501 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (203426098675000000000 : Int) * 7404147120550502679501 = (203426098675000000000 : Int) * 7404147120550502679501 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS002G012082F03AtanMagnitude) = q11EdgeS002G012082F03AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS002G012082F03AtanIndex_exact : atIdx q11EdgeS002G012082F03AtanReduced = q11EdgeS002G012082F03AtanIndex := by
  have hBridge1 : q11EdgeS002G012082F03AtanReduced = N3.frac (203426098675000000000) (7404147120550502679501) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (7404147120550502679501 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7404147120550502679500 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (203426098675000000000 : Int) * 8 < (1 : Int) * 7404147120550502679501 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5776738331150502679500 rfl
  have hBridge13 : q11EdgeS002G012082F03AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS002G012082F03AtanIndex]
theorem q11EdgeS002G012082F03AtanRatio_exact : (q11EdgeS002G012082F03AtanReduced - (q11EdgeS002G012082F03AtanIndex : Rat) / 4) / (1 + q11EdgeS002G012082F03AtanReduced * ((q11EdgeS002G012082F03AtanIndex : Rat) / 4)) = q11EdgeS002G012082F03AtanRatio := by
  have hBridge1 : q11EdgeS002G012082F03AtanReduced = N3.frac (203426098675000000000) (7404147120550502679501) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS002G012082F03AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS002G012082F03AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS002G012082F03AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS002G012082F03AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (7404147120550502679501 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7404147120550502679501 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((203426098675000000000 : Int) * 1 - (0 : Int) * 7404147120550502679501) * (7404147120550502679501 : Int) = (203426098675000000000 : Int) * 7404147120550502679501 * 1 := rfl
  have hBridge16 : (q11EdgeS002G012082F03AtanReduced - ((q11EdgeS002G012082F03AtanIndex : Rat) / (4 : Rat))) = N3.frac (203426098675000000000) (7404147120550502679501) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (7404147120550502679501 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (203426098675000000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 7404147120550502679501 * 1 := rfl
  have hBridge22 : (q11EdgeS002G012082F03AtanReduced * ((q11EdgeS002G012082F03AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS002G012082F03AtanReduced * ((q11EdgeS002G012082F03AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (7404147120550502679501 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (7404147120550502679501 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (203426098675000000000 : Int) * 1 * (7404147120550502679501 : Int) = (203426098675000000000 : Int) * 7404147120550502679501 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS002G012082F03AtanReduced - ((q11EdgeS002G012082F03AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS002G012082F03AtanReduced * ((q11EdgeS002G012082F03AtanIndex : Rat) / (4 : Rat))))) = N3.frac (203426098675000000000) (7404147120550502679501) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS002G012082F03AtanRatio = N3.frac (203426098675000000000) (7404147120550502679501) := rfl
  have hInt35 : (7404147120550502679501 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (7404147120550502679501 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (203426098675000000000 : Int) * 7404147120550502679501 = (203426098675000000000 : Int) * 7404147120550502679501 := rfl
  have hBridge38 : ((q11EdgeS002G012082F03AtanReduced - ((q11EdgeS002G012082F03AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS002G012082F03AtanReduced * ((q11EdgeS002G012082F03AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS002G012082F03AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS002G012082F03AtanDown_exact : rdn q11EdgeS002G012082F03AtanRatio = q11EdgeS002G012082F03AtanDown := by
  have hBridge1 : q11EdgeS002G012082F03AtanRatio = N3.frac (203426098675000000000) (7404147120550502679501) := rfl
  have hInt2 : 0 < (7404147120550502679501 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (30208659720 : Int) * 7404147120550502679501 ≤ (203426098675000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4742492276806071600280 rfl
  have hInt4 : (203426098675000000000 : Int) * 1099511627776 < ((30208659720 : Int)+1) * 7404147120550502679501 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2661654843744431079220 rfl
  have hBridge5 : (rdn q11EdgeS002G012082F03AtanRatio) = N3.frac (30208659720) 1099511627776 := root129_rdn_cert (30208659720 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS002G012082F03AtanDown = N3.frac (3776082465) (137438953472) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (30208659720 : Int) * 137438953472 = (3776082465 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS002G012082F03AtanRatio) = q11EdgeS002G012082F03AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS002G012082F03AtanUp_exact : rup q11EdgeS002G012082F03AtanRatio = q11EdgeS002G012082F03AtanUp := by
  have hBridge1 : q11EdgeS002G012082F03AtanRatio = N3.frac (203426098675000000000) (7404147120550502679501) := rfl
  have hInt2 : 0 < (7404147120550502679501 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((30208659721 : Int)-1) * 7404147120550502679501 < (203426098675000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4742492276806071600279 rfl
  have hInt4 : (203426098675000000000 : Int) * 1099511627776 ≤ (30208659721 : Int) * 7404147120550502679501 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2661654843744431079221 rfl
  have hBridge5 : (rup q11EdgeS002G012082F03AtanRatio) = N3.frac (30208659721) 1099511627776 := root129_rup_cert (30208659721 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS002G012082F03AtanUp = N3.frac (30208659721) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (30208659721 : Int) * 1099511627776 = (30208659721 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS002G012082F03AtanRatio) = q11EdgeS002G012082F03AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS002G012082F03AtanH0 : Rat := ((185131312536798618085551462192365139464068282979738768071932391460607687947848440257797471002213235702245981314873 : Rat) / (77 * 2 ^ 370))
def q11EdgeS002G012082F03AtanH1 : Rat := ((9798798018625739784521558072858719698471054358852146001070492829123408890194414675772708117 : Rat) / (231 * 2 ^ 296))
def q11EdgeS002G012082F03AtanH2 : Rat := ((518699313510537392814513210289603614292467230681204691979353878277533 : Rat) / (385 * 2 ^ 222))
def q11EdgeS002G012082F03AtanH3 : Rat := ((3922628215443170770198993170079765578418496391 : Rat) / (77 * 2 ^ 148))
def q11EdgeS002G012082F03AtanH4 : Rat := ((207655796057222065116599 : Rat) / (99 * 2 ^ 74))
def q11EdgeS002G012082F03AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS002G012082F03AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS002G012082F03AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS002G012082F03AtanP1 : Rat := ((14258798782480476225 : Rat) / (1 * 2 ^ 74))
def q11EdgeS002G012082F03AtanP2 : Rat := ((203313342719266711147850773302790250625 : Rat) / (1 * 2 ^ 148))
def q11EdgeS002G012082F03AtanP3 : Rat := ((2899004043627515976250004932428068499233080180337103890625 : Rat) / (1 * 2 ^ 222))
def q11EdgeS002G012082F03AtanP4 : Rat := ((41336315327682002182980995440395127445641630046051963065221902123550312890625 : Rat) / (1 * 2 ^ 296))
def q11EdgeS002G012082F03AtanP5 : Rat := ((589406202666581180354065045323974064756592909052616117970468667926419663280205587154006337890625 : Rat) / (1 * 2 ^ 370))
def q11EdgeS002G012082F03AtanP6 : Rat := ((8404224444968688553785488856206821526332613058701432781634256272935000607446710248399784714874789658074511962890625 : Rat) / (1 * 2 ^ 444))
theorem q11EdgeS002G012082F03AtanH6_exact : hsum (-q11EdgeS002G012082F03AtanDown ^ 2) 6 0 = q11EdgeS002G012082F03AtanH6 := by
  have hBridge1 : q11EdgeS002G012082F03AtanDown = N3.frac (3776082465) (137438953472) := rfl
  have hInt2 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (3776082465 : Int) * (3776082465 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (14258798782480476225 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS002G012082F03AtanDown * q11EdgeS002G012082F03AtanDown) = N3.frac (14258798782480476225) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G012082F03AtanDown ^ 2) = (q11EdgeS002G012082F03AtanDown * q11EdgeS002G012082F03AtanDown) := pow_two q11EdgeS002G012082F03AtanDown
  have hBridge8 : (q11EdgeS002G012082F03AtanDown ^ 2) = N3.frac (14258798782480476225) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G012082F03AtanDown ^ 2)) = N3.frac (-14258798782480476225) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (14258798782480476225) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G012082F03AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS002G012082F03AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS002G012082F03AtanH5_exact : hsum (-q11EdgeS002G012082F03AtanDown ^ 2) 5 1 = q11EdgeS002G012082F03AtanH5 := by
  have hBridge1 : q11EdgeS002G012082F03AtanDown = N3.frac (3776082465) (137438953472) := rfl
  have hInt2 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (3776082465 : Int) * (3776082465 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (14258798782480476225 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS002G012082F03AtanDown * q11EdgeS002G012082F03AtanDown) = N3.frac (14258798782480476225) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G012082F03AtanDown ^ 2) = (q11EdgeS002G012082F03AtanDown * q11EdgeS002G012082F03AtanDown) := pow_two q11EdgeS002G012082F03AtanDown
  have hBridge8 : (q11EdgeS002G012082F03AtanDown ^ 2) = N3.frac (14258798782480476225) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G012082F03AtanDown ^ 2)) = N3.frac (-14258798782480476225) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (14258798782480476225) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G012082F03AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G012082F03AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-14258798782480476225 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS002G012082F03AtanDown ^ 2)) * q11EdgeS002G012082F03AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS002G012082F03AtanDown ^ 2)) * q11EdgeS002G012082F03AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS002G012082F03AtanDown ^ 2)) * q11EdgeS002G012082F03AtanH6)) = q11EdgeS002G012082F03AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G012082F03AtanDown ^ 2) 5 0 q11EdgeS002G012082F03AtanH6 q11EdgeS002G012082F03AtanH5 q11EdgeS002G012082F03AtanH6_exact hBridge33
private theorem root158SharedFracBridge_1f3e0f2f2b79925a : q11EdgeS002G012082F03AtanH4 = N3.frac (207655796057222065116599) (((99 * 2 ^ 74 : Nat) : Int)) := by simp only [q11EdgeS002G012082F03AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G012082F03AtanH4_exact : hsum (-q11EdgeS002G012082F03AtanDown ^ 2) 4 2 = q11EdgeS002G012082F03AtanH4 := by
  have hBridge1 : q11EdgeS002G012082F03AtanDown = N3.frac (3776082465) (137438953472) := rfl
  have hInt2 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (3776082465 : Int) * (3776082465 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (14258798782480476225 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS002G012082F03AtanDown * q11EdgeS002G012082F03AtanDown) = N3.frac (14258798782480476225) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G012082F03AtanDown ^ 2) = (q11EdgeS002G012082F03AtanDown * q11EdgeS002G012082F03AtanDown) := pow_two q11EdgeS002G012082F03AtanDown
  have hBridge8 : (q11EdgeS002G012082F03AtanDown ^ 2) = N3.frac (14258798782480476225) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G012082F03AtanDown ^ 2)) = N3.frac (-14258798782480476225) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (14258798782480476225) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G012082F03AtanH4 = N3.frac (207655796057222065116599) (((99 * 2 ^ 74 : Nat) : Int)) := root158SharedFracBridge_1f3e0f2f2b79925a
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G012082F03AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-14258798782480476225 : Int) * (1 : Int) * (((11 * 2 ^ 74 : Nat) : Int) : Int) = (-14258798782480476225 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS002G012082F03AtanDown ^ 2)) * q11EdgeS002G012082F03AtanH5) = N3.frac (-14258798782480476225) (((11 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 74 : Nat) : Int) + (-14258798782480476225 : Int) * 9) * (((99 * 2 ^ 74 : Nat) : Int) : Int) = (207655796057222065116599 : Int) * 9 * ((11 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS002G012082F03AtanDown ^ 2)) * q11EdgeS002G012082F03AtanH5)) = N3.frac (207655796057222065116599) (((99 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (207655796057222065116599 : Int) * ((99 * 2 ^ 74 : Nat) : Int) = (207655796057222065116599 : Int) * ((99 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS002G012082F03AtanDown ^ 2)) * q11EdgeS002G012082F03AtanH5)) = q11EdgeS002G012082F03AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G012082F03AtanDown ^ 2) 4 1 q11EdgeS002G012082F03AtanH5 q11EdgeS002G012082F03AtanH4 q11EdgeS002G012082F03AtanH5_exact hBridge33
private theorem root158SharedFracBridge_ca963d7099de5eae : q11EdgeS002G012082F03AtanH3 = N3.frac (3922628215443170770198993170079765578418496391) (((77 * 2 ^ 148 : Nat) : Int)) := by simp only [q11EdgeS002G012082F03AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G012082F03AtanH3_exact : hsum (-q11EdgeS002G012082F03AtanDown ^ 2) 3 3 = q11EdgeS002G012082F03AtanH3 := by
  have hBridge1 : q11EdgeS002G012082F03AtanDown = N3.frac (3776082465) (137438953472) := rfl
  have hInt2 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (3776082465 : Int) * (3776082465 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (14258798782480476225 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS002G012082F03AtanDown * q11EdgeS002G012082F03AtanDown) = N3.frac (14258798782480476225) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G012082F03AtanDown ^ 2) = (q11EdgeS002G012082F03AtanDown * q11EdgeS002G012082F03AtanDown) := pow_two q11EdgeS002G012082F03AtanDown
  have hBridge8 : (q11EdgeS002G012082F03AtanDown ^ 2) = N3.frac (14258798782480476225) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G012082F03AtanDown ^ 2)) = N3.frac (-14258798782480476225) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (14258798782480476225) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G012082F03AtanH3 = N3.frac (3922628215443170770198993170079765578418496391) (((77 * 2 ^ 148 : Nat) : Int)) := root158SharedFracBridge_ca963d7099de5eae
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G012082F03AtanH4 = N3.frac (207655796057222065116599) (((99 * 2 ^ 74 : Nat) : Int)) := root158SharedFracBridge_1f3e0f2f2b79925a
  have hInt20 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((11 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-14258798782480476225 : Int) * (207655796057222065116599 : Int) * (((11 * 2 ^ 148 : Nat) : Int) : Int) = (-328991356888414673041892272335149519150975 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * ((99 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G012082F03AtanDown ^ 2)) * q11EdgeS002G012082F03AtanH4) = N3.frac (-328991356888414673041892272335149519150975) (((11 * 2 ^ 148 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((77 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 148 : Nat) : Int) + (-328991356888414673041892272335149519150975 : Int) * 7) * (((77 * 2 ^ 148 : Nat) : Int) : Int) = (3922628215443170770198993170079765578418496391 : Int) * 7 * ((11 * 2 ^ 148 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS002G012082F03AtanDown ^ 2)) * q11EdgeS002G012082F03AtanH4)) = N3.frac (3922628215443170770198993170079765578418496391) (((77 * 2 ^ 148 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((77 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt31 : (((77 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt32 : (3922628215443170770198993170079765578418496391 : Int) * ((77 * 2 ^ 148 : Nat) : Int) = (3922628215443170770198993170079765578418496391 : Int) * ((77 * 2 ^ 148 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS002G012082F03AtanDown ^ 2)) * q11EdgeS002G012082F03AtanH4)) = q11EdgeS002G012082F03AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G012082F03AtanDown ^ 2) 3 2 q11EdgeS002G012082F03AtanH4 q11EdgeS002G012082F03AtanH3 q11EdgeS002G012082F03AtanH4_exact hBridge33
private theorem root158SharedFracBridge_f5c679bb75fa29c4 : q11EdgeS002G012082F03AtanH2 = N3.frac (518699313510537392814513210289603614292467230681204691979353878277533) (((385 * 2 ^ 222 : Nat) : Int)) := by simp only [q11EdgeS002G012082F03AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G012082F03AtanH2_exact : hsum (-q11EdgeS002G012082F03AtanDown ^ 2) 2 4 = q11EdgeS002G012082F03AtanH2 := by
  have hBridge1 : q11EdgeS002G012082F03AtanDown = N3.frac (3776082465) (137438953472) := rfl
  have hInt2 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (3776082465 : Int) * (3776082465 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (14258798782480476225 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS002G012082F03AtanDown * q11EdgeS002G012082F03AtanDown) = N3.frac (14258798782480476225) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G012082F03AtanDown ^ 2) = (q11EdgeS002G012082F03AtanDown * q11EdgeS002G012082F03AtanDown) := pow_two q11EdgeS002G012082F03AtanDown
  have hBridge8 : (q11EdgeS002G012082F03AtanDown ^ 2) = N3.frac (14258798782480476225) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G012082F03AtanDown ^ 2)) = N3.frac (-14258798782480476225) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (14258798782480476225) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G012082F03AtanH2 = N3.frac (518699313510537392814513210289603614292467230681204691979353878277533) (((385 * 2 ^ 222 : Nat) : Int)) := root158SharedFracBridge_f5c679bb75fa29c4
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G012082F03AtanH3 = N3.frac (3922628215443170770198993170079765578418496391) (((77 * 2 ^ 148 : Nat) : Int)) := root158SharedFracBridge_ca963d7099de5eae
  have hInt20 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((77 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt22 : (((77 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt23 : (-14258798782480476225 : Int) * (3922628215443170770198993170079765578418496391 : Int) * (((77 * 2 ^ 222 : Nat) : Int) : Int) = (-55931966422484646565366027104855235009559890540265656378123803975 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * ((77 * 2 ^ 148 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G012082F03AtanDown ^ 2)) * q11EdgeS002G012082F03AtanH3) = N3.frac (-55931966422484646565366027104855235009559890540265656378123803975) (((77 * 2 ^ 222 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((77 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt27 : (((385 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((77 * 2 ^ 222 : Nat) : Int) + (-55931966422484646565366027104855235009559890540265656378123803975 : Int) * 5) * (((385 * 2 ^ 222 : Nat) : Int) : Int) = (518699313510537392814513210289603614292467230681204691979353878277533 : Int) * 5 * ((77 * 2 ^ 222 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS002G012082F03AtanDown ^ 2)) * q11EdgeS002G012082F03AtanH3)) = N3.frac (518699313510537392814513210289603614292467230681204691979353878277533) (((385 * 2 ^ 222 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (518699313510537392814513210289603614292467230681204691979353878277533 : Int) * ((385 * 2 ^ 222 : Nat) : Int) = (518699313510537392814513210289603614292467230681204691979353878277533 : Int) * ((385 * 2 ^ 222 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS002G012082F03AtanDown ^ 2)) * q11EdgeS002G012082F03AtanH3)) = q11EdgeS002G012082F03AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G012082F03AtanDown ^ 2) 2 3 q11EdgeS002G012082F03AtanH3 q11EdgeS002G012082F03AtanH2 q11EdgeS002G012082F03AtanH3_exact hBridge33
private theorem root158SharedFracBridge_d32897e1c0f2f54e : q11EdgeS002G012082F03AtanH1 = N3.frac (9798798018625739784521558072858719698471054358852146001070492829123408890194414675772708117) (((231 * 2 ^ 296 : Nat) : Int)) := by simp only [q11EdgeS002G012082F03AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G012082F03AtanH1_exact : hsum (-q11EdgeS002G012082F03AtanDown ^ 2) 1 5 = q11EdgeS002G012082F03AtanH1 := by
  have hBridge1 : q11EdgeS002G012082F03AtanDown = N3.frac (3776082465) (137438953472) := rfl
  have hInt2 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (3776082465 : Int) * (3776082465 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (14258798782480476225 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS002G012082F03AtanDown * q11EdgeS002G012082F03AtanDown) = N3.frac (14258798782480476225) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G012082F03AtanDown ^ 2) = (q11EdgeS002G012082F03AtanDown * q11EdgeS002G012082F03AtanDown) := pow_two q11EdgeS002G012082F03AtanDown
  have hBridge8 : (q11EdgeS002G012082F03AtanDown ^ 2) = N3.frac (14258798782480476225) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G012082F03AtanDown ^ 2)) = N3.frac (-14258798782480476225) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (14258798782480476225) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G012082F03AtanH1 = N3.frac (9798798018625739784521558072858719698471054358852146001070492829123408890194414675772708117) (((231 * 2 ^ 296 : Nat) : Int)) := root158SharedFracBridge_d32897e1c0f2f54e
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G012082F03AtanH2 = N3.frac (518699313510537392814513210289603614292467230681204691979353878277533) (((385 * 2 ^ 222 : Nat) : Int)) := root158SharedFracBridge_f5c679bb75fa29c4
  have hInt20 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((385 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt22 : (((77 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt23 : (-14258798782480476225 : Int) * (518699313510537392814513210289603614292467230681204691979353878277533 : Int) * (((77 * 2 ^ 296 : Nat) : Int) : Int) = (-1479205827991501881778934203804233863045761888390735038644361131517038305547740911630585 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * ((385 * 2 ^ 222 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G012082F03AtanDown ^ 2)) * q11EdgeS002G012082F03AtanH2) = N3.frac (-1479205827991501881778934203804233863045761888390735038644361131517038305547740911630585) (((77 * 2 ^ 296 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((77 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt27 : (((231 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 231 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 230)
  have hInt28 : ((1 : Int) * ((77 * 2 ^ 296 : Nat) : Int) + (-1479205827991501881778934203804233863045761888390735038644361131517038305547740911630585 : Int) * 3) * (((231 * 2 ^ 296 : Nat) : Int) : Int) = (9798798018625739784521558072858719698471054358852146001070492829123408890194414675772708117 : Int) * 3 * ((77 * 2 ^ 296 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS002G012082F03AtanDown ^ 2)) * q11EdgeS002G012082F03AtanH2)) = N3.frac (9798798018625739784521558072858719698471054358852146001070492829123408890194414675772708117) (((231 * 2 ^ 296 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((231 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 231 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 230)
  have hInt31 : (((231 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 231 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 230)
  have hInt32 : (9798798018625739784521558072858719698471054358852146001070492829123408890194414675772708117 : Int) * ((231 * 2 ^ 296 : Nat) : Int) = (9798798018625739784521558072858719698471054358852146001070492829123408890194414675772708117 : Int) * ((231 * 2 ^ 296 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS002G012082F03AtanDown ^ 2)) * q11EdgeS002G012082F03AtanH2)) = q11EdgeS002G012082F03AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G012082F03AtanDown ^ 2) 1 4 q11EdgeS002G012082F03AtanH2 q11EdgeS002G012082F03AtanH1 q11EdgeS002G012082F03AtanH2_exact hBridge33
private theorem root158SharedFracBridge_2e0d7f613f6357e7 : q11EdgeS002G012082F03AtanH0 = N3.frac (185131312536798618085551462192365139464068282979738768071932391460607687947848440257797471002213235702245981314873) (((77 * 2 ^ 370 : Nat) : Int)) := by simp only [q11EdgeS002G012082F03AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G012082F03AtanH0_exact : hsum (-q11EdgeS002G012082F03AtanDown ^ 2) 0 6 = q11EdgeS002G012082F03AtanH0 := by
  have hBridge1 : q11EdgeS002G012082F03AtanDown = N3.frac (3776082465) (137438953472) := rfl
  have hInt2 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (3776082465 : Int) * (3776082465 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (14258798782480476225 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS002G012082F03AtanDown * q11EdgeS002G012082F03AtanDown) = N3.frac (14258798782480476225) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G012082F03AtanDown ^ 2) = (q11EdgeS002G012082F03AtanDown * q11EdgeS002G012082F03AtanDown) := pow_two q11EdgeS002G012082F03AtanDown
  have hBridge8 : (q11EdgeS002G012082F03AtanDown ^ 2) = N3.frac (14258798782480476225) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G012082F03AtanDown ^ 2)) = N3.frac (-14258798782480476225) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (14258798782480476225) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G012082F03AtanH0 = N3.frac (185131312536798618085551462192365139464068282979738768071932391460607687947848440257797471002213235702245981314873) (((77 * 2 ^ 370 : Nat) : Int)) := root158SharedFracBridge_2e0d7f613f6357e7
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G012082F03AtanH1 = N3.frac (9798798018625739784521558072858719698471054358852146001070492829123408890194414675772708117) (((231 * 2 ^ 296 : Nat) : Int)) := root158SharedFracBridge_d32897e1c0f2f54e
  have hInt20 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((231 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 231 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 230)
  have hInt22 : (((77 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt23 : (-14258798782480476225 : Int) * (9798798018625739784521558072858719698471054358852146001070492829123408890194414675772708117 : Int) * (((77 * 2 ^ 370 : Nat) : Int) : Int) = (-46573029752584267078303903280506470449534636584437093596087062763929264388206292428267622429006994416027672775 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * ((231 * 2 ^ 296 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G012082F03AtanDown ^ 2)) * q11EdgeS002G012082F03AtanH1) = N3.frac (-46573029752584267078303903280506470449534636584437093596087062763929264388206292428267622429006994416027672775) (((77 * 2 ^ 370 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((77 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt27 : (((77 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt28 : ((1 : Int) * ((77 * 2 ^ 370 : Nat) : Int) + (-46573029752584267078303903280506470449534636584437093596087062763929264388206292428267622429006994416027672775 : Int) * 1) * (((77 * 2 ^ 370 : Nat) : Int) : Int) = (185131312536798618085551462192365139464068282979738768071932391460607687947848440257797471002213235702245981314873 : Int) * 1 * ((77 * 2 ^ 370 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS002G012082F03AtanDown ^ 2)) * q11EdgeS002G012082F03AtanH1)) = N3.frac (185131312536798618085551462192365139464068282979738768071932391460607687947848440257797471002213235702245981314873) (((77 * 2 ^ 370 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((77 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt31 : (((77 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt32 : (185131312536798618085551462192365139464068282979738768071932391460607687947848440257797471002213235702245981314873 : Int) * ((77 * 2 ^ 370 : Nat) : Int) = (185131312536798618085551462192365139464068282979738768071932391460607687947848440257797471002213235702245981314873 : Int) * ((77 * 2 ^ 370 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS002G012082F03AtanDown ^ 2)) * q11EdgeS002G012082F03AtanH1)) = q11EdgeS002G012082F03AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G012082F03AtanDown ^ 2) 0 5 q11EdgeS002G012082F03AtanH1 q11EdgeS002G012082F03AtanH0 q11EdgeS002G012082F03AtanH1_exact hBridge33
theorem q11EdgeS002G012082F03AtanP0_exact : (q11EdgeS002G012082F03AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS002G012082F03AtanP0 := by
  have hBridge1 : q11EdgeS002G012082F03AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS002G012082F03AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_ac103b751ff113bb : q11EdgeS002G012082F03AtanP1 = N3.frac (14258798782480476225) (((1 * 2 ^ 74 : Nat) : Int)) := by simp only [q11EdgeS002G012082F03AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G012082F03AtanP1_exact : (q11EdgeS002G012082F03AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS002G012082F03AtanP1 := by
  have hBridge1 : q11EdgeS002G012082F03AtanP1 = N3.frac (14258798782480476225) (((1 * 2 ^ 74 : Nat) : Int)) := root158SharedFracBridge_ac103b751ff113bb
  have hBridge2 : q11EdgeS002G012082F03AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS002G012082F03AtanDown = N3.frac (3776082465) (137438953472) := rfl
  have hInt4 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (3776082465 : Int) * (3776082465 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (14258798782480476225 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge8 : (q11EdgeS002G012082F03AtanDown * q11EdgeS002G012082F03AtanDown) = N3.frac (14258798782480476225) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G012082F03AtanDown ^ 2) = (q11EdgeS002G012082F03AtanDown * q11EdgeS002G012082F03AtanDown) := pow_two q11EdgeS002G012082F03AtanDown
  have hBridge10 : (q11EdgeS002G012082F03AtanDown ^ 2) = N3.frac (14258798782480476225) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (14258798782480476225 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (14258798782480476225 : Int) * 1 * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G012082F03AtanP0 * (q11EdgeS002G012082F03AtanDown ^ 2)) = N3.frac (14258798782480476225) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (14258798782480476225 : Int) * ((1 * 2 ^ 74 : Nat) : Int) = (14258798782480476225 : Int) * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G012082F03AtanP0 * (q11EdgeS002G012082F03AtanDown ^ 2)) = q11EdgeS002G012082F03AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G012082F03AtanDown ^ 2) 0 q11EdgeS002G012082F03AtanP0 q11EdgeS002G012082F03AtanP1 q11EdgeS002G012082F03AtanP0_exact hBridge19
private theorem root158SharedFracBridge_0949ce2b5fae90db : q11EdgeS002G012082F03AtanP2 = N3.frac (203313342719266711147850773302790250625) (((1 * 2 ^ 148 : Nat) : Int)) := by simp only [q11EdgeS002G012082F03AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G012082F03AtanP2_exact : (q11EdgeS002G012082F03AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS002G012082F03AtanP2 := by
  have hBridge1 : q11EdgeS002G012082F03AtanP2 = N3.frac (203313342719266711147850773302790250625) (((1 * 2 ^ 148 : Nat) : Int)) := root158SharedFracBridge_0949ce2b5fae90db
  have hBridge2 : q11EdgeS002G012082F03AtanP1 = N3.frac (14258798782480476225) (((1 * 2 ^ 74 : Nat) : Int)) := root158SharedFracBridge_ac103b751ff113bb
  have hBridge3 : q11EdgeS002G012082F03AtanDown = N3.frac (3776082465) (137438953472) := rfl
  have hInt4 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (3776082465 : Int) * (3776082465 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (14258798782480476225 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge8 : (q11EdgeS002G012082F03AtanDown * q11EdgeS002G012082F03AtanDown) = N3.frac (14258798782480476225) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G012082F03AtanDown ^ 2) = (q11EdgeS002G012082F03AtanDown * q11EdgeS002G012082F03AtanDown) := pow_two q11EdgeS002G012082F03AtanDown
  have hBridge10 : (q11EdgeS002G012082F03AtanDown ^ 2) = N3.frac (14258798782480476225) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (14258798782480476225 : Int) * (14258798782480476225 : Int) * (((1 * 2 ^ 148 : Nat) : Int) : Int) = (203313342719266711147850773302790250625 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G012082F03AtanP1 * (q11EdgeS002G012082F03AtanDown ^ 2)) = N3.frac (203313342719266711147850773302790250625) (((1 * 2 ^ 148 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (203313342719266711147850773302790250625 : Int) * ((1 * 2 ^ 148 : Nat) : Int) = (203313342719266711147850773302790250625 : Int) * ((1 * 2 ^ 148 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G012082F03AtanP1 * (q11EdgeS002G012082F03AtanDown ^ 2)) = q11EdgeS002G012082F03AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G012082F03AtanDown ^ 2) 1 q11EdgeS002G012082F03AtanP1 q11EdgeS002G012082F03AtanP2 q11EdgeS002G012082F03AtanP1_exact hBridge19
private theorem root158SharedFracBridge_6ccea03f0bc35aaa : q11EdgeS002G012082F03AtanP3 = N3.frac (2899004043627515976250004932428068499233080180337103890625) (((1 * 2 ^ 222 : Nat) : Int)) := by simp only [q11EdgeS002G012082F03AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G012082F03AtanP3_exact : (q11EdgeS002G012082F03AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS002G012082F03AtanP3 := by
  have hBridge1 : q11EdgeS002G012082F03AtanP3 = N3.frac (2899004043627515976250004932428068499233080180337103890625) (((1 * 2 ^ 222 : Nat) : Int)) := root158SharedFracBridge_6ccea03f0bc35aaa
  have hBridge2 : q11EdgeS002G012082F03AtanP2 = N3.frac (203313342719266711147850773302790250625) (((1 * 2 ^ 148 : Nat) : Int)) := root158SharedFracBridge_0949ce2b5fae90db
  have hBridge3 : q11EdgeS002G012082F03AtanDown = N3.frac (3776082465) (137438953472) := rfl
  have hInt4 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (3776082465 : Int) * (3776082465 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (14258798782480476225 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge8 : (q11EdgeS002G012082F03AtanDown * q11EdgeS002G012082F03AtanDown) = N3.frac (14258798782480476225) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G012082F03AtanDown ^ 2) = (q11EdgeS002G012082F03AtanDown * q11EdgeS002G012082F03AtanDown) := pow_two q11EdgeS002G012082F03AtanDown
  have hBridge10 : (q11EdgeS002G012082F03AtanDown ^ 2) = N3.frac (14258798782480476225) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (203313342719266711147850773302790250625 : Int) * (14258798782480476225 : Int) * (((1 * 2 ^ 222 : Nat) : Int) : Int) = (2899004043627515976250004932428068499233080180337103890625 : Int) * ((1 * 2 ^ 148 : Nat) : Int) * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G012082F03AtanP2 * (q11EdgeS002G012082F03AtanDown ^ 2)) = N3.frac (2899004043627515976250004932428068499233080180337103890625) (((1 * 2 ^ 222 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (2899004043627515976250004932428068499233080180337103890625 : Int) * ((1 * 2 ^ 222 : Nat) : Int) = (2899004043627515976250004932428068499233080180337103890625 : Int) * ((1 * 2 ^ 222 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G012082F03AtanP2 * (q11EdgeS002G012082F03AtanDown ^ 2)) = q11EdgeS002G012082F03AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G012082F03AtanDown ^ 2) 2 q11EdgeS002G012082F03AtanP2 q11EdgeS002G012082F03AtanP3 q11EdgeS002G012082F03AtanP2_exact hBridge19
private theorem root158SharedFracBridge_c99bcee667315ca0 : q11EdgeS002G012082F03AtanP4 = N3.frac (41336315327682002182980995440395127445641630046051963065221902123550312890625) (((1 * 2 ^ 296 : Nat) : Int)) := by simp only [q11EdgeS002G012082F03AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G012082F03AtanP4_exact : (q11EdgeS002G012082F03AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS002G012082F03AtanP4 := by
  have hBridge1 : q11EdgeS002G012082F03AtanP4 = N3.frac (41336315327682002182980995440395127445641630046051963065221902123550312890625) (((1 * 2 ^ 296 : Nat) : Int)) := root158SharedFracBridge_c99bcee667315ca0
  have hBridge2 : q11EdgeS002G012082F03AtanP3 = N3.frac (2899004043627515976250004932428068499233080180337103890625) (((1 * 2 ^ 222 : Nat) : Int)) := root158SharedFracBridge_6ccea03f0bc35aaa
  have hBridge3 : q11EdgeS002G012082F03AtanDown = N3.frac (3776082465) (137438953472) := rfl
  have hInt4 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (3776082465 : Int) * (3776082465 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (14258798782480476225 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge8 : (q11EdgeS002G012082F03AtanDown * q11EdgeS002G012082F03AtanDown) = N3.frac (14258798782480476225) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G012082F03AtanDown ^ 2) = (q11EdgeS002G012082F03AtanDown * q11EdgeS002G012082F03AtanDown) := pow_two q11EdgeS002G012082F03AtanDown
  have hBridge10 : (q11EdgeS002G012082F03AtanDown ^ 2) = N3.frac (14258798782480476225) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (2899004043627515976250004932428068499233080180337103890625 : Int) * (14258798782480476225 : Int) * (((1 * 2 ^ 296 : Nat) : Int) : Int) = (41336315327682002182980995440395127445641630046051963065221902123550312890625 : Int) * ((1 * 2 ^ 222 : Nat) : Int) * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G012082F03AtanP3 * (q11EdgeS002G012082F03AtanDown ^ 2)) = N3.frac (41336315327682002182980995440395127445641630046051963065221902123550312890625) (((1 * 2 ^ 296 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (41336315327682002182980995440395127445641630046051963065221902123550312890625 : Int) * ((1 * 2 ^ 296 : Nat) : Int) = (41336315327682002182980995440395127445641630046051963065221902123550312890625 : Int) * ((1 * 2 ^ 296 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G012082F03AtanP3 * (q11EdgeS002G012082F03AtanDown ^ 2)) = q11EdgeS002G012082F03AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G012082F03AtanDown ^ 2) 3 q11EdgeS002G012082F03AtanP3 q11EdgeS002G012082F03AtanP4 q11EdgeS002G012082F03AtanP3_exact hBridge19
private theorem root158SharedFracBridge_9f5991d71e7f85d0 : q11EdgeS002G012082F03AtanP5 = N3.frac (589406202666581180354065045323974064756592909052616117970468667926419663280205587154006337890625) (((1 * 2 ^ 370 : Nat) : Int)) := by simp only [q11EdgeS002G012082F03AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G012082F03AtanP5_exact : (q11EdgeS002G012082F03AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS002G012082F03AtanP5 := by
  have hBridge1 : q11EdgeS002G012082F03AtanP5 = N3.frac (589406202666581180354065045323974064756592909052616117970468667926419663280205587154006337890625) (((1 * 2 ^ 370 : Nat) : Int)) := root158SharedFracBridge_9f5991d71e7f85d0
  have hBridge2 : q11EdgeS002G012082F03AtanP4 = N3.frac (41336315327682002182980995440395127445641630046051963065221902123550312890625) (((1 * 2 ^ 296 : Nat) : Int)) := root158SharedFracBridge_c99bcee667315ca0
  have hBridge3 : q11EdgeS002G012082F03AtanDown = N3.frac (3776082465) (137438953472) := rfl
  have hInt4 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (3776082465 : Int) * (3776082465 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (14258798782480476225 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge8 : (q11EdgeS002G012082F03AtanDown * q11EdgeS002G012082F03AtanDown) = N3.frac (14258798782480476225) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G012082F03AtanDown ^ 2) = (q11EdgeS002G012082F03AtanDown * q11EdgeS002G012082F03AtanDown) := pow_two q11EdgeS002G012082F03AtanDown
  have hBridge10 : (q11EdgeS002G012082F03AtanDown ^ 2) = N3.frac (14258798782480476225) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (41336315327682002182980995440395127445641630046051963065221902123550312890625 : Int) * (14258798782480476225 : Int) * (((1 * 2 ^ 370 : Nat) : Int) : Int) = (589406202666581180354065045323974064756592909052616117970468667926419663280205587154006337890625 : Int) * ((1 * 2 ^ 296 : Nat) : Int) * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G012082F03AtanP4 * (q11EdgeS002G012082F03AtanDown ^ 2)) = N3.frac (589406202666581180354065045323974064756592909052616117970468667926419663280205587154006337890625) (((1 * 2 ^ 370 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (589406202666581180354065045323974064756592909052616117970468667926419663280205587154006337890625 : Int) * ((1 * 2 ^ 370 : Nat) : Int) = (589406202666581180354065045323974064756592909052616117970468667926419663280205587154006337890625 : Int) * ((1 * 2 ^ 370 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G012082F03AtanP4 * (q11EdgeS002G012082F03AtanDown ^ 2)) = q11EdgeS002G012082F03AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G012082F03AtanDown ^ 2) 4 q11EdgeS002G012082F03AtanP4 q11EdgeS002G012082F03AtanP5 q11EdgeS002G012082F03AtanP4_exact hBridge19
private theorem root158SharedFracBridge_bdd1311258c879bd : q11EdgeS002G012082F03AtanP6 = N3.frac (8404224444968688553785488856206821526332613058701432781634256272935000607446710248399784714874789658074511962890625) (((1 * 2 ^ 444 : Nat) : Int)) := by simp only [q11EdgeS002G012082F03AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G012082F03AtanP6_exact : (q11EdgeS002G012082F03AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS002G012082F03AtanP6 := by
  have hBridge1 : q11EdgeS002G012082F03AtanP6 = N3.frac (8404224444968688553785488856206821526332613058701432781634256272935000607446710248399784714874789658074511962890625) (((1 * 2 ^ 444 : Nat) : Int)) := root158SharedFracBridge_bdd1311258c879bd
  have hBridge2 : q11EdgeS002G012082F03AtanP5 = N3.frac (589406202666581180354065045323974064756592909052616117970468667926419663280205587154006337890625) (((1 * 2 ^ 370 : Nat) : Int)) := root158SharedFracBridge_9f5991d71e7f85d0
  have hBridge3 : q11EdgeS002G012082F03AtanDown = N3.frac (3776082465) (137438953472) := rfl
  have hInt4 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (3776082465 : Int) * (3776082465 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (14258798782480476225 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge8 : (q11EdgeS002G012082F03AtanDown * q11EdgeS002G012082F03AtanDown) = N3.frac (14258798782480476225) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G012082F03AtanDown ^ 2) = (q11EdgeS002G012082F03AtanDown * q11EdgeS002G012082F03AtanDown) := pow_two q11EdgeS002G012082F03AtanDown
  have hBridge10 : (q11EdgeS002G012082F03AtanDown ^ 2) = N3.frac (14258798782480476225) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 444 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 444 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (589406202666581180354065045323974064756592909052616117970468667926419663280205587154006337890625 : Int) * (14258798782480476225 : Int) * (((1 * 2 ^ 444 : Nat) : Int) : Int) = (8404224444968688553785488856206821526332613058701432781634256272935000607446710248399784714874789658074511962890625 : Int) * ((1 * 2 ^ 370 : Nat) : Int) * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G012082F03AtanP5 * (q11EdgeS002G012082F03AtanDown ^ 2)) = N3.frac (8404224444968688553785488856206821526332613058701432781634256272935000607446710248399784714874789658074511962890625) (((1 * 2 ^ 444 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 444 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 444 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 444 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 444 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (8404224444968688553785488856206821526332613058701432781634256272935000607446710248399784714874789658074511962890625 : Int) * ((1 * 2 ^ 444 : Nat) : Int) = (8404224444968688553785488856206821526332613058701432781634256272935000607446710248399784714874789658074511962890625 : Int) * ((1 * 2 ^ 444 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G012082F03AtanP5 * (q11EdgeS002G012082F03AtanDown ^ 2)) = q11EdgeS002G012082F03AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G012082F03AtanDown ^ 2) 5 q11EdgeS002G012082F03AtanP5 q11EdgeS002G012082F03AtanP6 q11EdgeS002G012082F03AtanP5_exact hBridge19
def q11EdgeS002G012082F03AtanSeries : QI := ⟨((171666037187588139666945540177233900329748679092137099812879880831165332574414347513773271864934122447034585311747020944158389485095011681376135315 : Rat) / (1001 * 2 ^ 481)), ((171666037193272245632925725300502785008710161003771385483941166702463668281248405226551679983491732030920970536774934157763843538837475541085067117 : Rat) / (1001 * 2 ^ 481))⟩
def q11EdgeS002G012082F03AtanShifted : QI := ⟨((171666037187588139666945540177233900329748679092137099812879880831165332574414347513773271864934122447034585311747020944158389485095011681376135315 : Rat) / (1001 * 2 ^ 481)), ((171666037193272245632925725300502785008710161003771385483941166702463668281248405226551679983491732030920970536774934157763843538837475541085067117 : Rat) / (1001 * 2 ^ 481))⟩
def q11EdgeS002G012082F03AtanPositive : QI := ⟨((919857362475019767021075979891644780997397213404489381322938823878299502776459744489177096019135013681607359058815529123383328844644670717183905454364839377921571 : Rat) / (95462799072265625 * 2 ^ 481)), ((919857362475561845611204772474340929575572879277240987347833991541814087978384470868440819318556654405912573875547312784740762319592384965354030084200890912184797 : Rat) / (95462799072265625 * 2 ^ 481))⟩
def q11EdgeS002G012082F03AtanValue : QI := ⟨((53028367627 : Rat) / 34359738368), ((848453882033 : Rat) / 549755813888)⟩
private theorem root158SharedFracBridge_7806ba1bc754b8bc : q11EdgeS002G012082F03AtanSeries.lo = N3.frac (171666037187588139666945540177233900329748679092137099812879880831165332574414347513773271864934122447034585311747020944158389485095011681376135315) (((1001 * 2 ^ 481 : Nat) : Int)) := by simp only [q11EdgeS002G012082F03AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_a7ed93fd30641baa : q11EdgeS002G012082F03AtanSeries.hi = N3.frac (171666037193272245632925725300502785008710161003771385483941166702463668281248405226551679983491732030920970536774934157763843538837475541085067117) (((1001 * 2 ^ 481 : Nat) : Int)) := by simp only [q11EdgeS002G012082F03AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G012082F03AtanSeries_exact : atser q11EdgeS002G012082F03AtanRatio = q11EdgeS002G012082F03AtanSeries := by
  refine q11Atser082_exact q11EdgeS002G012082F03AtanRatio q11EdgeS002G012082F03AtanDown q11EdgeS002G012082F03AtanUp q11EdgeS002G012082F03AtanH0 q11EdgeS002G012082F03AtanP6 q11EdgeS002G012082F03AtanSeries
    q11EdgeS002G012082F03AtanDown_exact q11EdgeS002G012082F03AtanUp_exact q11EdgeS002G012082F03AtanH0_exact q11EdgeS002G012082F03AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G012082F03AtanDown = N3.frac (3776082465) (137438953472) := rfl
  have hBridge5 : q11EdgeS002G012082F03AtanUp = N3.frac (30208659721) (1099511627776) := rfl
  have hBridge6 : q11EdgeS002G012082F03AtanH0 = N3.frac (185131312536798618085551462192365139464068282979738768071932391460607687947848440257797471002213235702245981314873) (((77 * 2 ^ 370 : Nat) : Int)) := root158SharedFracBridge_2e0d7f613f6357e7
  have hBridge7 : q11EdgeS002G012082F03AtanP6 = N3.frac (8404224444968688553785488856206821526332613058701432781634256272935000607446710248399784714874789658074511962890625) (((1 * 2 ^ 444 : Nat) : Int)) := root158SharedFracBridge_bdd1311258c879bd
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (137438953472 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 137438953471 rfl
  have hInt10 : (0 : Int) * 137438953472 ≤ (3776082465 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3776082465 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS002G012082F03AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((77 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt14 : (((77 * 2 ^ 407 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 407 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt15 : (3776082465 : Int) * (185131312536798618085551462192365139464068282979738768071932391460607687947848440257797471002213235702245981314873 : Int) * (((77 * 2 ^ 407 : Nat) : Int) : Int) = (699071102992639928989082746239700460007547740922449512397125762059916428704062329735069109772803375526163011159809579001945 : Int) * 137438953472 * ((77 * 2 ^ 370 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS002G012082F03AtanDown * q11EdgeS002G012082F03AtanH0) = N3.frac (699071102992639928989082746239700460007547740922449512397125762059916428704062329735069109772803375526163011159809579001945) (((77 * 2 ^ 407 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 444 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 444 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (3776082465 : Int) * (8404224444968688553785488856206821526332613058701432781634256272935000607446710248399784714874789658074511962890625 : Int) * (((1 * 2 ^ 481 : Nat) : Int) : Int) = (31735044558570622321995593841375485178969115928592495997105289155546109878543870990918221371613717898418510286504019775390625 : Int) * 137438953472 * ((1 * 2 ^ 444 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS002G012082F03AtanDown * q11EdgeS002G012082F03AtanP6) = N3.frac (31735044558570622321995593841375485178969115928592495997105289155546109878543870990918221371613717898418510286504019775390625) (((1 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (31735044558570622321995593841375485178969115928592495997105289155546109878543870990918221371613717898418510286504019775390625 : Int) * 1 * (((13 * 2 ^ 481 : Nat) : Int) : Int) = (31735044558570622321995593841375485178969115928592495997105289155546109878543870990918221371613717898418510286504019775390625 : Int) * ((1 * 2 ^ 481 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS002G012082F03AtanDown * q11EdgeS002G012082F03AtanP6) / (13 : Rat)) = N3.frac (31735044558570622321995593841375485178969115928592495997105289155546109878543870990918221371613717898418510286504019775390625) (((13 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((77 * 2 ^ 407 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 407 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt30 : (((13 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((1001 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt32 : ((699071102992639928989082746239700460007547740922449512397125762059916428704062329735069109772803375526163011159809579001945 : Int) * ((13 * 2 ^ 481 : Nat) : Int) - (31735044558570622321995593841375485178969115928592495997105289155546109878543870990918221371613717898418510286504019775390625 : Int) * ((77 * 2 ^ 407 : Nat) : Int)) * (((1001 * 2 ^ 481 : Nat) : Int) : Int) = (171666037187588139666945540177233900329748679092137099812879880831165332574414347513773271864934122447034585311747020944158389485095011681376135315 : Int) * ((77 * 2 ^ 407 : Nat) : Int) * ((13 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS002G012082F03AtanDown * q11EdgeS002G012082F03AtanH0) - ((q11EdgeS002G012082F03AtanDown * q11EdgeS002G012082F03AtanP6) / (13 : Rat))) = N3.frac (171666037187588139666945540177233900329748679092137099812879880831165332574414347513773271864934122447034585311747020944158389485095011681376135315) (((1001 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((77 * 2 ^ 407 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 407 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt35 : (((13 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((1001 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt37 : ((699071102992639928989082746239700460007547740922449512397125762059916428704062329735069109772803375526163011159809579001945 : Int) * ((13 * 2 ^ 481 : Nat) : Int) + (31735044558570622321995593841375485178969115928592495997105289155546109878543870990918221371613717898418510286504019775390625 : Int) * ((77 * 2 ^ 407 : Nat) : Int)) * (((1001 * 2 ^ 481 : Nat) : Int) : Int) = (171666037187588139671832737039253776167336000543708924530441124684168576957968562043727372786229878579635991402975533500514840069216630726786291565 : Int) * ((77 * 2 ^ 407 : Nat) : Int) * ((13 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS002G012082F03AtanDown * q11EdgeS002G012082F03AtanH0) + ((q11EdgeS002G012082F03AtanDown * q11EdgeS002G012082F03AtanP6) / (13 : Rat))) = N3.frac (171666037187588139671832737039253776167336000543708924530441124684168576957968562043727372786229878579635991402975533500514840069216630726786291565) (((1001 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((30208659721 : Int) * 137438953472 - (3776082465 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 137438953472 := rfl
  have hBridge43 : (q11EdgeS002G012082F03AtanUp - q11EdgeS002G012082F03AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((1001 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((1001 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt47 : ((171666037187588139671832737039253776167336000543708924530441124684168576957968562043727372786229878579635991402975533500514840069216630726786291565 : Int) * 1099511627776 + (1 : Int) * ((1001 * 2 ^ 481 : Nat) : Int)) * (((1001 * 2 ^ 481 : Nat) : Int) : Int) = (171666037193272245632925725300502785008710161003771385483941166702463668281248405226551679983491732030920970536774934157763843538837475541085067117 : Int) * ((1001 * 2 ^ 481 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS002G012082F03AtanDown * q11EdgeS002G012082F03AtanH0) + ((q11EdgeS002G012082F03AtanDown * q11EdgeS002G012082F03AtanP6) / (13 : Rat))) + (q11EdgeS002G012082F03AtanUp - q11EdgeS002G012082F03AtanDown)) = N3.frac (171666037193272245632925725300502785008710161003771385483941166702463668281248405226551679983491732030920970536774934157763843538837475541085067117) (((1001 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS002G012082F03AtanSeries.lo = N3.frac (171666037187588139666945540177233900329748679092137099812879880831165332574414347513773271864934122447034585311747020944158389485095011681376135315) (((1001 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_7806ba1bc754b8bc
  have hBridge52 : q11EdgeS002G012082F03AtanSeries.hi = N3.frac (171666037193272245632925725300502785008710161003771385483941166702463668281248405226551679983491732030920970536774934157763843538837475541085067117) (((1001 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_a7ed93fd30641baa
  have hInt53 : (((1001 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt54 : (((1001 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt55 : (171666037187588139666945540177233900329748679092137099812879880831165332574414347513773271864934122447034585311747020944158389485095011681376135315 : Int) * ((1001 * 2 ^ 481 : Nat) : Int) = (171666037187588139666945540177233900329748679092137099812879880831165332574414347513773271864934122447034585311747020944158389485095011681376135315 : Int) * ((1001 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS002G012082F03AtanDown * q11EdgeS002G012082F03AtanH0) - ((q11EdgeS002G012082F03AtanDown * q11EdgeS002G012082F03AtanP6) / (13 : Rat))) = q11EdgeS002G012082F03AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((1001 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt58 : (((1001 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt59 : (171666037193272245632925725300502785008710161003771385483941166702463668281248405226551679983491732030920970536774934157763843538837475541085067117 : Int) * ((1001 * 2 ^ 481 : Nat) : Int) = (171666037193272245632925725300502785008710161003771385483941166702463668281248405226551679983491732030920970536774934157763843538837475541085067117 : Int) * ((1001 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS002G012082F03AtanDown * q11EdgeS002G012082F03AtanH0) + ((q11EdgeS002G012082F03AtanDown * q11EdgeS002G012082F03AtanP6) / (13 : Rat))) + (q11EdgeS002G012082F03AtanUp - q11EdgeS002G012082F03AtanDown)) = q11EdgeS002G012082F03AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_114927a887d66a70 : q11EdgeS002G012082F03AtanShifted.lo = N3.frac (171666037187588139666945540177233900329748679092137099812879880831165332574414347513773271864934122447034585311747020944158389485095011681376135315) (((1001 * 2 ^ 481 : Nat) : Int)) := by simp only [q11EdgeS002G012082F03AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_c439bdd0e0d2f93b : q11EdgeS002G012082F03AtanShifted.hi = N3.frac (171666037193272245632925725300502785008710161003771385483941166702463668281248405226551679983491732030920970536774934157763843538837475541085067117) (((1001 * 2 ^ 481 : Nat) : Int)) := by simp only [q11EdgeS002G012082F03AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G012082F03AtanShifted_exact : atanS q11EdgeS002G012082F03AtanReduced = q11EdgeS002G012082F03AtanShifted := by
  refine q11AtanS082_exact q11EdgeS002G012082F03AtanReduced q11EdgeS002G012082F03AtanRatio q11EdgeS002G012082F03AtanIndex q11EdgeS002G012082F03AtanSeries q11EdgeS002G012082F03AtanShifted
    q11EdgeS002G012082F03AtanIndex_exact q11EdgeS002G012082F03AtanRatio_exact q11EdgeS002G012082F03AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G012082F03AtanSeries.lo = N3.frac (171666037187588139666945540177233900329748679092137099812879880831165332574414347513773271864934122447034585311747020944158389485095011681376135315) (((1001 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_7806ba1bc754b8bc
  have hBridge5 : q11EdgeS002G012082F03AtanSeries.hi = N3.frac (171666037193272245632925725300502785008710161003771385483941166702463668281248405226551679983491732030920970536774934157763843538837475541085067117) (((1001 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_a7ed93fd30641baa
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((1001 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt8 : (((1001 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt9 : ((0 : Int) * ((1001 * 2 ^ 481 : Nat) : Int) + (171666037187588139666945540177233900329748679092137099812879880831165332574414347513773271864934122447034585311747020944158389485095011681376135315 : Int) * 1) * (((1001 * 2 ^ 481 : Nat) : Int) : Int) = (171666037187588139666945540177233900329748679092137099812879880831165332574414347513773271864934122447034585311747020944158389485095011681376135315 : Int) * 1 * ((1001 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS002G012082F03AtanSeries.lo) = N3.frac (171666037187588139666945540177233900329748679092137099812879880831165332574414347513773271864934122447034585311747020944158389485095011681376135315) (((1001 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1001 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt13 : (((1001 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt14 : ((0 : Int) * ((1001 * 2 ^ 481 : Nat) : Int) + (171666037193272245632925725300502785008710161003771385483941166702463668281248405226551679983491732030920970536774934157763843538837475541085067117 : Int) * 1) * (((1001 * 2 ^ 481 : Nat) : Int) : Int) = (171666037193272245632925725300502785008710161003771385483941166702463668281248405226551679983491732030920970536774934157763843538837475541085067117 : Int) * 1 * ((1001 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS002G012082F03AtanSeries.hi) = N3.frac (171666037193272245632925725300502785008710161003771385483941166702463668281248405226551679983491732030920970536774934157763843538837475541085067117) (((1001 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS002G012082F03AtanShifted.lo = N3.frac (171666037187588139666945540177233900329748679092137099812879880831165332574414347513773271864934122447034585311747020944158389485095011681376135315) (((1001 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_114927a887d66a70
  have hBridge17 : q11EdgeS002G012082F03AtanShifted.hi = N3.frac (171666037193272245632925725300502785008710161003771385483941166702463668281248405226551679983491732030920970536774934157763843538837475541085067117) (((1001 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_c439bdd0e0d2f93b
  have hInt18 : (((1001 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt19 : (((1001 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt20 : (171666037187588139666945540177233900329748679092137099812879880831165332574414347513773271864934122447034585311747020944158389485095011681376135315 : Int) * ((1001 * 2 ^ 481 : Nat) : Int) = (171666037187588139666945540177233900329748679092137099812879880831165332574414347513773271864934122447034585311747020944158389485095011681376135315 : Int) * ((1001 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS002G012082F03AtanSeries.lo) = q11EdgeS002G012082F03AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((1001 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt23 : (((1001 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt24 : (171666037193272245632925725300502785008710161003771385483941166702463668281248405226551679983491732030920970536774934157763843538837475541085067117 : Int) * ((1001 * 2 ^ 481 : Nat) : Int) = (171666037193272245632925725300502785008710161003771385483941166702463668281248405226551679983491732030920970536774934157763843538837475541085067117 : Int) * ((1001 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS002G012082F03AtanSeries.hi) = q11EdgeS002G012082F03AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS002G012082F03AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_252d26260778ccac : q11EdgeS002G012082F03AtanPositive.lo = N3.frac (919857362475019767021075979891644780997397213404489381322938823878299502776459744489177096019135013681607359058815529123383328844644670717183905454364839377921571) (((95462799072265625 * 2 ^ 481 : Nat) : Int)) := by simp only [q11EdgeS002G012082F03AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_e64bbce5cf3c9e4a : q11EdgeS002G012082F03AtanPositive.hi = N3.frac (919857362475561845611204772474340929575572879277240987347833991541814087978384470868440819318556654405912573875547312784740762319592384965354030084200890912184797) (((95462799072265625 * 2 ^ 481 : Nat) : Int)) := by simp only [q11EdgeS002G012082F03AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G012082F03AtanPositive_exact : atanP q11EdgeS002G012082F03AtanMagnitude = q11EdgeS002G012082F03AtanPositive := by
  refine q11AtanP082_exact q11EdgeS002G012082F03AtanMagnitude q11EdgeS002G012082F03AtanReduced q11EdgeS002G012082F03AtanShifted q11EdgeS002G012082F03AtanPositive
    q11EdgeS002G012082F03AtanReduced_exact q11EdgeS002G012082F03AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G012082F03AtanMagnitude = N3.frac (7404147120550502679501) (203426098675000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (203426098675000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 203426098674999999999 rfl
  have hInt7 : (1 : Int) * 203426098675000000000 < (7404147120550502679501 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7200721021875502679500 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS002G012082F03AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS002G012082F03AtanShifted.lo = N3.frac (171666037187588139666945540177233900329748679092137099812879880831165332574414347513773271864934122447034585311747020944158389485095011681376135315) (((1001 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_114927a887d66a70
  have hBridge24 : q11EdgeS002G012082F03AtanShifted.hi = N3.frac (171666037193272245632925725300502785008710161003771385483941166702463668281248405226551679983491732030920970536774934157763843538837475541085067117) (((1001 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_c439bdd0e0d2f93b
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((1001 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt32 : (((95462799072265625 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt33 : ((157079632679489661923 : Int) * ((1001 * 2 ^ 481 : Nat) : Int) - (171666037193272245632925725300502785008710161003771385483941166702463668281248405226551679983491732030920970536774934157763843538837475541085067117 : Int) * 100000000000000000000) * (((95462799072265625 * 2 ^ 481 : Nat) : Int) : Int) = (919857362475019767021075979891644780997397213404489381322938823878299502776459744489177096019135013681607359058815529123383328844644670717183905454364839377921571 : Int) * 100000000000000000000 * ((1001 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS002G012082F03AtanShifted.hi) = N3.frac (919857362475019767021075979891644780997397213404489381322938823878299502776459744489177096019135013681607359058815529123383328844644670717183905454364839377921571) (((95462799072265625 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((1001 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt42 : (((95462799072265625 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt43 : ((314159265358979323847 : Int) * ((1001 * 2 ^ 481 : Nat) : Int) - (171666037187588139666945540177233900329748679092137099812879880831165332574414347513773271864934122447034585311747020944158389485095011681376135315 : Int) * 200000000000000000000) * (((95462799072265625 * 2 ^ 481 : Nat) : Int) : Int) = (919857362475561845611204772474340929575572879277240987347833991541814087978384470868440819318556654405912573875547312784740762319592384965354030084200890912184797 : Int) * 200000000000000000000 * ((1001 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS002G012082F03AtanShifted.lo) = N3.frac (919857362475561845611204772474340929575572879277240987347833991541814087978384470868440819318556654405912573875547312784740762319592384965354030084200890912184797) (((95462799072265625 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS002G012082F03AtanPositive.lo = N3.frac (919857362475019767021075979891644780997397213404489381322938823878299502776459744489177096019135013681607359058815529123383328844644670717183905454364839377921571) (((95462799072265625 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_252d26260778ccac
  have hBridge46 : q11EdgeS002G012082F03AtanPositive.hi = N3.frac (919857362475561845611204772474340929575572879277240987347833991541814087978384470868440819318556654405912573875547312784740762319592384965354030084200890912184797) (((95462799072265625 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_e64bbce5cf3c9e4a
  have hInt47 : (((95462799072265625 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt48 : (((95462799072265625 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt49 : (919857362475019767021075979891644780997397213404489381322938823878299502776459744489177096019135013681607359058815529123383328844644670717183905454364839377921571 : Int) * ((95462799072265625 * 2 ^ 481 : Nat) : Int) = (919857362475019767021075979891644780997397213404489381322938823878299502776459744489177096019135013681607359058815529123383328844644670717183905454364839377921571 : Int) * ((95462799072265625 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS002G012082F03AtanShifted.hi) = q11EdgeS002G012082F03AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((95462799072265625 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt52 : (((95462799072265625 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt53 : (919857362475561845611204772474340929575572879277240987347833991541814087978384470868440819318556654405912573875547312784740762319592384965354030084200890912184797 : Int) * ((95462799072265625 * 2 ^ 481 : Nat) : Int) = (919857362475561845611204772474340929575572879277240987347833991541814087978384470868440819318556654405912573875547312784740762319592384965354030084200890912184797 : Int) * ((95462799072265625 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS002G012082F03AtanShifted.lo) = q11EdgeS002G012082F03AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS002G012082F03AtanValue_exact : atanI q11EdgeS002G012082F03AtanArgument = q11EdgeS002G012082F03AtanValue := by
  refine q11AtanI082_exact q11EdgeS002G012082F03AtanArgument q11EdgeS002G012082F03AtanMagnitude q11EdgeS002G012082F03AtanPositive q11EdgeS002G012082F03AtanValue
    q11EdgeS002G012082F03AtanMagnitude_exact q11EdgeS002G012082F03AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G012082F03AtanArgument = N3.frac (7404147120550502679501) (203426098675000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (203426098675000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 203426098674999999999 rfl
  have hInt7 : (0 : Int) * 203426098675000000000 ≤ (7404147120550502679501 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 7404147120550502679501 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS002G012082F03AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS002G012082F03AtanPositive.lo = N3.frac (919857362475019767021075979891644780997397213404489381322938823878299502776459744489177096019135013681607359058815529123383328844644670717183905454364839377921571) (((95462799072265625 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_252d26260778ccac
  have hBridge10 : q11EdgeS002G012082F03AtanPositive.hi = N3.frac (919857362475561845611204772474340929575572879277240987347833991541814087978384470868440819318556654405912573875547312784740762319592384965354030084200890912184797) (((95462799072265625 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_e64bbce5cf3c9e4a
  have hInt11 : 0 < ((95462799072265625 * 2 ^ 481) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 95462799072265625 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt12 : (1696907764064 : Int) * ((95462799072265625 * 2 ^ 481 : Nat) : Int) ≤ (919857362475019767021075979891644780997397213404489381322938823878299502776459744489177096019135013681607359058815529123383328844644670717183905454364839377921571 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 514513620661748677342060796341871500926312660928645366979714918000071616166290072605260141833981570985965569632847851689794278219940639975476628599329765873156096 rfl
  have hInt13 : (919857362475019767021075979891644780997397213404489381322938823878299502776459744489177096019135013681607359058815529123383328844644670717183905454364839377921571 : Int) * 1099511627776 < ((1696907764064 : Int)+1) * ((95462799072265625 * 2 ^ 481 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 81508088564155448560683273143403666930732844749080638957864449939876868361028001762344382619478257034318464724705254526320418979874647345918571400670234126843903 rfl
  have hBridge14 : (rdn q11EdgeS002G012082F03AtanPositive.lo) = N3.frac (1696907764064) 1099511627776 := root129_rdn_cert (1696907764064 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((95462799072265625 * 2 ^ 481) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 95462799072265625 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt16 : ((1696907764066 : Int)-1) * ((95462799072265625 * 2 ^ 481 : Nat) : Int) < (919857362475561845611204772474340929575572879277240987347833991541814087978384470868440819318556654405912573875547312784740762319592384965354030084200890912184797 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 514513624450872409525034140852470705291077179801653938509495770545820681126635135571201249522000132755798509170287575271072990516167113777907907045711621990121471 rfl
  have hInt17 : (919857362475561845611204772474340929575572879277240987347833991541814087978384470868440819318556654405912573875547312784740762319592384965354030084200890912184797 : Int) * 1099511627776 ≤ (1696907764066 : Int) * ((95462799072265625 * 2 ^ 481 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 81508084775031716377709928632804462565968325876072067428083597394127803400682938796403274931459695264485525187265530945041706683648173543487292954288378009878528 rfl
  have hBridge18 : (rup q11EdgeS002G012082F03AtanPositive.hi) = N3.frac (1696907764066) 1099511627776 := root129_rup_cert (1696907764066 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS002G012082F03AtanValue.lo = N3.frac (53028367627) (34359738368) := rfl
  have hBridge20 : q11EdgeS002G012082F03AtanValue.hi = N3.frac (848453882033) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1696907764064 : Int) * 34359738368 = (53028367627 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS002G012082F03AtanPositive.lo) = q11EdgeS002G012082F03AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1696907764066 : Int) * 549755813888 = (848453882033 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS002G012082F03AtanPositive.hi) = q11EdgeS002G012082F03AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS002G012082F03 : EV := ⟨⟨((5291843498673 : Rat) / 1099511627776), ((5291843498681 : Rat) / 1099511627776)⟩, ⟨((1950793495747 : Rat) / 1099511627776), ((487698373937 : Rat) / 274877906944)⟩, ⟨((53028367627 : Rat) / 34359738368), ((848453882033 : Rat) / 549755813888)⟩⟩
theorem q11EdgeS002G012082F03AtU_exact : edge q11EdgeS002G012082F03U q11EdgeS002G012082Y = q11EdgeS002G012082F03 := by
  refine q11Edge082_exact q11EdgeS002G012082F03U q11EdgeS002G012082Y q11EdgeS002G012082F03LogArgument q11EdgeS002G012082F03AtanArgument q11EdgeS002G012082F03LogValue q11EdgeS002G012082F03AtanValue q11EdgeS002G012082F03
    q11EdgeS002G012082F03LogArgument_exact q11EdgeS002G012082F03AtanArgument_exact q11EdgeS002G012082F03LogValue_exact q11EdgeS002G012082F03AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G012082F03U = N3.frac (7404147120550502679501) (1256312950191206245000) := rfl
  have hBridge5 : q11EdgeS002G012082Y = N3.frac (40685219735000000) (251262590038241249) := rfl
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
  have hInt17 : 0 < (1256312950191206245000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1256312950191206244999 rfl
  have hInt18 : (0 : Int) * 1256312950191206245000 ≤ (7404147120550502679501 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 7404147120550502679501 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS002G012082F03U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (251262590038241249 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 251262590038241248 rfl
  have hInt22 : (0 : Int) * 251262590038241249 ≤ (40685219735000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 40685219735000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS002G012082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS002G012082F03LogValue.lo = N3.frac (1950793495747) (549755813888) := rfl
  have hBridge25 : q11EdgeS002G012082F03LogValue.hi = N3.frac (487698373937) (137438953472) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (1950793495747 : Int) * (1099511627776 : Int) = (1950793495747 : Int) * 2 * 549755813888 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G012082F03LogValue.lo) = N3.frac (1950793495747) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (487698373937 : Int) * (274877906944 : Int) = (487698373937 : Int) * 2 * 137438953472 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G012082F03LogValue.hi) = N3.frac (487698373937) (274877906944) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS002G012082F03AtanValue.lo = N3.frac (53028367627) (34359738368) := rfl
  have hBridge37 : q11EdgeS002G012082F03AtanValue.hi = N3.frac (848453882033) (549755813888) := rfl
  have hInt38 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((1950793495747 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (851281867971 : Int) * 1099511627776 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G012082F03LogValue.lo) - (1 : Rat)) = N3.frac (851281867971) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (1256312950191206245000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (8798284693380904387776348160000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (7404147120550502679501 : Int) * (851281867971 : Int) * (8798284693380904387776348160000 : Int) = (40146599945951164604131541466003 : Int) * 1256312950191206245000 * 1099511627776 := rfl
  have hBridge47 : (q11EdgeS002G012082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G012082F03LogValue.lo) - (1 : Rat))) = N3.frac (40146599945951164604131541466003) (8798284693380904387776348160000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (251262590038241249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (134895575865312694226649088 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (40685219735000000 : Int) * (53028367627 : Int) * (134895575865312694226649088 : Int) = (33710481079575867481953125 : Int) * 251262590038241249 * 34359738368 := rfl
  have hBridge52 : (q11EdgeS002G012082Y * q11EdgeS002G012082F03AtanValue.lo) = N3.frac (33710481079575867481953125) (134895575865312694226649088) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (8798284693380904387776348160000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (134895575865312694226649088 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (1381330696860801988880886661120000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((40146599945951164604131541466003 : Int) * 134895575865312694226649088 + (33710481079575867481953125 : Int) * 8798284693380904387776348160000) * (1381330696860801988880886661120000 : Int) = (6648211517769189725863852010162471 : Int) * 8798284693380904387776348160000 * 134895575865312694226649088 := rfl
  have hBridge57 : ((q11EdgeS002G012082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G012082F03LogValue.lo) - (1 : Rat))) + (q11EdgeS002G012082Y * q11EdgeS002G012082F03AtanValue.lo)) = N3.frac (6648211517769189725863852010162471) (1381330696860801988880886661120000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((487698373937 : Int) * 1 - (1 : Int) * 274877906944) * (274877906944 : Int) = (212820466993 : Int) * 274877906944 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G012082F03LogValue.hi) - (1 : Rat)) = N3.frac (212820466993) (274877906944) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (1256312950191206245000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (345332674215200497220221665280000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (7404147120550502679501 : Int) * (212820466993 : Int) * (345332674215200497220221665280000 : Int) = (1575754047880434247492300628210493 : Int) * 1256312950191206245000 * 274877906944 := rfl
  have hBridge67 : (q11EdgeS002G012082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G012082F03LogValue.hi) - (1 : Rat))) = N3.frac (1575754047880434247492300628210493) (345332674215200497220221665280000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (251262590038241249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (2158329213845003107626385408 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (40685219735000000 : Int) * (848453882033 : Int) * (2158329213845003107626385408 : Int) = (539367697273849586269609375 : Int) * 251262590038241249 * 549755813888 := rfl
  have hBridge72 : (q11EdgeS002G012082Y * q11EdgeS002G012082F03AtanValue.hi) = N3.frac (539367697273849586269609375) (2158329213845003107626385408) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (345332674215200497220221665280000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (2158329213845003107626385408 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (345332674215200497220221665280000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((1575754047880434247492300628210493 : Int) * 2158329213845003107626385408 + (539367697273849586269609375 : Int) * 345332674215200497220221665280000) * (345332674215200497220221665280000 : Int) = (1662052879444250181295438128210493 : Int) * 345332674215200497220221665280000 * 2158329213845003107626385408 := rfl
  have hBridge77 : ((q11EdgeS002G012082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G012082F03LogValue.hi) - (1 : Rat))) + (q11EdgeS002G012082Y * q11EdgeS002G012082F03AtanValue.hi)) = N3.frac (1662052879444250181295438128210493) (345332674215200497220221665280000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (1381330696860801988880886661120000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (5291843498673 : Int) * 1381330696860801988880886661120000 ≤ (6648211517769189725863852010162471 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1273768833031018811670062742634496 rfl
  have hInt80 : (6648211517769189725863852010162471 : Int) * 1099511627776 < ((5291843498673 : Int)+1) * 1381330696860801988880886661120000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 107561863829783177210823918485503 rfl
  have hBridge81 : (rdn ((q11EdgeS002G012082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G012082F03LogValue.lo) - (1 : Rat))) + (q11EdgeS002G012082Y * q11EdgeS002G012082F03AtanValue.lo))) = N3.frac (5291843498673) 1099511627776 := root129_rdn_cert (5291843498673 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (345332674215200497220221665280000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((5291843498681 : Int)-1) * 345332674215200497220221665280000 < (1662052879444250181295438128210493 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 48184632396853071362662563053567 rfl
  have hInt84 : (1662052879444250181295438128210493 : Int) * 1099511627776 ≤ (5291843498681 : Int) * 345332674215200497220221665280000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 297148041818347425857559102226432 rfl
  have hBridge85 : (rup ((q11EdgeS002G012082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G012082F03LogValue.hi) - (1 : Rat))) + (q11EdgeS002G012082Y * q11EdgeS002G012082F03AtanValue.hi))) = N3.frac (5291843498681) 1099511627776 := root129_rup_cert (5291843498681 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS002G012082F03.g.lo = N3.frac (5291843498673) (1099511627776) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (5291843498673 : Int) * 1099511627776 = (5291843498673 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS002G012082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G012082F03LogValue.lo) - (1 : Rat))) + (q11EdgeS002G012082Y * q11EdgeS002G012082F03AtanValue.lo))) = q11EdgeS002G012082F03.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS002G012082F03.g.hi = N3.frac (5291843498681) (1099511627776) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (5291843498681 : Int) * 1099511627776 = (5291843498681 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS002G012082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G012082F03LogValue.hi) - (1 : Rat))) + (q11EdgeS002G012082Y * q11EdgeS002G012082F03AtanValue.hi))) = q11EdgeS002G012082F03.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS002G012082F03.l.lo = N3.frac (1950793495747) (1099511627776) := rfl
  have hInt97 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (1950793495747 : Int) * 1099511627776 = (1950793495747 : Int) * 1099511627776 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G012082F03LogValue.lo) = q11EdgeS002G012082F03.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS002G012082F03.l.hi = N3.frac (487698373937) (274877906944) := rfl
  have hInt102 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (487698373937 : Int) * 274877906944 = (487698373937 : Int) * 274877906944 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G012082F03LogValue.hi) = q11EdgeS002G012082F03.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS002G012082F03.a.lo = N3.frac (53028367627) (34359738368) := rfl
  have hInt107 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (53028367627 : Int) * 34359738368 = (53028367627 : Int) * 34359738368 := rfl
  have hBridge110 : q11EdgeS002G012082F03AtanValue.lo = q11EdgeS002G012082F03.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS002G012082F03.a.hi = N3.frac (848453882033) (549755813888) := rfl
  have hInt112 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (848453882033 : Int) * 549755813888 = (848453882033 : Int) * 549755813888 := rfl
  have hBridge115 : q11EdgeS002G012082F03AtanValue.hi = q11EdgeS002G012082F03.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS002G012082F03_exact : edge (q11EdgeS002G012082X + frequencyEdge 3) q11EdgeS002G012082Y = q11EdgeS002G012082F03 := by
  rw [q11EdgeS002G012082F03U_exact]
  exact q11EdgeS002G012082F03AtU_exact

end Li2Lean.P0.Q11Data
end
