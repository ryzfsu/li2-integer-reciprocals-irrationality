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
def q11EdgeS002G012082F02U : Rat := ((6147834170359296434501 : Rat) / 1256312950191206245000)
def q11EdgeS002G012082F02LogArgument : Rat := ((37837247163859509531253548326185131383119001 : Rat) / 1578322228818132263465305328127000025000000)
def q11EdgeS002G012082F02AtanArgument : Rat := ((6147834170359296434501 : Rat) / 203426098675000000000)
theorem q11EdgeS002G012082F02U_exact : q11EdgeS002G012082X + frequencyEdge 2 = q11EdgeS002G012082F02U := by
  have hBridge1 : q11EdgeS002G012082X = N3.frac (3007051794881280822001) (1256312950191206245000) := rfl
  have hBridge2 : frequencyEdge 2 = N3.frac (5) (2) := by simp only [frequencyEdge, frequencyEdge2Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (1256312950191206245000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1256312950191206245000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((3007051794881280822001 : Int) * 2 + (5 : Int) * 1256312950191206245000) * (1256312950191206245000 : Int) = (6147834170359296434501 : Int) * 1256312950191206245000 * 2 := rfl
  have hBridge7 : (q11EdgeS002G012082X + frequencyEdge 2) = N3.frac (6147834170359296434501) (1256312950191206245000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge2).trans (N3.add hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS002G012082F02U = N3.frac (6147834170359296434501) (1256312950191206245000) := rfl
  have hInt9 : (1256312950191206245000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1256312950191206245000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (6147834170359296434501 : Int) * 1256312950191206245000 = (6147834170359296434501 : Int) * 1256312950191206245000 := rfl
  have hBridge12 : (q11EdgeS002G012082X + frequencyEdge 2) = q11EdgeS002G012082F02U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS002G012082F02LogArgument_exact : q11EdgeS002G012082F02U ^ 2 + q11EdgeS002G012082Y ^ 2 = q11EdgeS002G012082F02LogArgument := by
  have hBridge1 : q11EdgeS002G012082F02U = N3.frac (6147834170359296434501) (1256312950191206245000) := rfl
  have hInt2 : (1256312950191206245000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1256312950191206245000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1578322228818132263465305328127000025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (6147834170359296434501 : Int) * (6147834170359296434501 : Int) * (1578322228818132263465305328127000025000000 : Int) = (37795864986237378694497923326185131383119001 : Int) * 1256312950191206245000 * 1256312950191206245000 := rfl
  have hBridge6 : (q11EdgeS002G012082F02U * q11EdgeS002G012082F02U) = N3.frac (37795864986237378694497923326185131383119001) (1578322228818132263465305328127000025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G012082F02U ^ 2) = (q11EdgeS002G012082F02U * q11EdgeS002G012082F02U) := pow_two q11EdgeS002G012082F02U
  have hBridge8 : (q11EdgeS002G012082F02U ^ 2) = N3.frac (37795864986237378694497923326185131383119001) (1578322228818132263465305328127000025000000) := hBridge7.trans hBridge6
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
  have hInt20 : ((37795864986237378694497923326185131383119001 : Int) * 63132889152725290538612213125080001 + (1655287104885233470225000000000000 : Int) * 1578322228818132263465305328127000025000000) * (1578322228818132263465305328127000025000000 : Int) = (37837247163859509531253548326185131383119001 : Int) * 1578322228818132263465305328127000025000000 * 63132889152725290538612213125080001 := rfl
  have hBridge21 : ((q11EdgeS002G012082F02U ^ 2) + (q11EdgeS002G012082Y ^ 2)) = N3.frac (37837247163859509531253548326185131383119001) (1578322228818132263465305328127000025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS002G012082F02LogArgument = N3.frac (37837247163859509531253548326185131383119001) (1578322228818132263465305328127000025000000) := rfl
  have hInt23 : (1578322228818132263465305328127000025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1578322228818132263465305328127000025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (37837247163859509531253548326185131383119001 : Int) * 1578322228818132263465305328127000025000000 = (37837247163859509531253548326185131383119001 : Int) * 1578322228818132263465305328127000025000000 := rfl
  have hBridge26 : ((q11EdgeS002G012082F02U ^ 2) + (q11EdgeS002G012082Y ^ 2)) = q11EdgeS002G012082F02LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS002G012082F02AtanArgument_exact : q11EdgeS002G012082F02U / q11EdgeS002G012082Y = q11EdgeS002G012082F02AtanArgument := by
  have hBridge1 : q11EdgeS002G012082F02U = N3.frac (6147834170359296434501) (1256312950191206245000) := rfl
  have hBridge2 : q11EdgeS002G012082Y = N3.frac (40685219735000000) (251262590038241249) := rfl
  have hInt3 : (1256312950191206245000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (251262590038241249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (203426098675000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (40685219735000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (6147834170359296434501 : Int) * 251262590038241249 * (203426098675000000000 : Int) = (6147834170359296434501 : Int) * 1256312950191206245000 * (40685219735000000 : Int) := rfl
  have hBridge8 : (q11EdgeS002G012082F02U / q11EdgeS002G012082Y) = N3.frac (6147834170359296434501) (203426098675000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS002G012082F02AtanArgument = N3.frac (6147834170359296434501) (203426098675000000000) := rfl
  have hInt10 : (203426098675000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (203426098675000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (6147834170359296434501 : Int) * 203426098675000000000 = (6147834170359296434501 : Int) * 203426098675000000000 := rfl
  have hBridge13 : (q11EdgeS002G012082F02U / q11EdgeS002G012082Y) = q11EdgeS002G012082F02AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS002G012082F02LogK : Int := 5
def q11EdgeS002G012082F02LogDown : Rat := ((823708802535 : Rat) / 1099511627776)
def q11EdgeS002G012082F02LogUp : Rat := ((102963600317 : Rat) / 137438953472)
def q11EdgeS002G012082F02LogY : Rat := ((-275802825241 : Rat) / 1923220430311)
theorem q11EdgeS002G012082F02LogK_exact : logRed q11EdgeS002G012082F02LogArgument = q11EdgeS002G012082F02LogK := by
  have hBridge1 : q11EdgeS002G012082F02LogArgument = N3.frac (37837247163859509531253548326185131383119001) (1578322228818132263465305328127000025000000) := rfl
  have hInt2 : (1578322228818132263465305328127000025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (604619378074760163207187726764884727881001 : Int) * 37837247163859509531253548326185131383119001 + (-14494589527136297904065189892366740364642278 : Int) * 1578322228818132263465305328127000025000000 = 1 := rfl
  have hBridge4 : q11EdgeS002G012082F02LogArgument.num = (37837247163859509531253548326185131383119001 : Int) ∧ q11EdgeS002G012082F02LogArgument.den = (1578322228818132263465305328127000025000000 : Nat) := N3.canonical hInt2 (604619378074760163207187726764884727881001) (-14494589527136297904065189892366740364642278) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 144 ≤ 37837247163859509531253548326185131383119001 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (37837247163859509531253548326185131383119001 : Nat) < 2 ^ (144 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 37837247163859509531253548326185131383119001 = 144 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 140 ≤ 1578322228818132263465305328127000025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (1578322228818132263465305328127000025000000 : Nat) < 2 ^ (140 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 1578322228818132263465305328127000025000000 = 140 := N3.log2 hInt8 hInt9
  have hBridge11 : (16 : Rat) = N3.frac (16) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (16 : Int)
  have hInt12 : 0 ≤ (4 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4 rfl
  have hInt13 : ((2 : Int) ^ 4) = 16 := rfl
  have hBridge14 : pow2z (4 : Int) = (16 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (4 : Int) = (16 : Rat) := hBridge14
  have hBridge16 : pow2z (4 : Int) = N3.frac (16) (1) := hBridge15.trans hBridge11
  have hInt17 : (1578322228818132263465305328127000025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (25253155661090116215444885250032000400000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (16 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (37837247163859509531253548326185131383119001 : Int) * 1 * (25253155661090116215444885250032000400000000 : Int) = (37837247163859509531253548326185131383119001 : Int) * 1578322228818132263465305328127000025000000 * (16 : Int) := rfl
  have hBridge22 : (q11EdgeS002G012082F02LogArgument / pow2z (4 : Int)) = N3.frac (37837247163859509531253548326185131383119001) (25253155661090116215444885250032000400000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt40 : 0 < (25253155661090116215444885250032000400000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 25253155661090116215444885250032000399999999 rfl
  have hInt41 : (4 : Int) * 25253155661090116215444885250032000400000000 < (37837247163859509531253548326185131383119001 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 12499118847218063731981103978427392549357002 rfl
  have hBridge42 : ((4 : Rat) / (3 : Rat)) < (q11EdgeS002G012082F02LogArgument / pow2z (4 : Int)) := by simpa only [hBridge30, hBridge22] using N3.lt hInt39 hInt40 hInt41
  have hInt43 : (144 : Int) - 140 = 4 := rfl
  have he : (Nat.log2 q11EdgeS002G012082F02LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS002G012082F02LogArgument.den : Int) = 4 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 37837247163859509531253548326185131383119001 : Int) - (Nat.log2 1578322228818132263465305328127000025000000 : Int)) = 4
    rw [hBridge7, hBridge10]
    exact hInt43
  exact root129_logRed_upper q11EdgeS002G012082F02LogArgument (4) he hBridge42
theorem q11EdgeS002G012082F02LogDown_exact : rdn (q11EdgeS002G012082F02LogArgument / pow2z q11EdgeS002G012082F02LogK) = q11EdgeS002G012082F02LogDown := by
  have hBridge1 : (32 : Rat) = N3.frac (32) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (32 : Int)
  have hInt2 : 0 ≤ (5 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5 rfl
  have hInt3 : ((2 : Int) ^ 5) = 32 := rfl
  have hBridge4 : pow2z (5 : Int) = (32 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (5 : Int) = (32 : Rat) := hBridge4
  have hBridge6 : pow2z (5 : Int) = N3.frac (32) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS002G012082F02LogK = pow2z (5 : Int) := by simp only [q11EdgeS002G012082F02LogK]
  have hBridge8 : pow2z q11EdgeS002G012082F02LogK = N3.frac (32) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G012082F02LogArgument = N3.frac (37837247163859509531253548326185131383119001) (1578322228818132263465305328127000025000000) := rfl
  have hInt10 : (1578322228818132263465305328127000025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (50506311322180232430889770500064000800000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (37837247163859509531253548326185131383119001 : Int) * 1 * (50506311322180232430889770500064000800000000 : Int) = (37837247163859509531253548326185131383119001 : Int) * 1578322228818132263465305328127000025000000 * (32 : Int) := rfl
  have hBridge15 : (q11EdgeS002G012082F02LogArgument / pow2z q11EdgeS002G012082F02LogK) = N3.frac (37837247163859509531253548326185131383119001) (50506311322180232430889770500064000800000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (50506311322180232430889770500064000800000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (823708802535 : Int) * 50506311322180232430889770500064000800000000 ≤ (37837247163859509531253548326185131383119001 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 45016882189390662711007771552313049424971776 rfl
  have hInt18 : (37837247163859509531253548326185131383119001 : Int) * 1099511627776 < ((823708802535 : Int)+1) * 50506311322180232430889770500064000800000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5489429132789569719881998947750951375028223 rfl
  have hBridge19 : (rdn (q11EdgeS002G012082F02LogArgument / pow2z q11EdgeS002G012082F02LogK)) = N3.frac (823708802535) 1099511627776 := root129_rdn_cert (823708802535 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS002G012082F02LogDown = N3.frac (823708802535) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (823708802535 : Int) * 1099511627776 = (823708802535 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS002G012082F02LogArgument / pow2z q11EdgeS002G012082F02LogK)) = q11EdgeS002G012082F02LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS002G012082F02LogUp_exact : rup (q11EdgeS002G012082F02LogArgument / pow2z q11EdgeS002G012082F02LogK) = q11EdgeS002G012082F02LogUp := by
  have hBridge1 : (32 : Rat) = N3.frac (32) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (32 : Int)
  have hInt2 : 0 ≤ (5 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5 rfl
  have hInt3 : ((2 : Int) ^ 5) = 32 := rfl
  have hBridge4 : pow2z (5 : Int) = (32 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (5 : Int) = (32 : Rat) := hBridge4
  have hBridge6 : pow2z (5 : Int) = N3.frac (32) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS002G012082F02LogK = pow2z (5 : Int) := by simp only [q11EdgeS002G012082F02LogK]
  have hBridge8 : pow2z q11EdgeS002G012082F02LogK = N3.frac (32) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G012082F02LogArgument = N3.frac (37837247163859509531253548326185131383119001) (1578322228818132263465305328127000025000000) := rfl
  have hInt10 : (1578322228818132263465305328127000025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (50506311322180232430889770500064000800000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (37837247163859509531253548326185131383119001 : Int) * 1 * (50506311322180232430889770500064000800000000 : Int) = (37837247163859509531253548326185131383119001 : Int) * 1578322228818132263465305328127000025000000 * (32 : Int) := rfl
  have hBridge15 : (q11EdgeS002G012082F02LogArgument / pow2z q11EdgeS002G012082F02LogK) = N3.frac (37837247163859509531253548326185131383119001) (50506311322180232430889770500064000800000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (50506311322180232430889770500064000800000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((823708802536 : Int)-1) * 50506311322180232430889770500064000800000000 < (37837247163859509531253548326185131383119001 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 45016882189390662711007771552313049424971775 rfl
  have hInt18 : (37837247163859509531253548326185131383119001 : Int) * 1099511627776 ≤ (823708802536 : Int) * 50506311322180232430889770500064000800000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5489429132789569719881998947750951375028224 rfl
  have hBridge19 : (rup (q11EdgeS002G012082F02LogArgument / pow2z q11EdgeS002G012082F02LogK)) = N3.frac (823708802536) 1099511627776 := root129_rup_cert (823708802536 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS002G012082F02LogUp = N3.frac (102963600317) (137438953472) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (823708802536 : Int) * 137438953472 = (102963600317 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS002G012082F02LogArgument / pow2z q11EdgeS002G012082F02LogK)) = q11EdgeS002G012082F02LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS002G012082F02LogY_exact : logCoordinate q11EdgeS002G012082F02LogDown = q11EdgeS002G012082F02LogY := by
  have hBridge1 : q11EdgeS002G012082F02LogDown = N3.frac (823708802535) (1099511627776) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((823708802535 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-275802825241 : Int) * 1099511627776 * 1 := rfl
  have hBridge7 : (q11EdgeS002G012082F02LogDown - (1 : Rat)) = N3.frac (-275802825241) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((823708802535 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (1923220430311 : Int) * 1099511627776 * 1 := rfl
  have hBridge13 : (q11EdgeS002G012082F02LogDown + (1 : Rat)) = N3.frac (1923220430311) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1923220430311 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1923220430311 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-275802825241 : Int) * 1099511627776 * (1923220430311 : Int) = (-275802825241 : Int) * 1099511627776 * (1923220430311 : Int) := rfl
  have hBridge19 : ((q11EdgeS002G012082F02LogDown - (1 : Rat)) / (q11EdgeS002G012082F02LogDown + (1 : Rat))) = N3.frac (-275802825241) (1923220430311) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS002G012082F02LogDown = ((q11EdgeS002G012082F02LogDown - (1 : Rat)) / (q11EdgeS002G012082F02LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS002G012082F02LogDown = N3.frac (-275802825241) (1923220430311) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS002G012082F02LogY = N3.frac (-275802825241) (1923220430311) := rfl
  have hInt23 : (1923220430311 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1923220430311 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-275802825241 : Int) * 1923220430311 = (-275802825241 : Int) * 1923220430311 := rfl
  have hBridge26 : logCoordinate q11EdgeS002G012082F02LogDown = q11EdgeS002G012082F02LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS002G012082F02LogH0 : Rat := ((2415449208013883141615581336457527676662881922559485980866798645459654519792137641198967752609277596728493770343227751877514668 : Rat) / 2398799100904040753955385212786604917277091698871438948849250788202517781552346560756632386131576159997973896578021138021937465)
def q11EdgeS002G012082F02LogH1 : Rat := ((218886819255494912925808558781397677797724823660644133282646955670913985635965663317179574110473360163 : Rat) / 648538480510860826652304258300042513114484270460717083435692766309078090076813391481219867915098958665)
def q11EdgeS002G012082F02LogH2 : Rat := ((35591237858525718355785836644138679246215984606619881483966825218366324643168 : Rat) / 175338635296646116061636131190504233537006429686825381209757930625139625995865)
def q11EdgeS002G012082F02LogH3 : Rat := ((1376442961310266861529232573607390147394980064478479 : Rat) / 9480898343448542143218304315603134955875262364385813)
def q11EdgeS002G012082F02LogH4 : Rat := ((41371149844920166363496660 : Rat) / 366178905532997172748115379)
def q11EdgeS002G012082F02LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS002G012082F02LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS002G012082F02LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS002G012082F02LogP1 : Rat := ((76067198410917586708081 : Rat) / 3698776823565628007556721)
def q11EdgeS002G012082F02LogP2 : Rat := ((5786218674085903028464794320069266926310702561 : Rat) / 13680949990546236858900872028287352028680032271841)
def q11EdgeS002G012082F02LogP3 : Rat := ((440141443930648868395642679626247171286282166324894454779146326095441 : Rat) / 50602780749392818488206675668255190053970109577727382744518883297298593361)
def q11EdgeS002G012082F02LogP4 : Rat := ((33480326544340425690919672223007273788217474326424984813425453534205039338698131053411958721 : Rat) / 187168392643827078398933407878800148084988245443208393487934420291220228016396361177841231721529281)
def q11EdgeS002G012082F02LogP5 : Rat := ((2546754642110653926234346296050801244130043719482699176416175240374951928880351555116146894762524233595960649124401 : Rat) / 692294112815018976610500782910997090123258787553084833722727500202746834502841720276084382721955601731016997569414469847601)
def q11EdgeS002G012082F02LogP6 : Rat := ((193724490665356521590057844092256509299065113616208566856023533684451039278410381914121939454187334972151101423249508636451285008640984481 : Rat) / 2560641419571120416666906408442417861555813365464642528485831822760501480654450047160404694531700677434371306611748313722744185592325140429233276321)
theorem q11EdgeS002G012082F02LogH6_exact : hsum (q11EdgeS002G012082F02LogY ^ 2) 6 0 = q11EdgeS002G012082F02LogH6 := by
  have hBridge1 : q11EdgeS002G012082F02LogY = N3.frac (-275802825241) (1923220430311) := rfl
  have hInt2 : (1923220430311 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1923220430311 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3698776823565628007556721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-275802825241 : Int) * (-275802825241 : Int) * (3698776823565628007556721 : Int) = (76067198410917586708081 : Int) * 1923220430311 * 1923220430311 := rfl
  have hBridge6 : (q11EdgeS002G012082F02LogY * q11EdgeS002G012082F02LogY) = N3.frac (76067198410917586708081) (3698776823565628007556721) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G012082F02LogY ^ 2) = (q11EdgeS002G012082F02LogY * q11EdgeS002G012082F02LogY) := pow_two q11EdgeS002G012082F02LogY
  have hBridge8 : (q11EdgeS002G012082F02LogY ^ 2) = N3.frac (76067198410917586708081) (3698776823565628007556721) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G012082F02LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS002G012082F02LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS002G012082F02LogH5_exact : hsum (q11EdgeS002G012082F02LogY ^ 2) 5 1 = q11EdgeS002G012082F02LogH5 := by
  have hBridge1 : q11EdgeS002G012082F02LogY = N3.frac (-275802825241) (1923220430311) := rfl
  have hInt2 : (1923220430311 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1923220430311 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3698776823565628007556721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-275802825241 : Int) * (-275802825241 : Int) * (3698776823565628007556721 : Int) = (76067198410917586708081 : Int) * 1923220430311 * 1923220430311 := rfl
  have hBridge6 : (q11EdgeS002G012082F02LogY * q11EdgeS002G012082F02LogY) = N3.frac (76067198410917586708081) (3698776823565628007556721) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G012082F02LogY ^ 2) = (q11EdgeS002G012082F02LogY * q11EdgeS002G012082F02LogY) := pow_two q11EdgeS002G012082F02LogY
  have hBridge8 : (q11EdgeS002G012082F02LogY ^ 2) = N3.frac (76067198410917586708081) (3698776823565628007556721) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G012082F02LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G012082F02LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (3698776823565628007556721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (76067198410917586708081 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 3698776823565628007556721 * 1 := rfl
  have hBridge23 : ((q11EdgeS002G012082F02LogY ^ 2) * q11EdgeS002G012082F02LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS002G012082F02LogY ^ 2) * q11EdgeS002G012082F02LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS002G012082F02LogY ^ 2) * q11EdgeS002G012082F02LogH6)) = q11EdgeS002G012082F02LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G012082F02LogY ^ 2) 5 0 q11EdgeS002G012082F02LogH6 q11EdgeS002G012082F02LogH5 q11EdgeS002G012082F02LogH6_exact hBridge32
theorem q11EdgeS002G012082F02LogH4_exact : hsum (q11EdgeS002G012082F02LogY ^ 2) 4 2 = q11EdgeS002G012082F02LogH4 := by
  have hBridge1 : q11EdgeS002G012082F02LogY = N3.frac (-275802825241) (1923220430311) := rfl
  have hInt2 : (1923220430311 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1923220430311 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3698776823565628007556721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-275802825241 : Int) * (-275802825241 : Int) * (3698776823565628007556721 : Int) = (76067198410917586708081 : Int) * 1923220430311 * 1923220430311 := rfl
  have hBridge6 : (q11EdgeS002G012082F02LogY * q11EdgeS002G012082F02LogY) = N3.frac (76067198410917586708081) (3698776823565628007556721) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G012082F02LogY ^ 2) = (q11EdgeS002G012082F02LogY * q11EdgeS002G012082F02LogY) := pow_two q11EdgeS002G012082F02LogY
  have hBridge8 : (q11EdgeS002G012082F02LogY ^ 2) = N3.frac (76067198410917586708081) (3698776823565628007556721) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G012082F02LogH4 = N3.frac (41371149844920166363496660) (366178905532997172748115379) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G012082F02LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (3698776823565628007556721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (40686545059221908083123931 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (76067198410917586708081 : Int) * (1 : Int) * (40686545059221908083123931 : Int) = (76067198410917586708081 : Int) * 3698776823565628007556721 * 11 := rfl
  have hBridge23 : ((q11EdgeS002G012082F02LogY ^ 2) * q11EdgeS002G012082F02LogH5) = N3.frac (76067198410917586708081) (40686545059221908083123931) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (40686545059221908083123931 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (366178905532997172748115379 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 40686545059221908083123931 + (76067198410917586708081 : Int) * 9) * (366178905532997172748115379 : Int) = (41371149844920166363496660 : Int) * 9 * 40686545059221908083123931 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS002G012082F02LogY ^ 2) * q11EdgeS002G012082F02LogH5)) = N3.frac (41371149844920166363496660) (366178905532997172748115379) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (366178905532997172748115379 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (366178905532997172748115379 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (41371149844920166363496660 : Int) * 366178905532997172748115379 = (41371149844920166363496660 : Int) * 366178905532997172748115379 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS002G012082F02LogY ^ 2) * q11EdgeS002G012082F02LogH5)) = q11EdgeS002G012082F02LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G012082F02LogY ^ 2) 4 1 q11EdgeS002G012082F02LogH5 q11EdgeS002G012082F02LogH4 q11EdgeS002G012082F02LogH5_exact hBridge32
theorem q11EdgeS002G012082F02LogH3_exact : hsum (q11EdgeS002G012082F02LogY ^ 2) 3 3 = q11EdgeS002G012082F02LogH3 := by
  have hBridge1 : q11EdgeS002G012082F02LogY = N3.frac (-275802825241) (1923220430311) := rfl
  have hInt2 : (1923220430311 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1923220430311 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3698776823565628007556721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-275802825241 : Int) * (-275802825241 : Int) * (3698776823565628007556721 : Int) = (76067198410917586708081 : Int) * 1923220430311 * 1923220430311 := rfl
  have hBridge6 : (q11EdgeS002G012082F02LogY * q11EdgeS002G012082F02LogY) = N3.frac (76067198410917586708081) (3698776823565628007556721) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G012082F02LogY ^ 2) = (q11EdgeS002G012082F02LogY * q11EdgeS002G012082F02LogY) := pow_two q11EdgeS002G012082F02LogY
  have hBridge8 : (q11EdgeS002G012082F02LogY ^ 2) = N3.frac (76067198410917586708081) (3698776823565628007556721) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G012082F02LogH3 = N3.frac (1376442961310266861529232573607390147394980064478479) (9480898343448542143218304315603134955875262364385813) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G012082F02LogH4 = N3.frac (41371149844920166363496660) (366178905532997172748115379) := rfl
  have hInt19 : (3698776823565628007556721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (366178905532997172748115379 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1354414049064077449031186330800447850839323194912259 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (76067198410917586708081 : Int) * (41371149844920166363496660 : Int) * (1354414049064077449031186330800447850839323194912259 : Int) = (3146987463741344642578034686706042365093838509460 : Int) * 3698776823565628007556721 * 366178905532997172748115379 := rfl
  have hBridge23 : ((q11EdgeS002G012082F02LogY ^ 2) * q11EdgeS002G012082F02LogH4) = N3.frac (3146987463741344642578034686706042365093838509460) (1354414049064077449031186330800447850839323194912259) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1354414049064077449031186330800447850839323194912259 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (9480898343448542143218304315603134955875262364385813 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1354414049064077449031186330800447850839323194912259 + (3146987463741344642578034686706042365093838509460 : Int) * 7) * (9480898343448542143218304315603134955875262364385813 : Int) = (1376442961310266861529232573607390147394980064478479 : Int) * 7 * 1354414049064077449031186330800447850839323194912259 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS002G012082F02LogY ^ 2) * q11EdgeS002G012082F02LogH4)) = N3.frac (1376442961310266861529232573607390147394980064478479) (9480898343448542143218304315603134955875262364385813) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (9480898343448542143218304315603134955875262364385813 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (9480898343448542143218304315603134955875262364385813 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1376442961310266861529232573607390147394980064478479 : Int) * 9480898343448542143218304315603134955875262364385813 = (1376442961310266861529232573607390147394980064478479 : Int) * 9480898343448542143218304315603134955875262364385813 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS002G012082F02LogY ^ 2) * q11EdgeS002G012082F02LogH4)) = q11EdgeS002G012082F02LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G012082F02LogY ^ 2) 3 2 q11EdgeS002G012082F02LogH4 q11EdgeS002G012082F02LogH3 q11EdgeS002G012082F02LogH4_exact hBridge32
theorem q11EdgeS002G012082F02LogH2_exact : hsum (q11EdgeS002G012082F02LogY ^ 2) 2 4 = q11EdgeS002G012082F02LogH2 := by
  have hBridge1 : q11EdgeS002G012082F02LogY = N3.frac (-275802825241) (1923220430311) := rfl
  have hInt2 : (1923220430311 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1923220430311 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3698776823565628007556721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-275802825241 : Int) * (-275802825241 : Int) * (3698776823565628007556721 : Int) = (76067198410917586708081 : Int) * 1923220430311 * 1923220430311 := rfl
  have hBridge6 : (q11EdgeS002G012082F02LogY * q11EdgeS002G012082F02LogY) = N3.frac (76067198410917586708081) (3698776823565628007556721) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G012082F02LogY ^ 2) = (q11EdgeS002G012082F02LogY * q11EdgeS002G012082F02LogY) := pow_two q11EdgeS002G012082F02LogY
  have hBridge8 : (q11EdgeS002G012082F02LogY ^ 2) = N3.frac (76067198410917586708081) (3698776823565628007556721) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G012082F02LogH2 = N3.frac (35591237858525718355785836644138679246215984606619881483966825218366324643168) (175338635296646116061636131190504233537006429686825381209757930625139625995865) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G012082F02LogH3 = N3.frac (1376442961310266861529232573607390147394980064478479) (9480898343448542143218304315603134955875262364385813) := rfl
  have hInt19 : (3698776823565628007556721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (9480898343448542143218304315603134955875262364385813 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (35067727059329223212327226238100846707401285937365076241951586125027925199173 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (76067198410917586708081 : Int) * (1376442961310266861529232573607390147394980064478479 : Int) * (35067727059329223212327226238100846707401285937365076241951586125027925199173 : Int) = (104702159839299028691722081207566507762939733850961048403047818667679888799 : Int) * 3698776823565628007556721 * 9480898343448542143218304315603134955875262364385813 := rfl
  have hBridge23 : ((q11EdgeS002G012082F02LogY ^ 2) * q11EdgeS002G012082F02LogH3) = N3.frac (104702159839299028691722081207566507762939733850961048403047818667679888799) (35067727059329223212327226238100846707401285937365076241951586125027925199173) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (35067727059329223212327226238100846707401285937365076241951586125027925199173 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (175338635296646116061636131190504233537006429686825381209757930625139625995865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 35067727059329223212327226238100846707401285937365076241951586125027925199173 + (104702159839299028691722081207566507762939733850961048403047818667679888799 : Int) * 5) * (175338635296646116061636131190504233537006429686825381209757930625139625995865 : Int) = (35591237858525718355785836644138679246215984606619881483966825218366324643168 : Int) * 5 * 35067727059329223212327226238100846707401285937365076241951586125027925199173 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS002G012082F02LogY ^ 2) * q11EdgeS002G012082F02LogH3)) = N3.frac (35591237858525718355785836644138679246215984606619881483966825218366324643168) (175338635296646116061636131190504233537006429686825381209757930625139625995865) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (175338635296646116061636131190504233537006429686825381209757930625139625995865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (175338635296646116061636131190504233537006429686825381209757930625139625995865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (35591237858525718355785836644138679246215984606619881483966825218366324643168 : Int) * 175338635296646116061636131190504233537006429686825381209757930625139625995865 = (35591237858525718355785836644138679246215984606619881483966825218366324643168 : Int) * 175338635296646116061636131190504233537006429686825381209757930625139625995865 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS002G012082F02LogY ^ 2) * q11EdgeS002G012082F02LogH3)) = q11EdgeS002G012082F02LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G012082F02LogY ^ 2) 2 3 q11EdgeS002G012082F02LogH3 q11EdgeS002G012082F02LogH2 q11EdgeS002G012082F02LogH3_exact hBridge32
theorem q11EdgeS002G012082F02LogH1_exact : hsum (q11EdgeS002G012082F02LogY ^ 2) 1 5 = q11EdgeS002G012082F02LogH1 := by
  have hBridge1 : q11EdgeS002G012082F02LogY = N3.frac (-275802825241) (1923220430311) := rfl
  have hInt2 : (1923220430311 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1923220430311 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3698776823565628007556721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-275802825241 : Int) * (-275802825241 : Int) * (3698776823565628007556721 : Int) = (76067198410917586708081 : Int) * 1923220430311 * 1923220430311 := rfl
  have hBridge6 : (q11EdgeS002G012082F02LogY * q11EdgeS002G012082F02LogY) = N3.frac (76067198410917586708081) (3698776823565628007556721) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G012082F02LogY ^ 2) = (q11EdgeS002G012082F02LogY * q11EdgeS002G012082F02LogY) := pow_two q11EdgeS002G012082F02LogY
  have hBridge8 : (q11EdgeS002G012082F02LogY ^ 2) = N3.frac (76067198410917586708081) (3698776823565628007556721) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G012082F02LogH1 = N3.frac (218886819255494912925808558781397677797724823660644133282646955670913985635965663317179574110473360163) (648538480510860826652304258300042513114484270460717083435692766309078090076813391481219867915098958665) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G012082F02LogH2 = N3.frac (35591237858525718355785836644138679246215984606619881483966825218366324643168) (175338635296646116061636131190504233537006429686825381209757930625139625995865) := rfl
  have hInt19 : (3698776823565628007556721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (175338635296646116061636131190504233537006429686825381209757930625139625995865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (648538480510860826652304258300042513114484270460717083435692766309078090076813391481219867915098958665 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (76067198410917586708081 : Int) * (35591237858525718355785836644138679246215984606619881483966825218366324643168 : Int) * (648538480510860826652304258300042513114484270460717083435692766309078090076813391481219867915098958665 : Int) = (2707325751874637375040472681383506759563400173738438804082700234554622277027866156772951472107040608 : Int) * 3698776823565628007556721 * 175338635296646116061636131190504233537006429686825381209757930625139625995865 := rfl
  have hBridge23 : ((q11EdgeS002G012082F02LogY ^ 2) * q11EdgeS002G012082F02LogH2) = N3.frac (2707325751874637375040472681383506759563400173738438804082700234554622277027866156772951472107040608) (648538480510860826652304258300042513114484270460717083435692766309078090076813391481219867915098958665) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (648538480510860826652304258300042513114484270460717083435692766309078090076813391481219867915098958665 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (648538480510860826652304258300042513114484270460717083435692766309078090076813391481219867915098958665 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 648538480510860826652304258300042513114484270460717083435692766309078090076813391481219867915098958665 + (2707325751874637375040472681383506759563400173738438804082700234554622277027866156772951472107040608 : Int) * 3) * (648538480510860826652304258300042513114484270460717083435692766309078090076813391481219867915098958665 : Int) = (218886819255494912925808558781397677797724823660644133282646955670913985635965663317179574110473360163 : Int) * 3 * 648538480510860826652304258300042513114484270460717083435692766309078090076813391481219867915098958665 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS002G012082F02LogY ^ 2) * q11EdgeS002G012082F02LogH2)) = N3.frac (218886819255494912925808558781397677797724823660644133282646955670913985635965663317179574110473360163) (648538480510860826652304258300042513114484270460717083435692766309078090076813391481219867915098958665) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (648538480510860826652304258300042513114484270460717083435692766309078090076813391481219867915098958665 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (648538480510860826652304258300042513114484270460717083435692766309078090076813391481219867915098958665 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (218886819255494912925808558781397677797724823660644133282646955670913985635965663317179574110473360163 : Int) * 648538480510860826652304258300042513114484270460717083435692766309078090076813391481219867915098958665 = (218886819255494912925808558781397677797724823660644133282646955670913985635965663317179574110473360163 : Int) * 648538480510860826652304258300042513114484270460717083435692766309078090076813391481219867915098958665 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS002G012082F02LogY ^ 2) * q11EdgeS002G012082F02LogH2)) = q11EdgeS002G012082F02LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G012082F02LogY ^ 2) 1 4 q11EdgeS002G012082F02LogH2 q11EdgeS002G012082F02LogH1 q11EdgeS002G012082F02LogH2_exact hBridge32
theorem q11EdgeS002G012082F02LogH0_exact : hsum (q11EdgeS002G012082F02LogY ^ 2) 0 6 = q11EdgeS002G012082F02LogH0 := by
  have hBridge1 : q11EdgeS002G012082F02LogY = N3.frac (-275802825241) (1923220430311) := rfl
  have hInt2 : (1923220430311 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1923220430311 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3698776823565628007556721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-275802825241 : Int) * (-275802825241 : Int) * (3698776823565628007556721 : Int) = (76067198410917586708081 : Int) * 1923220430311 * 1923220430311 := rfl
  have hBridge6 : (q11EdgeS002G012082F02LogY * q11EdgeS002G012082F02LogY) = N3.frac (76067198410917586708081) (3698776823565628007556721) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G012082F02LogY ^ 2) = (q11EdgeS002G012082F02LogY * q11EdgeS002G012082F02LogY) := pow_two q11EdgeS002G012082F02LogY
  have hBridge8 : (q11EdgeS002G012082F02LogY ^ 2) = N3.frac (76067198410917586708081) (3698776823565628007556721) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G012082F02LogH0 = N3.frac (2415449208013883141615581336457527676662881922559485980866798645459654519792137641198967752609277596728493770343227751877514668) (2398799100904040753955385212786604917277091698871438948849250788202517781552346560756632386131576159997973896578021138021937465) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G012082F02LogH1 = N3.frac (218886819255494912925808558781397677797724823660644133282646955670913985635965663317179574110473360163) (648538480510860826652304258300042513114484270460717083435692766309078090076813391481219867915098958665) := rfl
  have hInt19 : (3698776823565628007556721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (648538480510860826652304258300042513114484270460717083435692766309078090076813391481219867915098958665 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (2398799100904040753955385212786604917277091698871438948849250788202517781552346560756632386131576159997973896578021138021937465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (76067198410917586708081 : Int) * (218886819255494912925808558781397677797724823660644133282646955670913985635965663317179574110473360163 : Int) * (2398799100904040753955385212786604917277091698871438948849250788202517781552346560756632386131576159997973896578021138021937465 : Int) = (16650107109842387660196123670922759385790223688047032017547857257136738239791080442335366477701436730519873765206613855577203 : Int) * 3698776823565628007556721 * 648538480510860826652304258300042513114484270460717083435692766309078090076813391481219867915098958665 := rfl
  have hBridge23 : ((q11EdgeS002G012082F02LogY ^ 2) * q11EdgeS002G012082F02LogH1) = N3.frac (16650107109842387660196123670922759385790223688047032017547857257136738239791080442335366477701436730519873765206613855577203) (2398799100904040753955385212786604917277091698871438948849250788202517781552346560756632386131576159997973896578021138021937465) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2398799100904040753955385212786604917277091698871438948849250788202517781552346560756632386131576159997973896578021138021937465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2398799100904040753955385212786604917277091698871438948849250788202517781552346560756632386131576159997973896578021138021937465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 2398799100904040753955385212786604917277091698871438948849250788202517781552346560756632386131576159997973896578021138021937465 + (16650107109842387660196123670922759385790223688047032017547857257136738239791080442335366477701436730519873765206613855577203 : Int) * 1) * (2398799100904040753955385212786604917277091698871438948849250788202517781552346560756632386131576159997973896578021138021937465 : Int) = (2415449208013883141615581336457527676662881922559485980866798645459654519792137641198967752609277596728493770343227751877514668 : Int) * 1 * 2398799100904040753955385212786604917277091698871438948849250788202517781552346560756632386131576159997973896578021138021937465 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS002G012082F02LogY ^ 2) * q11EdgeS002G012082F02LogH1)) = N3.frac (2415449208013883141615581336457527676662881922559485980866798645459654519792137641198967752609277596728493770343227751877514668) (2398799100904040753955385212786604917277091698871438948849250788202517781552346560756632386131576159997973896578021138021937465) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (2398799100904040753955385212786604917277091698871438948849250788202517781552346560756632386131576159997973896578021138021937465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (2398799100904040753955385212786604917277091698871438948849250788202517781552346560756632386131576159997973896578021138021937465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (2415449208013883141615581336457527676662881922559485980866798645459654519792137641198967752609277596728493770343227751877514668 : Int) * 2398799100904040753955385212786604917277091698871438948849250788202517781552346560756632386131576159997973896578021138021937465 = (2415449208013883141615581336457527676662881922559485980866798645459654519792137641198967752609277596728493770343227751877514668 : Int) * 2398799100904040753955385212786604917277091698871438948849250788202517781552346560756632386131576159997973896578021138021937465 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS002G012082F02LogY ^ 2) * q11EdgeS002G012082F02LogH1)) = q11EdgeS002G012082F02LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G012082F02LogY ^ 2) 0 5 q11EdgeS002G012082F02LogH1 q11EdgeS002G012082F02LogH0 q11EdgeS002G012082F02LogH1_exact hBridge32
theorem q11EdgeS002G012082F02LogP0_exact : (q11EdgeS002G012082F02LogY ^ 2) ^ (0 : Nat) = q11EdgeS002G012082F02LogP0 := by
  have hBridge1 : q11EdgeS002G012082F02LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS002G012082F02LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS002G012082F02LogP1_exact : (q11EdgeS002G012082F02LogY ^ 2) ^ (1 : Nat) = q11EdgeS002G012082F02LogP1 := by
  have hBridge1 : q11EdgeS002G012082F02LogP1 = N3.frac (76067198410917586708081) (3698776823565628007556721) := rfl
  have hBridge2 : q11EdgeS002G012082F02LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS002G012082F02LogY = N3.frac (-275802825241) (1923220430311) := rfl
  have hInt4 : (1923220430311 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1923220430311 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3698776823565628007556721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-275802825241 : Int) * (-275802825241 : Int) * (3698776823565628007556721 : Int) = (76067198410917586708081 : Int) * 1923220430311 * 1923220430311 := rfl
  have hBridge8 : (q11EdgeS002G012082F02LogY * q11EdgeS002G012082F02LogY) = N3.frac (76067198410917586708081) (3698776823565628007556721) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G012082F02LogY ^ 2) = (q11EdgeS002G012082F02LogY * q11EdgeS002G012082F02LogY) := pow_two q11EdgeS002G012082F02LogY
  have hBridge10 : (q11EdgeS002G012082F02LogY ^ 2) = N3.frac (76067198410917586708081) (3698776823565628007556721) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3698776823565628007556721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (3698776823565628007556721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (76067198410917586708081 : Int) * (3698776823565628007556721 : Int) = (76067198410917586708081 : Int) * 1 * 3698776823565628007556721 := rfl
  have hBridge15 : (q11EdgeS002G012082F02LogP0 * (q11EdgeS002G012082F02LogY ^ 2)) = N3.frac (76067198410917586708081) (3698776823565628007556721) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (3698776823565628007556721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (3698776823565628007556721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (76067198410917586708081 : Int) * 3698776823565628007556721 = (76067198410917586708081 : Int) * 3698776823565628007556721 := rfl
  have hBridge19 : (q11EdgeS002G012082F02LogP0 * (q11EdgeS002G012082F02LogY ^ 2)) = q11EdgeS002G012082F02LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G012082F02LogY ^ 2) 0 q11EdgeS002G012082F02LogP0 q11EdgeS002G012082F02LogP1 q11EdgeS002G012082F02LogP0_exact hBridge19
theorem q11EdgeS002G012082F02LogP2_exact : (q11EdgeS002G012082F02LogY ^ 2) ^ (2 : Nat) = q11EdgeS002G012082F02LogP2 := by
  have hBridge1 : q11EdgeS002G012082F02LogP2 = N3.frac (5786218674085903028464794320069266926310702561) (13680949990546236858900872028287352028680032271841) := rfl
  have hBridge2 : q11EdgeS002G012082F02LogP1 = N3.frac (76067198410917586708081) (3698776823565628007556721) := rfl
  have hBridge3 : q11EdgeS002G012082F02LogY = N3.frac (-275802825241) (1923220430311) := rfl
  have hInt4 : (1923220430311 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1923220430311 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3698776823565628007556721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-275802825241 : Int) * (-275802825241 : Int) * (3698776823565628007556721 : Int) = (76067198410917586708081 : Int) * 1923220430311 * 1923220430311 := rfl
  have hBridge8 : (q11EdgeS002G012082F02LogY * q11EdgeS002G012082F02LogY) = N3.frac (76067198410917586708081) (3698776823565628007556721) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G012082F02LogY ^ 2) = (q11EdgeS002G012082F02LogY * q11EdgeS002G012082F02LogY) := pow_two q11EdgeS002G012082F02LogY
  have hBridge10 : (q11EdgeS002G012082F02LogY ^ 2) = N3.frac (76067198410917586708081) (3698776823565628007556721) := hBridge9.trans hBridge8
  have hInt11 : (3698776823565628007556721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3698776823565628007556721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (13680949990546236858900872028287352028680032271841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (76067198410917586708081 : Int) * (76067198410917586708081 : Int) * (13680949990546236858900872028287352028680032271841 : Int) = (5786218674085903028464794320069266926310702561 : Int) * 3698776823565628007556721 * 3698776823565628007556721 := rfl
  have hBridge15 : (q11EdgeS002G012082F02LogP1 * (q11EdgeS002G012082F02LogY ^ 2)) = N3.frac (5786218674085903028464794320069266926310702561) (13680949990546236858900872028287352028680032271841) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (13680949990546236858900872028287352028680032271841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (13680949990546236858900872028287352028680032271841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (5786218674085903028464794320069266926310702561 : Int) * 13680949990546236858900872028287352028680032271841 = (5786218674085903028464794320069266926310702561 : Int) * 13680949990546236858900872028287352028680032271841 := rfl
  have hBridge19 : (q11EdgeS002G012082F02LogP1 * (q11EdgeS002G012082F02LogY ^ 2)) = q11EdgeS002G012082F02LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G012082F02LogY ^ 2) 1 q11EdgeS002G012082F02LogP1 q11EdgeS002G012082F02LogP2 q11EdgeS002G012082F02LogP1_exact hBridge19
theorem q11EdgeS002G012082F02LogP3_exact : (q11EdgeS002G012082F02LogY ^ 2) ^ (3 : Nat) = q11EdgeS002G012082F02LogP3 := by
  have hBridge1 : q11EdgeS002G012082F02LogP3 = N3.frac (440141443930648868395642679626247171286282166324894454779146326095441) (50602780749392818488206675668255190053970109577727382744518883297298593361) := rfl
  have hBridge2 : q11EdgeS002G012082F02LogP2 = N3.frac (5786218674085903028464794320069266926310702561) (13680949990546236858900872028287352028680032271841) := rfl
  have hBridge3 : q11EdgeS002G012082F02LogY = N3.frac (-275802825241) (1923220430311) := rfl
  have hInt4 : (1923220430311 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1923220430311 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3698776823565628007556721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-275802825241 : Int) * (-275802825241 : Int) * (3698776823565628007556721 : Int) = (76067198410917586708081 : Int) * 1923220430311 * 1923220430311 := rfl
  have hBridge8 : (q11EdgeS002G012082F02LogY * q11EdgeS002G012082F02LogY) = N3.frac (76067198410917586708081) (3698776823565628007556721) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G012082F02LogY ^ 2) = (q11EdgeS002G012082F02LogY * q11EdgeS002G012082F02LogY) := pow_two q11EdgeS002G012082F02LogY
  have hBridge10 : (q11EdgeS002G012082F02LogY ^ 2) = N3.frac (76067198410917586708081) (3698776823565628007556721) := hBridge9.trans hBridge8
  have hInt11 : (13680949990546236858900872028287352028680032271841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3698776823565628007556721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (50602780749392818488206675668255190053970109577727382744518883297298593361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5786218674085903028464794320069266926310702561 : Int) * (76067198410917586708081 : Int) * (50602780749392818488206675668255190053970109577727382744518883297298593361 : Int) = (440141443930648868395642679626247171286282166324894454779146326095441 : Int) * 13680949990546236858900872028287352028680032271841 * 3698776823565628007556721 := rfl
  have hBridge15 : (q11EdgeS002G012082F02LogP2 * (q11EdgeS002G012082F02LogY ^ 2)) = N3.frac (440141443930648868395642679626247171286282166324894454779146326095441) (50602780749392818488206675668255190053970109577727382744518883297298593361) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (50602780749392818488206675668255190053970109577727382744518883297298593361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (50602780749392818488206675668255190053970109577727382744518883297298593361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (440141443930648868395642679626247171286282166324894454779146326095441 : Int) * 50602780749392818488206675668255190053970109577727382744518883297298593361 = (440141443930648868395642679626247171286282166324894454779146326095441 : Int) * 50602780749392818488206675668255190053970109577727382744518883297298593361 := rfl
  have hBridge19 : (q11EdgeS002G012082F02LogP2 * (q11EdgeS002G012082F02LogY ^ 2)) = q11EdgeS002G012082F02LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G012082F02LogY ^ 2) 2 q11EdgeS002G012082F02LogP2 q11EdgeS002G012082F02LogP3 q11EdgeS002G012082F02LogP2_exact hBridge19
theorem q11EdgeS002G012082F02LogP4_exact : (q11EdgeS002G012082F02LogY ^ 2) ^ (4 : Nat) = q11EdgeS002G012082F02LogP4 := by
  have hBridge1 : q11EdgeS002G012082F02LogP4 = N3.frac (33480326544340425690919672223007273788217474326424984813425453534205039338698131053411958721) (187168392643827078398933407878800148084988245443208393487934420291220228016396361177841231721529281) := rfl
  have hBridge2 : q11EdgeS002G012082F02LogP3 = N3.frac (440141443930648868395642679626247171286282166324894454779146326095441) (50602780749392818488206675668255190053970109577727382744518883297298593361) := rfl
  have hBridge3 : q11EdgeS002G012082F02LogY = N3.frac (-275802825241) (1923220430311) := rfl
  have hInt4 : (1923220430311 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1923220430311 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3698776823565628007556721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-275802825241 : Int) * (-275802825241 : Int) * (3698776823565628007556721 : Int) = (76067198410917586708081 : Int) * 1923220430311 * 1923220430311 := rfl
  have hBridge8 : (q11EdgeS002G012082F02LogY * q11EdgeS002G012082F02LogY) = N3.frac (76067198410917586708081) (3698776823565628007556721) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G012082F02LogY ^ 2) = (q11EdgeS002G012082F02LogY * q11EdgeS002G012082F02LogY) := pow_two q11EdgeS002G012082F02LogY
  have hBridge10 : (q11EdgeS002G012082F02LogY ^ 2) = N3.frac (76067198410917586708081) (3698776823565628007556721) := hBridge9.trans hBridge8
  have hInt11 : (50602780749392818488206675668255190053970109577727382744518883297298593361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3698776823565628007556721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (187168392643827078398933407878800148084988245443208393487934420291220228016396361177841231721529281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (440141443930648868395642679626247171286282166324894454779146326095441 : Int) * (76067198410917586708081 : Int) * (187168392643827078398933407878800148084988245443208393487934420291220228016396361177841231721529281 : Int) = (33480326544340425690919672223007273788217474326424984813425453534205039338698131053411958721 : Int) * 50602780749392818488206675668255190053970109577727382744518883297298593361 * 3698776823565628007556721 := rfl
  have hBridge15 : (q11EdgeS002G012082F02LogP3 * (q11EdgeS002G012082F02LogY ^ 2)) = N3.frac (33480326544340425690919672223007273788217474326424984813425453534205039338698131053411958721) (187168392643827078398933407878800148084988245443208393487934420291220228016396361177841231721529281) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (187168392643827078398933407878800148084988245443208393487934420291220228016396361177841231721529281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (187168392643827078398933407878800148084988245443208393487934420291220228016396361177841231721529281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (33480326544340425690919672223007273788217474326424984813425453534205039338698131053411958721 : Int) * 187168392643827078398933407878800148084988245443208393487934420291220228016396361177841231721529281 = (33480326544340425690919672223007273788217474326424984813425453534205039338698131053411958721 : Int) * 187168392643827078398933407878800148084988245443208393487934420291220228016396361177841231721529281 := rfl
  have hBridge19 : (q11EdgeS002G012082F02LogP3 * (q11EdgeS002G012082F02LogY ^ 2)) = q11EdgeS002G012082F02LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G012082F02LogY ^ 2) 3 q11EdgeS002G012082F02LogP3 q11EdgeS002G012082F02LogP4 q11EdgeS002G012082F02LogP3_exact hBridge19
theorem q11EdgeS002G012082F02LogP5_exact : (q11EdgeS002G012082F02LogY ^ 2) ^ (5 : Nat) = q11EdgeS002G012082F02LogP5 := by
  have hBridge1 : q11EdgeS002G012082F02LogP5 = N3.frac (2546754642110653926234346296050801244130043719482699176416175240374951928880351555116146894762524233595960649124401) (692294112815018976610500782910997090123258787553084833722727500202746834502841720276084382721955601731016997569414469847601) := rfl
  have hBridge2 : q11EdgeS002G012082F02LogP4 = N3.frac (33480326544340425690919672223007273788217474326424984813425453534205039338698131053411958721) (187168392643827078398933407878800148084988245443208393487934420291220228016396361177841231721529281) := rfl
  have hBridge3 : q11EdgeS002G012082F02LogY = N3.frac (-275802825241) (1923220430311) := rfl
  have hInt4 : (1923220430311 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1923220430311 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3698776823565628007556721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-275802825241 : Int) * (-275802825241 : Int) * (3698776823565628007556721 : Int) = (76067198410917586708081 : Int) * 1923220430311 * 1923220430311 := rfl
  have hBridge8 : (q11EdgeS002G012082F02LogY * q11EdgeS002G012082F02LogY) = N3.frac (76067198410917586708081) (3698776823565628007556721) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G012082F02LogY ^ 2) = (q11EdgeS002G012082F02LogY * q11EdgeS002G012082F02LogY) := pow_two q11EdgeS002G012082F02LogY
  have hBridge10 : (q11EdgeS002G012082F02LogY ^ 2) = N3.frac (76067198410917586708081) (3698776823565628007556721) := hBridge9.trans hBridge8
  have hInt11 : (187168392643827078398933407878800148084988245443208393487934420291220228016396361177841231721529281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3698776823565628007556721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (692294112815018976610500782910997090123258787553084833722727500202746834502841720276084382721955601731016997569414469847601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (33480326544340425690919672223007273788217474326424984813425453534205039338698131053411958721 : Int) * (76067198410917586708081 : Int) * (692294112815018976610500782910997090123258787553084833722727500202746834502841720276084382721955601731016997569414469847601 : Int) = (2546754642110653926234346296050801244130043719482699176416175240374951928880351555116146894762524233595960649124401 : Int) * 187168392643827078398933407878800148084988245443208393487934420291220228016396361177841231721529281 * 3698776823565628007556721 := rfl
  have hBridge15 : (q11EdgeS002G012082F02LogP4 * (q11EdgeS002G012082F02LogY ^ 2)) = N3.frac (2546754642110653926234346296050801244130043719482699176416175240374951928880351555116146894762524233595960649124401) (692294112815018976610500782910997090123258787553084833722727500202746834502841720276084382721955601731016997569414469847601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (692294112815018976610500782910997090123258787553084833722727500202746834502841720276084382721955601731016997569414469847601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (692294112815018976610500782910997090123258787553084833722727500202746834502841720276084382721955601731016997569414469847601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (2546754642110653926234346296050801244130043719482699176416175240374951928880351555116146894762524233595960649124401 : Int) * 692294112815018976610500782910997090123258787553084833722727500202746834502841720276084382721955601731016997569414469847601 = (2546754642110653926234346296050801244130043719482699176416175240374951928880351555116146894762524233595960649124401 : Int) * 692294112815018976610500782910997090123258787553084833722727500202746834502841720276084382721955601731016997569414469847601 := rfl
  have hBridge19 : (q11EdgeS002G012082F02LogP4 * (q11EdgeS002G012082F02LogY ^ 2)) = q11EdgeS002G012082F02LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G012082F02LogY ^ 2) 4 q11EdgeS002G012082F02LogP4 q11EdgeS002G012082F02LogP5 q11EdgeS002G012082F02LogP4_exact hBridge19
theorem q11EdgeS002G012082F02LogP6_exact : (q11EdgeS002G012082F02LogY ^ 2) ^ (6 : Nat) = q11EdgeS002G012082F02LogP6 := by
  have hBridge1 : q11EdgeS002G012082F02LogP6 = N3.frac (193724490665356521590057844092256509299065113616208566856023533684451039278410381914121939454187334972151101423249508636451285008640984481) (2560641419571120416666906408442417861555813365464642528485831822760501480654450047160404694531700677434371306611748313722744185592325140429233276321) := rfl
  have hBridge2 : q11EdgeS002G012082F02LogP5 = N3.frac (2546754642110653926234346296050801244130043719482699176416175240374951928880351555116146894762524233595960649124401) (692294112815018976610500782910997090123258787553084833722727500202746834502841720276084382721955601731016997569414469847601) := rfl
  have hBridge3 : q11EdgeS002G012082F02LogY = N3.frac (-275802825241) (1923220430311) := rfl
  have hInt4 : (1923220430311 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1923220430311 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3698776823565628007556721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-275802825241 : Int) * (-275802825241 : Int) * (3698776823565628007556721 : Int) = (76067198410917586708081 : Int) * 1923220430311 * 1923220430311 := rfl
  have hBridge8 : (q11EdgeS002G012082F02LogY * q11EdgeS002G012082F02LogY) = N3.frac (76067198410917586708081) (3698776823565628007556721) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G012082F02LogY ^ 2) = (q11EdgeS002G012082F02LogY * q11EdgeS002G012082F02LogY) := pow_two q11EdgeS002G012082F02LogY
  have hBridge10 : (q11EdgeS002G012082F02LogY ^ 2) = N3.frac (76067198410917586708081) (3698776823565628007556721) := hBridge9.trans hBridge8
  have hInt11 : (692294112815018976610500782910997090123258787553084833722727500202746834502841720276084382721955601731016997569414469847601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3698776823565628007556721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2560641419571120416666906408442417861555813365464642528485831822760501480654450047160404694531700677434371306611748313722744185592325140429233276321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (2546754642110653926234346296050801244130043719482699176416175240374951928880351555116146894762524233595960649124401 : Int) * (76067198410917586708081 : Int) * (2560641419571120416666906408442417861555813365464642528485831822760501480654450047160404694531700677434371306611748313722744185592325140429233276321 : Int) = (193724490665356521590057844092256509299065113616208566856023533684451039278410381914121939454187334972151101423249508636451285008640984481 : Int) * 692294112815018976610500782910997090123258787553084833722727500202746834502841720276084382721955601731016997569414469847601 * 3698776823565628007556721 := rfl
  have hBridge15 : (q11EdgeS002G012082F02LogP5 * (q11EdgeS002G012082F02LogY ^ 2)) = N3.frac (193724490665356521590057844092256509299065113616208566856023533684451039278410381914121939454187334972151101423249508636451285008640984481) (2560641419571120416666906408442417861555813365464642528485831822760501480654450047160404694531700677434371306611748313722744185592325140429233276321) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (2560641419571120416666906408442417861555813365464642528485831822760501480654450047160404694531700677434371306611748313722744185592325140429233276321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2560641419571120416666906408442417861555813365464642528485831822760501480654450047160404694531700677434371306611748313722744185592325140429233276321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (193724490665356521590057844092256509299065113616208566856023533684451039278410381914121939454187334972151101423249508636451285008640984481 : Int) * 2560641419571120416666906408442417861555813365464642528485831822760501480654450047160404694531700677434371306611748313722744185592325140429233276321 = (193724490665356521590057844092256509299065113616208566856023533684451039278410381914121939454187334972151101423249508636451285008640984481 : Int) * 2560641419571120416666906408442417861555813365464642528485831822760501480654450047160404694531700677434371306611748313722744185592325140429233276321 := rfl
  have hBridge19 : (q11EdgeS002G012082F02LogP5 * (q11EdgeS002G012082F02LogY ^ 2)) = q11EdgeS002G012082F02LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G012082F02LogY ^ 2) 5 q11EdgeS002G012082F02LogP5 q11EdgeS002G012082F02LogP6 q11EdgeS002G012082F02LogP5_exact hBridge19
def q11EdgeS002G012082F02LogPositive : QI := ⟨((1746536611815 : Rat) / 549755813888), ((3493073223681 : Rat) / 1099511627776)⟩
theorem q11EdgeS002G012082F02LogPositive_exact : logPos q11EdgeS002G012082F02LogArgument q11EdgeS002G012082F02LogK = q11EdgeS002G012082F02LogPositive := by
  refine q11LogPos082_exact q11EdgeS002G012082F02LogArgument q11EdgeS002G012082F02LogK q11EdgeS002G012082F02LogDown q11EdgeS002G012082F02LogUp q11EdgeS002G012082F02LogY q11EdgeS002G012082F02LogH0 q11EdgeS002G012082F02LogP6 q11EdgeS002G012082F02LogPositive
    q11EdgeS002G012082F02LogDown_exact q11EdgeS002G012082F02LogUp_exact q11EdgeS002G012082F02LogY_exact q11EdgeS002G012082F02LogH0_exact q11EdgeS002G012082F02LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G012082F02LogDown = N3.frac (823708802535) (1099511627776) := rfl
  have hBridge5 : q11EdgeS002G012082F02LogUp = N3.frac (102963600317) (137438953472) := rfl
  have hBridge6 : q11EdgeS002G012082F02LogY = N3.frac (-275802825241) (1923220430311) := rfl
  have hBridge7 : q11EdgeS002G012082F02LogH0 = N3.frac (2415449208013883141615581336457527676662881922559485980866798645459654519792137641198967752609277596728493770343227751877514668) (2398799100904040753955385212786604917277091698871438948849250788202517781552346560756632386131576159997973896578021138021937465) := rfl
  have hBridge8 : q11EdgeS002G012082F02LogP6 = N3.frac (193724490665356521590057844092256509299065113616208566856023533684451039278410381914121939454187334972151101423249508636451285008640984481) (2560641419571120416666906408442417861555813365464642528485831822760501480654450047160404694531700677434371306611748313722744185592325140429233276321) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt11 : (0 : Int) * 1099511627776 < (823708802535 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 823708802534 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS002G012082F02LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1923220430311 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1923220430310 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-275802825241 : Int) * 1 < (0 : Int) * 1923220430311 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 275802825240 rfl
  have hBridge16 : q11EdgeS002G012082F02LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS002G012082F02LogY) = N3.frac (275802825241) (1923220430311) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-275802825241) (1923220430311))
  have hInt18 : (1923220430311 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (2398799100904040753955385212786604917277091698871438948849250788202517781552346560756632386131576159997973896578021138021937465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (4613419439070309167940756824231220608422396855526134848273621619156802170050733050150171443403208611095972342264927223451404494795232501615 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-275802825241 : Int) * (2415449208013883141615581336457527676662881922559485980866798645459654519792137641198967752609277596728493770343227751877514668 : Int) * (4613419439070309167940756824231220608422396855526134848273621619156802170050733050150171443403208611095972342264927223451404494795232501615 : Int) = (-666187715796364868808798233741616727825573576959092007407795136512844613638466713501416864782491110765765240667130432238935487615818134988 : Int) * 1923220430311 * 2398799100904040753955385212786604917277091698871438948849250788202517781552346560756632386131576159997973896578021138021937465 := rfl
  have hBridge22 : (q11EdgeS002G012082F02LogY * q11EdgeS002G012082F02LogH0) = N3.frac (-666187715796364868808798233741616727825573576959092007407795136512844613638466713501416864782491110765765240667130432238935487615818134988) (4613419439070309167940756824231220608422396855526134848273621619156802170050733050150171443403208611095972342264927223451404494795232501615) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (4613419439070309167940756824231220608422396855526134848273621619156802170050733050150171443403208611095972342264927223451404494795232501615 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (4613419439070309167940756824231220608422396855526134848273621619156802170050733050150171443403208611095972342264927223451404494795232501615 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-666187715796364868808798233741616727825573576959092007407795136512844613638466713501416864782491110765765240667130432238935487615818134988 : Int) * (4613419439070309167940756824231220608422396855526134848273621619156802170050733050150171443403208611095972342264927223451404494795232501615 : Int) = (-1332375431592729737617596467483233455651147153918184014815590273025689227276933427002833729564982221531530481334260864477870975231636269976 : Int) * 1 * 4613419439070309167940756824231220608422396855526134848273621619156802170050733050150171443403208611095972342264927223451404494795232501615 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS002G012082F02LogY * q11EdgeS002G012082F02LogH0)) = N3.frac (-1332375431592729737617596467483233455651147153918184014815590273025689227276933427002833729564982221531530481334260864477870975231636269976) (4613419439070309167940756824231220608422396855526134848273621619156802170050733050150171443403208611095972342264927223451404494795232501615) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (1923220430311 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (2560641419571120416666906408442417861555813365464642528485831822760501480654450047160404694531700677434371306611748313722744185592325140429233276321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (4924677892819740104810525359197790402966643804672514910090312553436229141518404061596887760258161885485981791763597911325884698962644802995333524929873986965831 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (275802825241 : Int) * (193724490665356521590057844092256509299065113616208566856023533684451039278410381914121939454187334972151101423249508636451285008640984481 : Int) * (4924677892819740104810525359197790402966643804672514910090312553436229141518404061596887760258161885485981791763597911325884698962644802995333524929873986965831 : Int) = (53429761843879060537062367017257846315554746935370980909598923468955926825124245307340640337247212472999717827682150604798293961648092617723436084921 : Int) * 1923220430311 * 2560641419571120416666906408442417861555813365464642528485831822760501480654450047160404694531700677434371306611748313722744185592325140429233276321 := rfl
  have hBridge32 : ((-q11EdgeS002G012082F02LogY) * q11EdgeS002G012082F02LogP6) = N3.frac (53429761843879060537062367017257846315554746935370980909598923468955926825124245307340640337247212472999717827682150604798293961648092617723436084921) (4924677892819740104810525359197790402966643804672514910090312553436229141518404061596887760258161885485981791763597911325884698962644802995333524929873986965831) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (1923220430311 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1923220430311 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (3698776823565628007556721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-275802825241 : Int) * (-275802825241 : Int) * (3698776823565628007556721 : Int) = (76067198410917586708081 : Int) * 1923220430311 * 1923220430311 := rfl
  have hBridge37 : (q11EdgeS002G012082F02LogY * q11EdgeS002G012082F02LogY) = N3.frac (76067198410917586708081) (3698776823565628007556721) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS002G012082F02LogY ^ 2) = (q11EdgeS002G012082F02LogY * q11EdgeS002G012082F02LogY) := pow_two q11EdgeS002G012082F02LogY
  have hBridge39 : (q11EdgeS002G012082F02LogY ^ 2) = N3.frac (76067198410917586708081) (3698776823565628007556721) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (3698776823565628007556721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (3698776823565628007556721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 3698776823565628007556721 - (76067198410917586708081 : Int) * 1) * (3698776823565628007556721 : Int) = (3622709625154710420848640 : Int) * 1 * 3698776823565628007556721 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS002G012082F02LogY ^ 2)) = N3.frac (3622709625154710420848640) (3698776823565628007556721) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (4924677892819740104810525359197790402966643804672514910090312553436229141518404061596887760258161885485981791763597911325884698962644802995333524929873986965831 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (3698776823565628007556721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (4823399424760708264760342104069687826639565755509821288873152722699618747164049789192300925975588679382574005875012885836249752846250985743996158487888438231040 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (3622709625154710420848640 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (53429761843879060537062367017257846315554746935370980909598923468955926825124245307340640337247212472999717827682150604798293961648092617723436084921 : Int) * 3698776823565628007556721 * (4823399424760708264760342104069687826639565755509821288873152722699618747164049789192300925975588679382574005875012885836249752846250985743996158487888438231040 : Int) = (53429761843879060537062367017257846315554746935370980909598923468955926825124245307340640337247212472999717827682150604798293961648092617723436084921 : Int) * 4924677892819740104810525359197790402966643804672514910090312553436229141518404061596887760258161885485981791763597911325884698962644802995333524929873986965831 * (3622709625154710420848640 : Int) := rfl
  have hBridge50 : (((-q11EdgeS002G012082F02LogY) * q11EdgeS002G012082F02LogP6) / ((1 : Rat) - (q11EdgeS002G012082F02LogY ^ 2))) = N3.frac (53429761843879060537062367017257846315554746935370980909598923468955926825124245307340640337247212472999717827682150604798293961648092617723436084921) (4823399424760708264760342104069687826639565755509821288873152722699618747164049789192300925975588679382574005875012885836249752846250985743996158487888438231040) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (4823399424760708264760342104069687826639565755509821288873152722699618747164049789192300925975588679382574005875012885836249752846250985743996158487888438231040 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (2411699712380354132380171052034843913319782877754910644436576361349809373582024894596150462987794339691287002937506442918124876423125492871998079243944219115520 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (53429761843879060537062367017257846315554746935370980909598923468955926825124245307340640337247212472999717827682150604798293961648092617723436084921 : Int) * (2411699712380354132380171052034843913319782877754910644436576361349809373582024894596150462987794339691287002937506442918124876423125492871998079243944219115520 : Int) = (53429761843879060537062367017257846315554746935370980909598923468955926825124245307340640337247212472999717827682150604798293961648092617723436084921 : Int) * 1 * 4823399424760708264760342104069687826639565755509821288873152722699618747164049789192300925975588679382574005875012885836249752846250985743996158487888438231040 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS002G012082F02LogY) * q11EdgeS002G012082F02LogP6) / ((1 : Rat) - (q11EdgeS002G012082F02LogY ^ 2)))) = N3.frac (53429761843879060537062367017257846315554746935370980909598923468955926825124245307340640337247212472999717827682150604798293961648092617723436084921) (2411699712380354132380171052034843913319782877754910644436576361349809373582024894596150462987794339691287002937506442918124876423125492871998079243944219115520) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hBridge61 : (q11EdgeS002G012082F02LogK : Rat) = (5 : Rat) := by simp only [q11EdgeS002G012082F02LogK, Int.cast_ofNat]
  have hBridge62 : (q11EdgeS002G012082F02LogK : Rat) = N3.frac (5) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (5 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS002G012082F02LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((102963600317 : Int) * 1099511627776 - (823708802535 : Int) * 137438953472) * (1099511627776 : Int) = (1 : Int) * 137438953472 * 1099511627776 := rfl
  have hBridge71 : (q11EdgeS002G012082F02LogUp - q11EdgeS002G012082F02LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (823708802535 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (823708802535 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 1099511627776 * (823708802535 : Int) = (1 : Int) * 1099511627776 * (823708802535 : Int) := rfl
  have hBridge77 : ((q11EdgeS002G012082F02LogUp - q11EdgeS002G012082F02LogDown) / q11EdgeS002G012082F02LogDown) = N3.frac (1) (823708802535) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (4613419439070309167940756824231220608422396855526134848273621619156802170050733050150171443403208611095972342264927223451404494795232501615 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (2411699712380354132380171052034843913319782877754910644436576361349809373582024894596150462987794339691287002937506442918124876423125492871998079243944219115520 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (557102633559861804579819513020048943976869844761384358864849139471805965297447750651710756950180492468687297678563988314086846453741988853431556305351114615685120 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-1332375431592729737617596467483233455651147153918184014815590273025689227276933427002833729564982221531530481334260864477870975231636269976 : Int) * 2411699712380354132380171052034843913319782877754910644436576361349809373582024894596150462987794339691287002937506442918124876423125492871998079243944219115520 - (53429761843879060537062367017257846315554746935370980909598923468955926825124245307340640337247212472999717827682150604798293961648092617723436084921 : Int) * 4613419439070309167940756824231220608422396855526134848273621619156802170050733050150171443403208611095972342264927223451404494795232501615) * (557102633559861804579819513020048943976869844761384358864849139471805965297447750651710756950180492468687297678563988314086846453741988853431556305351114615685120 : Int) = (-160893643357363723793972425151983796091522092293478922624132626504019888385854847327584080232984110847204351039736678568039492386115971206992382329220652204697839 : Int) * 4613419439070309167940756824231220608422396855526134848273621619156802170050733050150171443403208611095972342264927223451404494795232501615 * 2411699712380354132380171052034843913319782877754910644436576361349809373582024894596150462987794339691287002937506442918124876423125492871998079243944219115520 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS002G012082F02LogY * q11EdgeS002G012082F02LogH0)) - ((2 : Rat) * (((-q11EdgeS002G012082F02LogY) * q11EdgeS002G012082F02LogP6) / ((1 : Rat) - (q11EdgeS002G012082F02LogY ^ 2))))) = N3.frac (-160893643357363723793972425151983796091522092293478922624132626504019888385854847327584080232984110847204351039736678568039492386115971206992382329220652204697839) (557102633559861804579819513020048943976869844761384358864849139471805965297447750651710756950180492468687297678563988314086846453741988853431556305351114615685120) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (5 : Int) * (693147180559945309417 : Int) * (200000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS002G012082F02LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (557102633559861804579819513020048943976869844761384358864849139471805965297447750651710756950180492468687297678563988314086846453741988853431556305351114615685120 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (10625889464566455928417577991867998961961171050288855721756918706356162363003687871011939181331262444852586701937942281991707734179343964642172933680555622400000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-160893643357363723793972425151983796091522092293478922624132626504019888385854847327584080232984110847204351039736678568039492386115971206992382329220652204697839 : Int) * 200000000000000000000 + (693147180559945309417 : Int) * 557102633559861804579819513020048943976869844761384358864849139471805965297447750651710756950180492468687297678563988314086846453741988853431556305351114615685120) * (10625889464566455928417577991867998961961171050288855721756918706356162363003687871011939181331262444852586701937942281991707734179343964642172933680555622400000000000000000000 : Int) = (33757723909670432357894981545031592812849661419325641673517396755919183250665605476601162194075491893491465338625563270406289259152030677537857745765772955170730982043002658829 : Int) * 557102633559861804579819513020048943976869844761384358864849139471805965297447750651710756950180492468687297678563988314086846453741988853431556305351114615685120 * 200000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS002G012082F02LogY * q11EdgeS002G012082F02LogH0)) - ((2 : Rat) * (((-q11EdgeS002G012082F02LogY) * q11EdgeS002G012082F02LogP6) / ((1 : Rat) - (q11EdgeS002G012082F02LogY ^ 2))))) + ((q11EdgeS002G012082F02LogK : Rat) * L2.lo)) = N3.frac (33757723909670432357894981545031592812849661419325641673517396755919183250665605476601162194075491893491465338625563270406289259152030677537857745765772955170730982043002658829) (10625889464566455928417577991867998961961171050288855721756918706356162363003687871011939181331262444852586701937942281991707734179343964642172933680555622400000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (4613419439070309167940756824231220608422396855526134848273621619156802170050733050150171443403208611095972342264927223451404494795232501615 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (2411699712380354132380171052034843913319782877754910644436576361349809373582024894596150462987794339691287002937506442918124876423125492871998079243944219115520 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (557102633559861804579819513020048943976869844761384358864849139471805965297447750651710756950180492468687297678563988314086846453741988853431556305351114615685120 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-1332375431592729737617596467483233455651147153918184014815590273025689227276933427002833729564982221531530481334260864477870975231636269976 : Int) * 2411699712380354132380171052034843913319782877754910644436576361349809373582024894596150462987794339691287002937506442918124876423125492871998079243944219115520 + (53429761843879060537062367017257846315554746935370980909598923468955926825124245307340640337247212472999717827682150604798293961648092617723436084921 : Int) * 4613419439070309167940756824231220608422396855526134848273621619156802170050733050150171443403208611095972342264927223451404494795232501615) * (557102633559861804579819513020048943976869844761384358864849139471805965297447750651710756950180492468687297678563988314086846453741988853431556305351114615685120 : Int) = (-160893643332679173822100299183860982529548967295692629539991233323785185743197209134376678900992735011396138877210808931650338806699159396710963539832424733464337 : Int) * 4613419439070309167940756824231220608422396855526134848273621619156802170050733050150171443403208611095972342264927223451404494795232501615 * 2411699712380354132380171052034843913319782877754910644436576361349809373582024894596150462987794339691287002937506442918124876423125492871998079243944219115520 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS002G012082F02LogY * q11EdgeS002G012082F02LogH0)) + ((2 : Rat) * (((-q11EdgeS002G012082F02LogY) * q11EdgeS002G012082F02LogP6) / ((1 : Rat) - (q11EdgeS002G012082F02LogY ^ 2))))) = N3.frac (-160893643332679173822100299183860982529548967295692629539991233323785185743197209134376678900992735011396138877210808931650338806699159396710963539832424733464337) (557102633559861804579819513020048943976869844761384358864849139471805965297447750651710756950180492468687297678563988314086846453741988853431556305351114615685120) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (557102633559861804579819513020048943976869844761384358864849139471805965297447750651710756950180492468687297678563988314086846453741988853431556305351114615685120 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (823708802535 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (111420526711972360915963902604009788795373968952276871772969827894361193059489550130342151390036098493737459535712797662817369290748397770686311261070222923137024 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-160893643332679173822100299183860982529548967295692629539991233323785185743197209134376678900992735011396138877210808931650338806699159396710963539832424733464337 : Int) * 823708802535 + (1 : Int) * 557102633559861804579819513020048943976869844761384358864849139471805965297447750651710756950180492468687297678563988314086846453741988853431556305351114615685120) * (111420526711972360915963902604009788795373968952276871772969827894361193059489550130342151390036098493737459535712797662817369290748397770686311261070222923137024 : Int) = (-32178728666400567875964976197162753367516624134046102797011713213345436922241527152246661362799276163746381552586496914719369480430732417024707134429015901389981 : Int) * 557102633559861804579819513020048943976869844761384358864849139471805965297447750651710756950180492468687297678563988314086846453741988853431556305351114615685120 * 823708802535 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS002G012082F02LogY * q11EdgeS002G012082F02LogH0)) + ((2 : Rat) * (((-q11EdgeS002G012082F02LogY) * q11EdgeS002G012082F02LogP6) / ((1 : Rat) - (q11EdgeS002G012082F02LogY ^ 2))))) + ((q11EdgeS002G012082F02LogUp - q11EdgeS002G012082F02LogDown) / q11EdgeS002G012082F02LogDown)) = N3.frac (-32178728666400567875964976197162753367516624134046102797011713213345436922241527152246661362799276163746381552586496914719369480430732417024707134429015901389981) (111420526711972360915963902604009788795373968952276871772969827894361193059489550130342151390036098493737459535712797662817369290748397770686311261070222923137024) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (5 : Int) * (693147180559945309418 : Int) * (100000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS002G012082F02LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (111420526711972360915963902604009788795373968952276871772969827894361193059489550130342151390036098493737459535712797662817369290748397770686311261070222923137024 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (10625889464566455928417577991867998961961171050288855721756918706356162363003687871011939181331262444852586701937942281991707734179343964642172933680555622400000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-32178728666400567875964976197162753367516624134046102797011713213345436922241527152246661362799276163746381552586496914719369480430732417024707134429015901389981 : Int) * 100000000000000000000 + (346573590279972654709 : Int) * 111420526711972360915963902604009788795373968952276871772969827894361193059489550130342151390036098493737459535712797662817369290748397770686311261070222923137024) * (10625889464566455928417577991867998961961171050288855721756918706356162363003687871011939181331262444852586701937942281991707734179343964642172933680555622400000000000000000000 : Int) = (33757723910154152840090512576334413748610885578344132528905244840580659873608939240938888848995592463821722698350658951726214213992788601874086705599762721139341588837870280691 : Int) * 111420526711972360915963902604009788795373968952276871772969827894361193059489550130342151390036098493737459535712797662817369290748397770686311261070222923137024 * 100000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS002G012082F02LogY * q11EdgeS002G012082F02LogH0)) + ((2 : Rat) * (((-q11EdgeS002G012082F02LogY) * q11EdgeS002G012082F02LogP6) / ((1 : Rat) - (q11EdgeS002G012082F02LogY ^ 2))))) + ((q11EdgeS002G012082F02LogUp - q11EdgeS002G012082F02LogDown) / q11EdgeS002G012082F02LogDown)) + ((q11EdgeS002G012082F02LogK : Rat) * L2.hi)) = N3.frac (33757723910154152840090512576334413748610885578344132528905244840580659873608939240938888848995592463821722698350658951726214213992788601874086705599762721139341588837870280691) (10625889464566455928417577991867998961961171050288855721756918706356162363003687871011939181331262444852586701937942281991707734179343964642172933680555622400000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (10625889464566455928417577991867998961961171050288855721756918706356162363003687871011939181331262444852586701937942281991707734179343964642172933680555622400000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (3493073223630 : Int) * 10625889464566455928417577991867998961961171050288855721756918706356162363003687871011939181331262444852586701937942281991707734179343964642172933680555622400000000000000000000 ≤ (33757723909670432357894981545031592812849661419325641673517396755919183250665605476601162194075491893491465338625563270406289259152030677537857745765772955170730982043002658829 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5326999284899282627872999507152248810876682003403305687353502790804671860358097591039692101913343353238102843644120239510200584318381011382364980319260745896879439769768034304 rfl
  have hInt115 : (33757723909670432357894981545031592812849661419325641673517396755919183250665605476601162194075491893491465338625563270406289259152030677537857745765772955170730982043002658829 : Int) * 1099511627776 < ((3493073223630 : Int)+1) * 10625889464566455928417577991867998961961171050288855721756918706356162363003687871011939181331262444852586701937942281991707734179343964642172933680555622400000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5298890179667173300544578484715750151084489046885550034403415915551490502645590279972247079417919091614483858293822042481507149860962953259807953361294876503120560230231965695 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS002G012082F02LogY * q11EdgeS002G012082F02LogH0)) - ((2 : Rat) * (((-q11EdgeS002G012082F02LogY) * q11EdgeS002G012082F02LogP6) / ((1 : Rat) - (q11EdgeS002G012082F02LogY ^ 2))))) + ((q11EdgeS002G012082F02LogK : Rat) * L2.lo))) = N3.frac (3493073223630) 1099511627776 := root129_rdn_cert (3493073223630 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (10625889464566455928417577991867998961961171050288855721756918706356162363003687871011939181331262444852586701937942281991707734179343964642172933680555622400000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((3493073223681 : Int)-1) * 10625889464566455928417577991867998961961171050288855721756918706356162363003687871011939181331262444852586701937942281991707734179343964642172933680555622400000000000000000000 < (33757723910154152840090512576334413748610885578344132528905244840580659873608939240938888848995592463821722698350658951726214213992788601874086705599762721139341588837870280691 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5888820823976436747478756973227405457655680379423986975451587085192849145209116998985950340797460606952704192165449459049850131849330735775128608963817224020864475695432073215 rfl
  have hInt119 : (33757723910154152840090512576334413748610885578344132528905244840580659873608939240938888848995592463821722698350658951726214213992788601874086705599762721139341588837870280691 : Int) * 1099511627776 ≤ (3493073223681 : Int) * 10625889464566455928417577991867998961961171050288855721756918706356162363003687871011939181331262444852586701937942281991707734179343964642172933680555622400000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4737068640590019180938821018640593504305490670864868746305331621163313217794570872025988840533801837899882509772492822941857602330013228867044324716738398379135524304567926784 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS002G012082F02LogY * q11EdgeS002G012082F02LogH0)) + ((2 : Rat) * (((-q11EdgeS002G012082F02LogY) * q11EdgeS002G012082F02LogP6) / ((1 : Rat) - (q11EdgeS002G012082F02LogY ^ 2))))) + ((q11EdgeS002G012082F02LogUp - q11EdgeS002G012082F02LogDown) / q11EdgeS002G012082F02LogDown)) + ((q11EdgeS002G012082F02LogK : Rat) * L2.hi))) = N3.frac (3493073223681) 1099511627776 := root129_rup_cert (3493073223681 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS002G012082F02LogPositive.lo = N3.frac (1746536611815) (549755813888) := rfl
  have hBridge122 : q11EdgeS002G012082F02LogPositive.hi = N3.frac (3493073223681) (1099511627776) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (3493073223630 : Int) * 549755813888 = (1746536611815 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS002G012082F02LogY * q11EdgeS002G012082F02LogH0)) - ((2 : Rat) * (((-q11EdgeS002G012082F02LogY) * q11EdgeS002G012082F02LogP6) / ((1 : Rat) - (q11EdgeS002G012082F02LogY ^ 2))))) + ((q11EdgeS002G012082F02LogK : Rat) * L2.lo))) = q11EdgeS002G012082F02LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (3493073223681 : Int) * 1099511627776 = (3493073223681 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS002G012082F02LogY * q11EdgeS002G012082F02LogH0)) + ((2 : Rat) * (((-q11EdgeS002G012082F02LogY) * q11EdgeS002G012082F02LogP6) / ((1 : Rat) - (q11EdgeS002G012082F02LogY ^ 2))))) + ((q11EdgeS002G012082F02LogUp - q11EdgeS002G012082F02LogDown) / q11EdgeS002G012082F02LogDown)) + ((q11EdgeS002G012082F02LogK : Rat) * L2.hi))) = q11EdgeS002G012082F02LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS002G012082F02LogValue : QI := ⟨((1746536611815 : Rat) / 549755813888), ((3493073223681 : Rat) / 1099511627776)⟩
theorem q11EdgeS002G012082F02LogValue_exact : logI q11EdgeS002G012082F02LogArgument = q11EdgeS002G012082F02LogValue := by
  refine q11LogI082_exact q11EdgeS002G012082F02LogArgument q11EdgeS002G012082F02LogK q11EdgeS002G012082F02LogPositive q11EdgeS002G012082F02LogValue q11EdgeS002G012082F02LogK_exact q11EdgeS002G012082F02LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G012082F02LogArgument = N3.frac (37837247163859509531253548326185131383119001) (1578322228818132263465305328127000025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (1578322228818132263465305328127000025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1578322228818132263465305328127000024999999 rfl
  have hInt7 : (0 : Int) * 1578322228818132263465305328127000025000000 < (37837247163859509531253548326185131383119001 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 37837247163859509531253548326185131383119000 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS002G012082F02LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS002G012082F02LogPositive.lo = N3.frac (1746536611815) (549755813888) := rfl
  have hBridge10 : q11EdgeS002G012082F02LogPositive.hi = N3.frac (3493073223681) (1099511627776) := rfl
  have hBridge11 : q11EdgeS002G012082F02LogValue.lo = N3.frac (1746536611815) (549755813888) := rfl
  have hBridge12 : q11EdgeS002G012082F02LogValue.hi = N3.frac (3493073223681) (1099511627776) := rfl
  have hInt13 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1746536611815 : Int) * 549755813888 = (1746536611815 : Int) * 549755813888 := rfl
  have hBridge16 : q11EdgeS002G012082F02LogPositive.lo = q11EdgeS002G012082F02LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (3493073223681 : Int) * 1099511627776 = (3493073223681 : Int) * 1099511627776 := rfl
  have hBridge20 : q11EdgeS002G012082F02LogPositive.hi = q11EdgeS002G012082F02LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS002G012082F02AtanMagnitude : Rat := ((6147834170359296434501 : Rat) / 203426098675000000000)
def q11EdgeS002G012082F02AtanReduced : Rat := ((203426098675000000000 : Rat) / 6147834170359296434501)
def q11EdgeS002G012082F02AtanRatio : Rat := ((203426098675000000000 : Rat) / 6147834170359296434501)
def q11EdgeS002G012082F02AtanDown : Rat := ((36381814259 : Rat) / 1099511627776)
def q11EdgeS002G012082F02AtanUp : Rat := ((9095453565 : Rat) / 274877906944)
def q11EdgeS002G012082F02AtanIndex : Nat := 0
theorem q11EdgeS002G012082F02AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS002G012082F02AtanArgument = q11EdgeS002G012082F02AtanMagnitude := by
  have hBridge1 : q11EdgeS002G012082F02AtanArgument = N3.frac (6147834170359296434501) (203426098675000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (203426098675000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 203426098674999999999 rfl
  have hInt5 : (0 : Int) * 203426098675000000000 ≤ (6147834170359296434501 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6147834170359296434501 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS002G012082F02AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS002G012082F02AtanMagnitude = N3.frac (6147834170359296434501) (203426098675000000000) := rfl
  have hInt8 : (203426098675000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (203426098675000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (6147834170359296434501 : Int) * 203426098675000000000 = (6147834170359296434501 : Int) * 203426098675000000000 := rfl
  have hBridge11 : q11EdgeS002G012082F02AtanArgument = q11EdgeS002G012082F02AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS002G012082F02AtanReduced_exact : q11AtanPArg082 q11EdgeS002G012082F02AtanMagnitude = q11EdgeS002G012082F02AtanReduced := by
  have hBridge1 : q11EdgeS002G012082F02AtanMagnitude = N3.frac (6147834170359296434501) (203426098675000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (203426098675000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 203426098674999999999 rfl
  have hInt5 : (1 : Int) * 203426098675000000000 < (6147834170359296434501 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5944408071684296434500 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS002G012082F02AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (203426098675000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (6147834170359296434501 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (6147834170359296434501 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 203426098675000000000 * (6147834170359296434501 : Int) = (203426098675000000000 : Int) * 1 * (6147834170359296434501 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS002G012082F02AtanMagnitude) = N3.frac (203426098675000000000) (6147834170359296434501) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS002G012082F02AtanReduced = N3.frac (203426098675000000000) (6147834170359296434501) := rfl
  have hInt14 : (6147834170359296434501 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (6147834170359296434501 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (203426098675000000000 : Int) * 6147834170359296434501 = (203426098675000000000 : Int) * 6147834170359296434501 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS002G012082F02AtanMagnitude) = q11EdgeS002G012082F02AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS002G012082F02AtanIndex_exact : atIdx q11EdgeS002G012082F02AtanReduced = q11EdgeS002G012082F02AtanIndex := by
  have hBridge1 : q11EdgeS002G012082F02AtanReduced = N3.frac (203426098675000000000) (6147834170359296434501) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (6147834170359296434501 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6147834170359296434500 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (203426098675000000000 : Int) * 8 < (1 : Int) * 6147834170359296434501 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4520425380959296434500 rfl
  have hBridge13 : q11EdgeS002G012082F02AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS002G012082F02AtanIndex]
theorem q11EdgeS002G012082F02AtanRatio_exact : (q11EdgeS002G012082F02AtanReduced - (q11EdgeS002G012082F02AtanIndex : Rat) / 4) / (1 + q11EdgeS002G012082F02AtanReduced * ((q11EdgeS002G012082F02AtanIndex : Rat) / 4)) = q11EdgeS002G012082F02AtanRatio := by
  have hBridge1 : q11EdgeS002G012082F02AtanReduced = N3.frac (203426098675000000000) (6147834170359296434501) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS002G012082F02AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS002G012082F02AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS002G012082F02AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS002G012082F02AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (6147834170359296434501 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (6147834170359296434501 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((203426098675000000000 : Int) * 1 - (0 : Int) * 6147834170359296434501) * (6147834170359296434501 : Int) = (203426098675000000000 : Int) * 6147834170359296434501 * 1 := rfl
  have hBridge16 : (q11EdgeS002G012082F02AtanReduced - ((q11EdgeS002G012082F02AtanIndex : Rat) / (4 : Rat))) = N3.frac (203426098675000000000) (6147834170359296434501) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (6147834170359296434501 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (203426098675000000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 6147834170359296434501 * 1 := rfl
  have hBridge22 : (q11EdgeS002G012082F02AtanReduced * ((q11EdgeS002G012082F02AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS002G012082F02AtanReduced * ((q11EdgeS002G012082F02AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (6147834170359296434501 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (6147834170359296434501 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (203426098675000000000 : Int) * 1 * (6147834170359296434501 : Int) = (203426098675000000000 : Int) * 6147834170359296434501 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS002G012082F02AtanReduced - ((q11EdgeS002G012082F02AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS002G012082F02AtanReduced * ((q11EdgeS002G012082F02AtanIndex : Rat) / (4 : Rat))))) = N3.frac (203426098675000000000) (6147834170359296434501) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS002G012082F02AtanRatio = N3.frac (203426098675000000000) (6147834170359296434501) := rfl
  have hInt35 : (6147834170359296434501 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (6147834170359296434501 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (203426098675000000000 : Int) * 6147834170359296434501 = (203426098675000000000 : Int) * 6147834170359296434501 := rfl
  have hBridge38 : ((q11EdgeS002G012082F02AtanReduced - ((q11EdgeS002G012082F02AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS002G012082F02AtanReduced * ((q11EdgeS002G012082F02AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS002G012082F02AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS002G012082F02AtanDown_exact : rdn q11EdgeS002G012082F02AtanRatio = q11EdgeS002G012082F02AtanDown := by
  have hBridge1 : q11EdgeS002G012082F02AtanRatio = N3.frac (203426098675000000000) (6147834170359296434501) := rfl
  have hInt2 : 0 < (6147834170359296434501 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (36381814259 : Int) * 6147834170359296434501 ≤ (203426098675000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5125160622863658650241 rfl
  have hInt4 : (203426098675000000000 : Int) * 1099511627776 < ((36381814259 : Int)+1) * 6147834170359296434501 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1022673547495637784259 rfl
  have hBridge5 : (rdn q11EdgeS002G012082F02AtanRatio) = N3.frac (36381814259) 1099511627776 := root129_rdn_cert (36381814259 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS002G012082F02AtanDown = N3.frac (36381814259) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (36381814259 : Int) * 1099511627776 = (36381814259 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS002G012082F02AtanRatio) = q11EdgeS002G012082F02AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS002G012082F02AtanUp_exact : rup q11EdgeS002G012082F02AtanRatio = q11EdgeS002G012082F02AtanUp := by
  have hBridge1 : q11EdgeS002G012082F02AtanRatio = N3.frac (203426098675000000000) (6147834170359296434501) := rfl
  have hInt2 : 0 < (6147834170359296434501 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((36381814260 : Int)-1) * 6147834170359296434501 < (203426098675000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5125160622863658650240 rfl
  have hInt4 : (203426098675000000000 : Int) * 1099511627776 ≤ (36381814260 : Int) * 6147834170359296434501 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1022673547495637784260 rfl
  have hBridge5 : (rup q11EdgeS002G012082F02AtanRatio) = N3.frac (36381814260) 1099511627776 := root129_rup_cert (36381814260 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS002G012082F02AtanUp = N3.frac (9095453565) (274877906944) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (36381814260 : Int) * 274877906944 = (9095453565 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS002G012082F02AtanRatio) = q11EdgeS002G012082F02AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS002G012082F02AtanH0 : Rat := ((1277747496287423652968189427575122000504973587686048655261492860557955764238011572265612096525527805726626884976530792187819 : Rat) / (495 * 2 ^ 400))
def q11EdgeS002G012082F02AtanH1 : Rat := ((352206514194534248386864110614312899798961303718408074471950171462835545236044069258083546150364621 : Rat) / (495 * 2 ^ 320))
def q11EdgeS002G012082F02AtanH2 : Rat := ((174781179243763552171246126724484175715862461641674858430264430940097029499 : Rat) / (495 * 2 ^ 240))
def q11EdgeS002G012082F02AtanH3 : Rat := ((144565558748862890807141662689282341515341788974255 : Rat) / (693 * 2 ^ 160))
def q11EdgeS002G012082F02AtanH4 : Rat := ((13286271288081933540296207 : Rat) / (99 * 2 ^ 80))
def q11EdgeS002G012082F02AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS002G012082F02AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS002G012082F02AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS002G012082F02AtanP1 : Rat := ((1323636408776375719081 : Rat) / (1 * 2 ^ 80))
def q11EdgeS002G012082F02AtanP2 : Rat := ((1752013342638420800728343059274539827484561 : Rat) / (1 * 2 ^ 160))
def q11EdgeS002G012082F02AtanP3 : Rat := ((2319028648978213170198958177713618134286530262255587733800608441 : Rat) / (1 * 2 ^ 240))
def q11EdgeS002G012082F02AtanP4 : Rat := ((3069550752783052485780341833606799955010140226608230679147846984899450515456693362721 : Rat) / (1 * 2 ^ 320))
def q11EdgeS002G012082F02AtanP5 : Rat := ((4062969134970580268501329977285315795304648980006340546462266067222473616667114724608931960765036333779401 : Rat) / (1 * 2 ^ 400))
def q11EdgeS002G012082F02AtanP6 : Rat := ((5377893874781716636041468754094207105762457288478270673458786798457649823412622504348757846187212462387613766552682381800450481 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS002G012082F02AtanH6_exact : hsum (-q11EdgeS002G012082F02AtanDown ^ 2) 6 0 = q11EdgeS002G012082F02AtanH6 := by
  have hBridge1 : q11EdgeS002G012082F02AtanDown = N3.frac (36381814259) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (36381814259 : Int) * (36381814259 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1323636408776375719081 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G012082F02AtanDown * q11EdgeS002G012082F02AtanDown) = N3.frac (1323636408776375719081) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G012082F02AtanDown ^ 2) = (q11EdgeS002G012082F02AtanDown * q11EdgeS002G012082F02AtanDown) := pow_two q11EdgeS002G012082F02AtanDown
  have hBridge8 : (q11EdgeS002G012082F02AtanDown ^ 2) = N3.frac (1323636408776375719081) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G012082F02AtanDown ^ 2)) = N3.frac (-1323636408776375719081) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1323636408776375719081) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G012082F02AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS002G012082F02AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS002G012082F02AtanH5_exact : hsum (-q11EdgeS002G012082F02AtanDown ^ 2) 5 1 = q11EdgeS002G012082F02AtanH5 := by
  have hBridge1 : q11EdgeS002G012082F02AtanDown = N3.frac (36381814259) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (36381814259 : Int) * (36381814259 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1323636408776375719081 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G012082F02AtanDown * q11EdgeS002G012082F02AtanDown) = N3.frac (1323636408776375719081) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G012082F02AtanDown ^ 2) = (q11EdgeS002G012082F02AtanDown * q11EdgeS002G012082F02AtanDown) := pow_two q11EdgeS002G012082F02AtanDown
  have hBridge8 : (q11EdgeS002G012082F02AtanDown ^ 2) = N3.frac (1323636408776375719081) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G012082F02AtanDown ^ 2)) = N3.frac (-1323636408776375719081) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1323636408776375719081) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G012082F02AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G012082F02AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-1323636408776375719081 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS002G012082F02AtanDown ^ 2)) * q11EdgeS002G012082F02AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS002G012082F02AtanDown ^ 2)) * q11EdgeS002G012082F02AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS002G012082F02AtanDown ^ 2)) * q11EdgeS002G012082F02AtanH6)) = q11EdgeS002G012082F02AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G012082F02AtanDown ^ 2) 5 0 q11EdgeS002G012082F02AtanH6 q11EdgeS002G012082F02AtanH5 q11EdgeS002G012082F02AtanH6_exact hBridge33
private theorem root158SharedFracBridge_edaa21fa13b76e38 : q11EdgeS002G012082F02AtanH4 = N3.frac (13286271288081933540296207) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS002G012082F02AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G012082F02AtanH4_exact : hsum (-q11EdgeS002G012082F02AtanDown ^ 2) 4 2 = q11EdgeS002G012082F02AtanH4 := by
  have hBridge1 : q11EdgeS002G012082F02AtanDown = N3.frac (36381814259) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (36381814259 : Int) * (36381814259 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1323636408776375719081 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G012082F02AtanDown * q11EdgeS002G012082F02AtanDown) = N3.frac (1323636408776375719081) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G012082F02AtanDown ^ 2) = (q11EdgeS002G012082F02AtanDown * q11EdgeS002G012082F02AtanDown) := pow_two q11EdgeS002G012082F02AtanDown
  have hBridge8 : (q11EdgeS002G012082F02AtanDown ^ 2) = N3.frac (1323636408776375719081) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G012082F02AtanDown ^ 2)) = N3.frac (-1323636408776375719081) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1323636408776375719081) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G012082F02AtanH4 = N3.frac (13286271288081933540296207) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_edaa21fa13b76e38
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G012082F02AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-1323636408776375719081 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-1323636408776375719081 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS002G012082F02AtanDown ^ 2)) * q11EdgeS002G012082F02AtanH5) = N3.frac (-1323636408776375719081) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-1323636408776375719081 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13286271288081933540296207 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS002G012082F02AtanDown ^ 2)) * q11EdgeS002G012082F02AtanH5)) = N3.frac (13286271288081933540296207) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (13286271288081933540296207 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13286271288081933540296207 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS002G012082F02AtanDown ^ 2)) * q11EdgeS002G012082F02AtanH5)) = q11EdgeS002G012082F02AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G012082F02AtanDown ^ 2) 4 1 q11EdgeS002G012082F02AtanH5 q11EdgeS002G012082F02AtanH4 q11EdgeS002G012082F02AtanH5_exact hBridge33
private theorem root158SharedFracBridge_93759672fd46a857 : q11EdgeS002G012082F02AtanH3 = N3.frac (144565558748862890807141662689282341515341788974255) (((693 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS002G012082F02AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G012082F02AtanH3_exact : hsum (-q11EdgeS002G012082F02AtanDown ^ 2) 3 3 = q11EdgeS002G012082F02AtanH3 := by
  have hBridge1 : q11EdgeS002G012082F02AtanDown = N3.frac (36381814259) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (36381814259 : Int) * (36381814259 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1323636408776375719081 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G012082F02AtanDown * q11EdgeS002G012082F02AtanDown) = N3.frac (1323636408776375719081) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G012082F02AtanDown ^ 2) = (q11EdgeS002G012082F02AtanDown * q11EdgeS002G012082F02AtanDown) := pow_two q11EdgeS002G012082F02AtanDown
  have hBridge8 : (q11EdgeS002G012082F02AtanDown ^ 2) = N3.frac (1323636408776375719081) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G012082F02AtanDown ^ 2)) = N3.frac (-1323636408776375719081) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1323636408776375719081) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G012082F02AtanH3 = N3.frac (144565558748862890807141662689282341515341788974255) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_93759672fd46a857
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G012082F02AtanH4 = N3.frac (13286271288081933540296207) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_edaa21fa13b76e38
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-1323636408776375719081 : Int) * (13286271288081933540296207 : Int) * (((99 * 2 ^ 160 : Nat) : Int) : Int) = (-17586192413785442146162249947096775799361825767 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G012082F02AtanDown ^ 2)) * q11EdgeS002G012082F02AtanH4) = N3.frac (-17586192413785442146162249947096775799361825767) (((99 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 160 : Nat) : Int) + (-17586192413785442146162249947096775799361825767 : Int) * 7) * (((693 * 2 ^ 160 : Nat) : Int) : Int) = (144565558748862890807141662689282341515341788974255 : Int) * 7 * ((99 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS002G012082F02AtanDown ^ 2)) * q11EdgeS002G012082F02AtanH4)) = N3.frac (144565558748862890807141662689282341515341788974255) (((693 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (144565558748862890807141662689282341515341788974255 : Int) * ((693 * 2 ^ 160 : Nat) : Int) = (144565558748862890807141662689282341515341788974255 : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS002G012082F02AtanDown ^ 2)) * q11EdgeS002G012082F02AtanH4)) = q11EdgeS002G012082F02AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G012082F02AtanDown ^ 2) 3 2 q11EdgeS002G012082F02AtanH4 q11EdgeS002G012082F02AtanH3 q11EdgeS002G012082F02AtanH4_exact hBridge33
private theorem root158SharedFracBridge_9cd48d813dc24907 : q11EdgeS002G012082F02AtanH2 = N3.frac (174781179243763552171246126724484175715862461641674858430264430940097029499) (((495 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS002G012082F02AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G012082F02AtanH2_exact : hsum (-q11EdgeS002G012082F02AtanDown ^ 2) 2 4 = q11EdgeS002G012082F02AtanH2 := by
  have hBridge1 : q11EdgeS002G012082F02AtanDown = N3.frac (36381814259) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (36381814259 : Int) * (36381814259 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1323636408776375719081 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G012082F02AtanDown * q11EdgeS002G012082F02AtanDown) = N3.frac (1323636408776375719081) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G012082F02AtanDown ^ 2) = (q11EdgeS002G012082F02AtanDown * q11EdgeS002G012082F02AtanDown) := pow_two q11EdgeS002G012082F02AtanDown
  have hBridge8 : (q11EdgeS002G012082F02AtanDown ^ 2) = N3.frac (1323636408776375719081) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G012082F02AtanDown ^ 2)) = N3.frac (-1323636408776375719081) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1323636408776375719081) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G012082F02AtanH2 = N3.frac (174781179243763552171246126724484175715862461641674858430264430940097029499) (((495 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_9cd48d813dc24907
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G012082F02AtanH3 = N3.frac (144565558748862890807141662689282341515341788974255) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_93759672fd46a857
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((99 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-1323636408776375719081 : Int) * (144565558748862890807141662689282341515341788974255 : Int) * (((99 * 2 ^ 240 : Nat) : Int) : Int) = (-27336033859299291500065169812951470211688829802283684754916597574465665 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G012082F02AtanDown ^ 2)) * q11EdgeS002G012082F02AtanH3) = N3.frac (-27336033859299291500065169812951470211688829802283684754916597574465665) (((99 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((495 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 240 : Nat) : Int) + (-27336033859299291500065169812951470211688829802283684754916597574465665 : Int) * 5) * (((495 * 2 ^ 240 : Nat) : Int) : Int) = (174781179243763552171246126724484175715862461641674858430264430940097029499 : Int) * 5 * ((99 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS002G012082F02AtanDown ^ 2)) * q11EdgeS002G012082F02AtanH3)) = N3.frac (174781179243763552171246126724484175715862461641674858430264430940097029499) (((495 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((495 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt31 : (((495 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt32 : (174781179243763552171246126724484175715862461641674858430264430940097029499 : Int) * ((495 * 2 ^ 240 : Nat) : Int) = (174781179243763552171246126724484175715862461641674858430264430940097029499 : Int) * ((495 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS002G012082F02AtanDown ^ 2)) * q11EdgeS002G012082F02AtanH3)) = q11EdgeS002G012082F02AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G012082F02AtanDown ^ 2) 2 3 q11EdgeS002G012082F02AtanH3 q11EdgeS002G012082F02AtanH2 q11EdgeS002G012082F02AtanH3_exact hBridge33
private theorem root158SharedFracBridge_cc2514fc91cb1f6e : q11EdgeS002G012082F02AtanH1 = N3.frac (352206514194534248386864110614312899798961303718408074471950171462835545236044069258083546150364621) (((495 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS002G012082F02AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G012082F02AtanH1_exact : hsum (-q11EdgeS002G012082F02AtanDown ^ 2) 1 5 = q11EdgeS002G012082F02AtanH1 := by
  have hBridge1 : q11EdgeS002G012082F02AtanDown = N3.frac (36381814259) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (36381814259 : Int) * (36381814259 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1323636408776375719081 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G012082F02AtanDown * q11EdgeS002G012082F02AtanDown) = N3.frac (1323636408776375719081) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G012082F02AtanDown ^ 2) = (q11EdgeS002G012082F02AtanDown * q11EdgeS002G012082F02AtanDown) := pow_two q11EdgeS002G012082F02AtanDown
  have hBridge8 : (q11EdgeS002G012082F02AtanDown ^ 2) = N3.frac (1323636408776375719081) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G012082F02AtanDown ^ 2)) = N3.frac (-1323636408776375719081) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1323636408776375719081) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G012082F02AtanH1 = N3.frac (352206514194534248386864110614312899798961303718408074471950171462835545236044069258083546150364621) (((495 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_cc2514fc91cb1f6e
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G012082F02AtanH2 = N3.frac (174781179243763552171246126724484175715862461641674858430264430940097029499) (((495 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_9cd48d813dc24907
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((495 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt22 : (((495 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt23 : (-1323636408776375719081 : Int) * (174781179243763552171246126724484175715862461641674858430264430940097029499 : Int) * (((495 * 2 ^ 320 : Nat) : Int) : Int) = (-231346732415915208314470903663199110484942470439632569311693827830709517761621495705198194170419 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((495 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G012082F02AtanDown ^ 2)) * q11EdgeS002G012082F02AtanH2) = N3.frac (-231346732415915208314470903663199110484942470439632569311693827830709517761621495705198194170419) (((495 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((495 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt27 : (((495 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt28 : ((1 : Int) * ((495 * 2 ^ 320 : Nat) : Int) + (-231346732415915208314470903663199110484942470439632569311693827830709517761621495705198194170419 : Int) * 3) * (((495 * 2 ^ 320 : Nat) : Int) : Int) = (352206514194534248386864110614312899798961303718408074471950171462835545236044069258083546150364621 : Int) * 3 * ((495 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS002G012082F02AtanDown ^ 2)) * q11EdgeS002G012082F02AtanH2)) = N3.frac (352206514194534248386864110614312899798961303718408074471950171462835545236044069258083546150364621) (((495 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((495 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt31 : (((495 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt32 : (352206514194534248386864110614312899798961303718408074471950171462835545236044069258083546150364621 : Int) * ((495 * 2 ^ 320 : Nat) : Int) = (352206514194534248386864110614312899798961303718408074471950171462835545236044069258083546150364621 : Int) * ((495 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS002G012082F02AtanDown ^ 2)) * q11EdgeS002G012082F02AtanH2)) = q11EdgeS002G012082F02AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G012082F02AtanDown ^ 2) 1 4 q11EdgeS002G012082F02AtanH2 q11EdgeS002G012082F02AtanH1 q11EdgeS002G012082F02AtanH2_exact hBridge33
private theorem root158SharedFracBridge_2eacbc59c9bd93b9 : q11EdgeS002G012082F02AtanH0 = N3.frac (1277747496287423652968189427575122000504973587686048655261492860557955764238011572265612096525527805726626884976530792187819) (((495 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS002G012082F02AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G012082F02AtanH0_exact : hsum (-q11EdgeS002G012082F02AtanDown ^ 2) 0 6 = q11EdgeS002G012082F02AtanH0 := by
  have hBridge1 : q11EdgeS002G012082F02AtanDown = N3.frac (36381814259) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (36381814259 : Int) * (36381814259 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1323636408776375719081 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G012082F02AtanDown * q11EdgeS002G012082F02AtanDown) = N3.frac (1323636408776375719081) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G012082F02AtanDown ^ 2) = (q11EdgeS002G012082F02AtanDown * q11EdgeS002G012082F02AtanDown) := pow_two q11EdgeS002G012082F02AtanDown
  have hBridge8 : (q11EdgeS002G012082F02AtanDown ^ 2) = N3.frac (1323636408776375719081) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G012082F02AtanDown ^ 2)) = N3.frac (-1323636408776375719081) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1323636408776375719081) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G012082F02AtanH0 = N3.frac (1277747496287423652968189427575122000504973587686048655261492860557955764238011572265612096525527805726626884976530792187819) (((495 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_2eacbc59c9bd93b9
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G012082F02AtanH1 = N3.frac (352206514194534248386864110614312899798961303718408074471950171462835545236044069258083546150364621) (((495 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_cc2514fc91cb1f6e
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((495 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt22 : (((495 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt23 : (-1323636408776375719081 : Int) * (352206514194534248386864110614312899798961303718408074471950171462835545236044069258083546150364621 : Int) * (((495 * 2 ^ 400 : Nat) : Int) : Int) = (-466193365596098911490562566368877288230779764416983589683520929664808660324819076062353348140420834145185149979217033301 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((495 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G012082F02AtanDown ^ 2)) * q11EdgeS002G012082F02AtanH1) = N3.frac (-466193365596098911490562566368877288230779764416983589683520929664808660324819076062353348140420834145185149979217033301) (((495 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((495 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt27 : (((495 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt28 : ((1 : Int) * ((495 * 2 ^ 400 : Nat) : Int) + (-466193365596098911490562566368877288230779764416983589683520929664808660324819076062353348140420834145185149979217033301 : Int) * 1) * (((495 * 2 ^ 400 : Nat) : Int) : Int) = (1277747496287423652968189427575122000504973587686048655261492860557955764238011572265612096525527805726626884976530792187819 : Int) * 1 * ((495 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS002G012082F02AtanDown ^ 2)) * q11EdgeS002G012082F02AtanH1)) = N3.frac (1277747496287423652968189427575122000504973587686048655261492860557955764238011572265612096525527805726626884976530792187819) (((495 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((495 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt31 : (((495 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt32 : (1277747496287423652968189427575122000504973587686048655261492860557955764238011572265612096525527805726626884976530792187819 : Int) * ((495 * 2 ^ 400 : Nat) : Int) = (1277747496287423652968189427575122000504973587686048655261492860557955764238011572265612096525527805726626884976530792187819 : Int) * ((495 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS002G012082F02AtanDown ^ 2)) * q11EdgeS002G012082F02AtanH1)) = q11EdgeS002G012082F02AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G012082F02AtanDown ^ 2) 0 5 q11EdgeS002G012082F02AtanH1 q11EdgeS002G012082F02AtanH0 q11EdgeS002G012082F02AtanH1_exact hBridge33
theorem q11EdgeS002G012082F02AtanP0_exact : (q11EdgeS002G012082F02AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS002G012082F02AtanP0 := by
  have hBridge1 : q11EdgeS002G012082F02AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS002G012082F02AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_ba340ccc4fb5b5d0 : q11EdgeS002G012082F02AtanP1 = N3.frac (1323636408776375719081) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS002G012082F02AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G012082F02AtanP1_exact : (q11EdgeS002G012082F02AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS002G012082F02AtanP1 := by
  have hBridge1 : q11EdgeS002G012082F02AtanP1 = N3.frac (1323636408776375719081) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_ba340ccc4fb5b5d0
  have hBridge2 : q11EdgeS002G012082F02AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS002G012082F02AtanDown = N3.frac (36381814259) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (36381814259 : Int) * (36381814259 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1323636408776375719081 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G012082F02AtanDown * q11EdgeS002G012082F02AtanDown) = N3.frac (1323636408776375719081) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G012082F02AtanDown ^ 2) = (q11EdgeS002G012082F02AtanDown * q11EdgeS002G012082F02AtanDown) := pow_two q11EdgeS002G012082F02AtanDown
  have hBridge10 : (q11EdgeS002G012082F02AtanDown ^ 2) = N3.frac (1323636408776375719081) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (1323636408776375719081 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1323636408776375719081 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G012082F02AtanP0 * (q11EdgeS002G012082F02AtanDown ^ 2)) = N3.frac (1323636408776375719081) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1323636408776375719081 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (1323636408776375719081 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G012082F02AtanP0 * (q11EdgeS002G012082F02AtanDown ^ 2)) = q11EdgeS002G012082F02AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G012082F02AtanDown ^ 2) 0 q11EdgeS002G012082F02AtanP0 q11EdgeS002G012082F02AtanP1 q11EdgeS002G012082F02AtanP0_exact hBridge19
private theorem root158SharedFracBridge_115caa4ff83f5501 : q11EdgeS002G012082F02AtanP2 = N3.frac (1752013342638420800728343059274539827484561) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS002G012082F02AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G012082F02AtanP2_exact : (q11EdgeS002G012082F02AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS002G012082F02AtanP2 := by
  have hBridge1 : q11EdgeS002G012082F02AtanP2 = N3.frac (1752013342638420800728343059274539827484561) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_115caa4ff83f5501
  have hBridge2 : q11EdgeS002G012082F02AtanP1 = N3.frac (1323636408776375719081) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_ba340ccc4fb5b5d0
  have hBridge3 : q11EdgeS002G012082F02AtanDown = N3.frac (36381814259) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (36381814259 : Int) * (36381814259 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1323636408776375719081 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G012082F02AtanDown * q11EdgeS002G012082F02AtanDown) = N3.frac (1323636408776375719081) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G012082F02AtanDown ^ 2) = (q11EdgeS002G012082F02AtanDown * q11EdgeS002G012082F02AtanDown) := pow_two q11EdgeS002G012082F02AtanDown
  have hBridge10 : (q11EdgeS002G012082F02AtanDown ^ 2) = N3.frac (1323636408776375719081) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1323636408776375719081 : Int) * (1323636408776375719081 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (1752013342638420800728343059274539827484561 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G012082F02AtanP1 * (q11EdgeS002G012082F02AtanDown ^ 2)) = N3.frac (1752013342638420800728343059274539827484561) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1752013342638420800728343059274539827484561 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (1752013342638420800728343059274539827484561 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G012082F02AtanP1 * (q11EdgeS002G012082F02AtanDown ^ 2)) = q11EdgeS002G012082F02AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G012082F02AtanDown ^ 2) 1 q11EdgeS002G012082F02AtanP1 q11EdgeS002G012082F02AtanP2 q11EdgeS002G012082F02AtanP1_exact hBridge19
private theorem root158SharedFracBridge_82398e38a49a7340 : q11EdgeS002G012082F02AtanP3 = N3.frac (2319028648978213170198958177713618134286530262255587733800608441) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS002G012082F02AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G012082F02AtanP3_exact : (q11EdgeS002G012082F02AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS002G012082F02AtanP3 := by
  have hBridge1 : q11EdgeS002G012082F02AtanP3 = N3.frac (2319028648978213170198958177713618134286530262255587733800608441) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_82398e38a49a7340
  have hBridge2 : q11EdgeS002G012082F02AtanP2 = N3.frac (1752013342638420800728343059274539827484561) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_115caa4ff83f5501
  have hBridge3 : q11EdgeS002G012082F02AtanDown = N3.frac (36381814259) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (36381814259 : Int) * (36381814259 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1323636408776375719081 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G012082F02AtanDown * q11EdgeS002G012082F02AtanDown) = N3.frac (1323636408776375719081) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G012082F02AtanDown ^ 2) = (q11EdgeS002G012082F02AtanDown * q11EdgeS002G012082F02AtanDown) := pow_two q11EdgeS002G012082F02AtanDown
  have hBridge10 : (q11EdgeS002G012082F02AtanDown ^ 2) = N3.frac (1323636408776375719081) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1752013342638420800728343059274539827484561 : Int) * (1323636408776375719081 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (2319028648978213170198958177713618134286530262255587733800608441 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G012082F02AtanP2 * (q11EdgeS002G012082F02AtanDown ^ 2)) = N3.frac (2319028648978213170198958177713618134286530262255587733800608441) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (2319028648978213170198958177713618134286530262255587733800608441 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (2319028648978213170198958177713618134286530262255587733800608441 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G012082F02AtanP2 * (q11EdgeS002G012082F02AtanDown ^ 2)) = q11EdgeS002G012082F02AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G012082F02AtanDown ^ 2) 2 q11EdgeS002G012082F02AtanP2 q11EdgeS002G012082F02AtanP3 q11EdgeS002G012082F02AtanP2_exact hBridge19
private theorem root158SharedFracBridge_e72b2a880850e51f : q11EdgeS002G012082F02AtanP4 = N3.frac (3069550752783052485780341833606799955010140226608230679147846984899450515456693362721) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS002G012082F02AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G012082F02AtanP4_exact : (q11EdgeS002G012082F02AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS002G012082F02AtanP4 := by
  have hBridge1 : q11EdgeS002G012082F02AtanP4 = N3.frac (3069550752783052485780341833606799955010140226608230679147846984899450515456693362721) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_e72b2a880850e51f
  have hBridge2 : q11EdgeS002G012082F02AtanP3 = N3.frac (2319028648978213170198958177713618134286530262255587733800608441) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_82398e38a49a7340
  have hBridge3 : q11EdgeS002G012082F02AtanDown = N3.frac (36381814259) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (36381814259 : Int) * (36381814259 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1323636408776375719081 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G012082F02AtanDown * q11EdgeS002G012082F02AtanDown) = N3.frac (1323636408776375719081) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G012082F02AtanDown ^ 2) = (q11EdgeS002G012082F02AtanDown * q11EdgeS002G012082F02AtanDown) := pow_two q11EdgeS002G012082F02AtanDown
  have hBridge10 : (q11EdgeS002G012082F02AtanDown ^ 2) = N3.frac (1323636408776375719081) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (2319028648978213170198958177713618134286530262255587733800608441 : Int) * (1323636408776375719081 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (3069550752783052485780341833606799955010140226608230679147846984899450515456693362721 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G012082F02AtanP3 * (q11EdgeS002G012082F02AtanDown ^ 2)) = N3.frac (3069550752783052485780341833606799955010140226608230679147846984899450515456693362721) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (3069550752783052485780341833606799955010140226608230679147846984899450515456693362721 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (3069550752783052485780341833606799955010140226608230679147846984899450515456693362721 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G012082F02AtanP3 * (q11EdgeS002G012082F02AtanDown ^ 2)) = q11EdgeS002G012082F02AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G012082F02AtanDown ^ 2) 3 q11EdgeS002G012082F02AtanP3 q11EdgeS002G012082F02AtanP4 q11EdgeS002G012082F02AtanP3_exact hBridge19
private theorem root158SharedFracBridge_87923310ff46a894 : q11EdgeS002G012082F02AtanP5 = N3.frac (4062969134970580268501329977285315795304648980006340546462266067222473616667114724608931960765036333779401) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS002G012082F02AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G012082F02AtanP5_exact : (q11EdgeS002G012082F02AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS002G012082F02AtanP5 := by
  have hBridge1 : q11EdgeS002G012082F02AtanP5 = N3.frac (4062969134970580268501329977285315795304648980006340546462266067222473616667114724608931960765036333779401) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_87923310ff46a894
  have hBridge2 : q11EdgeS002G012082F02AtanP4 = N3.frac (3069550752783052485780341833606799955010140226608230679147846984899450515456693362721) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_e72b2a880850e51f
  have hBridge3 : q11EdgeS002G012082F02AtanDown = N3.frac (36381814259) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (36381814259 : Int) * (36381814259 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1323636408776375719081 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G012082F02AtanDown * q11EdgeS002G012082F02AtanDown) = N3.frac (1323636408776375719081) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G012082F02AtanDown ^ 2) = (q11EdgeS002G012082F02AtanDown * q11EdgeS002G012082F02AtanDown) := pow_two q11EdgeS002G012082F02AtanDown
  have hBridge10 : (q11EdgeS002G012082F02AtanDown ^ 2) = N3.frac (1323636408776375719081) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (3069550752783052485780341833606799955010140226608230679147846984899450515456693362721 : Int) * (1323636408776375719081 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (4062969134970580268501329977285315795304648980006340546462266067222473616667114724608931960765036333779401 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G012082F02AtanP4 * (q11EdgeS002G012082F02AtanDown ^ 2)) = N3.frac (4062969134970580268501329977285315795304648980006340546462266067222473616667114724608931960765036333779401) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (4062969134970580268501329977285315795304648980006340546462266067222473616667114724608931960765036333779401 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (4062969134970580268501329977285315795304648980006340546462266067222473616667114724608931960765036333779401 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G012082F02AtanP4 * (q11EdgeS002G012082F02AtanDown ^ 2)) = q11EdgeS002G012082F02AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G012082F02AtanDown ^ 2) 4 q11EdgeS002G012082F02AtanP4 q11EdgeS002G012082F02AtanP5 q11EdgeS002G012082F02AtanP4_exact hBridge19
private theorem root158SharedFracBridge_a2e24345f9fd05ee : q11EdgeS002G012082F02AtanP6 = N3.frac (5377893874781716636041468754094207105762457288478270673458786798457649823412622504348757846187212462387613766552682381800450481) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS002G012082F02AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G012082F02AtanP6_exact : (q11EdgeS002G012082F02AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS002G012082F02AtanP6 := by
  have hBridge1 : q11EdgeS002G012082F02AtanP6 = N3.frac (5377893874781716636041468754094207105762457288478270673458786798457649823412622504348757846187212462387613766552682381800450481) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_a2e24345f9fd05ee
  have hBridge2 : q11EdgeS002G012082F02AtanP5 = N3.frac (4062969134970580268501329977285315795304648980006340546462266067222473616667114724608931960765036333779401) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_87923310ff46a894
  have hBridge3 : q11EdgeS002G012082F02AtanDown = N3.frac (36381814259) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (36381814259 : Int) * (36381814259 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1323636408776375719081 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G012082F02AtanDown * q11EdgeS002G012082F02AtanDown) = N3.frac (1323636408776375719081) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G012082F02AtanDown ^ 2) = (q11EdgeS002G012082F02AtanDown * q11EdgeS002G012082F02AtanDown) := pow_two q11EdgeS002G012082F02AtanDown
  have hBridge10 : (q11EdgeS002G012082F02AtanDown ^ 2) = N3.frac (1323636408776375719081) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (4062969134970580268501329977285315795304648980006340546462266067222473616667114724608931960765036333779401 : Int) * (1323636408776375719081 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (5377893874781716636041468754094207105762457288478270673458786798457649823412622504348757846187212462387613766552682381800450481 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G012082F02AtanP5 * (q11EdgeS002G012082F02AtanDown ^ 2)) = N3.frac (5377893874781716636041468754094207105762457288478270673458786798457649823412622504348757846187212462387613766552682381800450481) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (5377893874781716636041468754094207105762457288478270673458786798457649823412622504348757846187212462387613766552682381800450481 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (5377893874781716636041468754094207105762457288478270673458786798457649823412622504348757846187212462387613766552682381800450481 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G012082F02AtanP5 * (q11EdgeS002G012082F02AtanDown ^ 2)) = q11EdgeS002G012082F02AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G012082F02AtanDown ^ 2) 5 q11EdgeS002G012082F02AtanP5 q11EdgeS002G012082F02AtanP6 q11EdgeS002G012082F02AtanP5_exact hBridge19
def q11EdgeS002G012082F02AtanSeries : QI := ⟨((730587767492031302630907151704599778159063453850168692639407609348735277081526398765015213964028108926760186515510102935585300243943849561904237710326424136243 : Rat) / (6435 * 2 ^ 520)), ((730587767512119754745891522409893352966197190048338434510087111452902804272027044073358214447033838354580685790102123833432177702057623666757312114518917912013 : Rat) / (6435 * 2 ^ 520))⟩
def q11EdgeS002G012082F02AtanShifted : QI := ⟨((730587767492031302630907151704599778159063453850168692639407609348735277081526398765015213964028108926760186515510102935585300243943849561904237710326424136243 : Rat) / (6435 * 2 ^ 520)), ((730587767512119754745891522409893352966197190048338434510087111452902804272027044073358214447033838354580685790102123833432177702057623666757312114518917912013 : Rat) / (6435 * 2 ^ 520))⟩
def q11EdgeS002G012082F02AtanPositive : QI := ⟨((647818657875162130097558470759954798706515146235538126215435525702232203948864495120303858078614191126804001929268246232193483228369132589799857175720348388993120008006906151 : Rat) / (122737884521484375 * 2 ^ 520)), ((647818657875545286916433245751231439762516906056540927257105400704048437640349596366336390321311249254518963505610507948102375514052272818233948255167864549635835169905200857 : Rat) / (122737884521484375 * 2 ^ 520))⟩
def q11EdgeS002G012082F02AtanValue : QI := ⟨((1690740281187 : Rat) / 1099511627776), ((1690740281189 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_ce28e8857e26eaec : q11EdgeS002G012082F02AtanSeries.lo = N3.frac (730587767492031302630907151704599778159063453850168692639407609348735277081526398765015213964028108926760186515510102935585300243943849561904237710326424136243) (((6435 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G012082F02AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_ccf2c709dbf3545d : q11EdgeS002G012082F02AtanSeries.hi = N3.frac (730587767512119754745891522409893352966197190048338434510087111452902804272027044073358214447033838354580685790102123833432177702057623666757312114518917912013) (((6435 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G012082F02AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G012082F02AtanSeries_exact : atser q11EdgeS002G012082F02AtanRatio = q11EdgeS002G012082F02AtanSeries := by
  refine q11Atser082_exact q11EdgeS002G012082F02AtanRatio q11EdgeS002G012082F02AtanDown q11EdgeS002G012082F02AtanUp q11EdgeS002G012082F02AtanH0 q11EdgeS002G012082F02AtanP6 q11EdgeS002G012082F02AtanSeries
    q11EdgeS002G012082F02AtanDown_exact q11EdgeS002G012082F02AtanUp_exact q11EdgeS002G012082F02AtanH0_exact q11EdgeS002G012082F02AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G012082F02AtanDown = N3.frac (36381814259) (1099511627776) := rfl
  have hBridge5 : q11EdgeS002G012082F02AtanUp = N3.frac (9095453565) (274877906944) := rfl
  have hBridge6 : q11EdgeS002G012082F02AtanH0 = N3.frac (1277747496287423652968189427575122000504973587686048655261492860557955764238011572265612096525527805726626884976530792187819) (((495 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_2eacbc59c9bd93b9
  have hBridge7 : q11EdgeS002G012082F02AtanP6 = N3.frac (5377893874781716636041468754094207105762457288478270673458786798457649823412622504348757846187212462387613766552682381800450481) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_a2e24345f9fd05ee
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt10 : (0 : Int) * 1099511627776 ≤ (36381814259 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 36381814259 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS002G012082F02AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((495 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt14 : (((495 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt15 : (36381814259 : Int) * (1277747496287423652968189427575122000504973587686048655261492860557955764238011572265612096525527805726626884976530792187819 : Int) * (((495 * 2 ^ 440 : Nat) : Int) : Int) = (46486772079831339419931941789565621391636453272894671781360356327874133719245731689660055108735331879885975859811900855571359100311121 : Int) * 1099511627776 * ((495 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS002G012082F02AtanDown * q11EdgeS002G012082F02AtanH0) = N3.frac (46486772079831339419931941789565621391636453272894671781360356327874133719245731689660055108735331879885975859811900855571359100311121) (((495 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (36381814259 : Int) * (5377893874781716636041468754094207105762457288478270673458786798457649823412622504348757846187212462387613766552682381800450481 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (195657536056922218821631021233007588709727689644837224399304422392967483553062181469299927717352055147556187716951077152885711402269208579 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS002G012082F02AtanDown * q11EdgeS002G012082F02AtanP6) = N3.frac (195657536056922218821631021233007588709727689644837224399304422392967483553062181469299927717352055147556187716951077152885711402269208579) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (195657536056922218821631021233007588709727689644837224399304422392967483553062181469299927717352055147556187716951077152885711402269208579 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (195657536056922218821631021233007588709727689644837224399304422392967483553062181469299927717352055147556187716951077152885711402269208579 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS002G012082F02AtanDown * q11EdgeS002G012082F02AtanP6) / (13 : Rat)) = N3.frac (195657536056922218821631021233007588709727689644837224399304422392967483553062181469299927717352055147556187716951077152885711402269208579) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((495 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt30 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt32 : ((46486772079831339419931941789565621391636453272894671781360356327874133719245731689660055108735331879885975859811900855571359100311121 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (195657536056922218821631021233007588709727689644837224399304422392967483553062181469299927717352055147556187716951077152885711402269208579 : Int) * ((495 * 2 ^ 440 : Nat) : Int)) * (((6435 * 2 ^ 520 : Nat) : Int) : Int) = (730587767492031302630907151704599778159063453850168692639407609348735277081526398765015213964028108926760186515510102935585300243943849561904237710326424136243 : Int) * ((495 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS002G012082F02AtanDown * q11EdgeS002G012082F02AtanH0) - ((q11EdgeS002G012082F02AtanDown * q11EdgeS002G012082F02AtanP6) / (13 : Rat))) = N3.frac (730587767492031302630907151704599778159063453850168692639407609348735277081526398765015213964028108926760186515510102935585300243943849561904237710326424136243) (((6435 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((495 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt35 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt37 : ((46486772079831339419931941789565621391636453272894671781360356327874133719245731689660055108735331879885975859811900855571359100311121 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (195657536056922218821631021233007588709727689644837224399304422392967483553062181469299927717352055147556187716951077152885711402269208579 : Int) * ((495 * 2 ^ 440 : Nat) : Int)) * (((6435 * 2 ^ 520 : Nat) : Int) : Int) = (730587767492031302824608112400952774792478164870846205462038022097124129236837776934053022681559668581367114955688637531665926083725415943261091998572940629453 : Int) * ((495 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS002G012082F02AtanDown * q11EdgeS002G012082F02AtanH0) + ((q11EdgeS002G012082F02AtanDown * q11EdgeS002G012082F02AtanP6) / (13 : Rat))) = N3.frac (730587767492031302824608112400952774792478164870846205462038022097124129236837776934053022681559668581367114955688637531665926083725415943261091998572940629453) (((6435 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((9095453565 : Int) * 1099511627776 - (36381814259 : Int) * 274877906944) * (1099511627776 : Int) = (1 : Int) * 274877906944 * 1099511627776 := rfl
  have hBridge43 : (q11EdgeS002G012082F02AtanUp - q11EdgeS002G012082F02AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt47 : ((730587767492031302824608112400952774792478164870846205462038022097124129236837776934053022681559668581367114955688637531665926083725415943261091998572940629453 : Int) * 1099511627776 + (1 : Int) * ((6435 * 2 ^ 520 : Nat) : Int)) * (((6435 * 2 ^ 520 : Nat) : Int) : Int) = (730587767512119754745891522409893352966197190048338434510087111452902804272027044073358214447033838354580685790102123833432177702057623666757312114518917912013 : Int) * ((6435 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS002G012082F02AtanDown * q11EdgeS002G012082F02AtanH0) + ((q11EdgeS002G012082F02AtanDown * q11EdgeS002G012082F02AtanP6) / (13 : Rat))) + (q11EdgeS002G012082F02AtanUp - q11EdgeS002G012082F02AtanDown)) = N3.frac (730587767512119754745891522409893352966197190048338434510087111452902804272027044073358214447033838354580685790102123833432177702057623666757312114518917912013) (((6435 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS002G012082F02AtanSeries.lo = N3.frac (730587767492031302630907151704599778159063453850168692639407609348735277081526398765015213964028108926760186515510102935585300243943849561904237710326424136243) (((6435 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_ce28e8857e26eaec
  have hBridge52 : q11EdgeS002G012082F02AtanSeries.hi = N3.frac (730587767512119754745891522409893352966197190048338434510087111452902804272027044073358214447033838354580685790102123833432177702057623666757312114518917912013) (((6435 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_ccf2c709dbf3545d
  have hInt53 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt54 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt55 : (730587767492031302630907151704599778159063453850168692639407609348735277081526398765015213964028108926760186515510102935585300243943849561904237710326424136243 : Int) * ((6435 * 2 ^ 520 : Nat) : Int) = (730587767492031302630907151704599778159063453850168692639407609348735277081526398765015213964028108926760186515510102935585300243943849561904237710326424136243 : Int) * ((6435 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS002G012082F02AtanDown * q11EdgeS002G012082F02AtanH0) - ((q11EdgeS002G012082F02AtanDown * q11EdgeS002G012082F02AtanP6) / (13 : Rat))) = q11EdgeS002G012082F02AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt58 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt59 : (730587767512119754745891522409893352966197190048338434510087111452902804272027044073358214447033838354580685790102123833432177702057623666757312114518917912013 : Int) * ((6435 * 2 ^ 520 : Nat) : Int) = (730587767512119754745891522409893352966197190048338434510087111452902804272027044073358214447033838354580685790102123833432177702057623666757312114518917912013 : Int) * ((6435 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS002G012082F02AtanDown * q11EdgeS002G012082F02AtanH0) + ((q11EdgeS002G012082F02AtanDown * q11EdgeS002G012082F02AtanP6) / (13 : Rat))) + (q11EdgeS002G012082F02AtanUp - q11EdgeS002G012082F02AtanDown)) = q11EdgeS002G012082F02AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_8728fff094cc5e3f : q11EdgeS002G012082F02AtanShifted.lo = N3.frac (730587767492031302630907151704599778159063453850168692639407609348735277081526398765015213964028108926760186515510102935585300243943849561904237710326424136243) (((6435 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G012082F02AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_e8aa3e7fd6c13006 : q11EdgeS002G012082F02AtanShifted.hi = N3.frac (730587767512119754745891522409893352966197190048338434510087111452902804272027044073358214447033838354580685790102123833432177702057623666757312114518917912013) (((6435 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G012082F02AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G012082F02AtanShifted_exact : atanS q11EdgeS002G012082F02AtanReduced = q11EdgeS002G012082F02AtanShifted := by
  refine q11AtanS082_exact q11EdgeS002G012082F02AtanReduced q11EdgeS002G012082F02AtanRatio q11EdgeS002G012082F02AtanIndex q11EdgeS002G012082F02AtanSeries q11EdgeS002G012082F02AtanShifted
    q11EdgeS002G012082F02AtanIndex_exact q11EdgeS002G012082F02AtanRatio_exact q11EdgeS002G012082F02AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G012082F02AtanSeries.lo = N3.frac (730587767492031302630907151704599778159063453850168692639407609348735277081526398765015213964028108926760186515510102935585300243943849561904237710326424136243) (((6435 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_ce28e8857e26eaec
  have hBridge5 : q11EdgeS002G012082F02AtanSeries.hi = N3.frac (730587767512119754745891522409893352966197190048338434510087111452902804272027044073358214447033838354580685790102123833432177702057623666757312114518917912013) (((6435 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_ccf2c709dbf3545d
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt8 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt9 : ((0 : Int) * ((6435 * 2 ^ 520 : Nat) : Int) + (730587767492031302630907151704599778159063453850168692639407609348735277081526398765015213964028108926760186515510102935585300243943849561904237710326424136243 : Int) * 1) * (((6435 * 2 ^ 520 : Nat) : Int) : Int) = (730587767492031302630907151704599778159063453850168692639407609348735277081526398765015213964028108926760186515510102935585300243943849561904237710326424136243 : Int) * 1 * ((6435 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS002G012082F02AtanSeries.lo) = N3.frac (730587767492031302630907151704599778159063453850168692639407609348735277081526398765015213964028108926760186515510102935585300243943849561904237710326424136243) (((6435 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt13 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt14 : ((0 : Int) * ((6435 * 2 ^ 520 : Nat) : Int) + (730587767512119754745891522409893352966197190048338434510087111452902804272027044073358214447033838354580685790102123833432177702057623666757312114518917912013 : Int) * 1) * (((6435 * 2 ^ 520 : Nat) : Int) : Int) = (730587767512119754745891522409893352966197190048338434510087111452902804272027044073358214447033838354580685790102123833432177702057623666757312114518917912013 : Int) * 1 * ((6435 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS002G012082F02AtanSeries.hi) = N3.frac (730587767512119754745891522409893352966197190048338434510087111452902804272027044073358214447033838354580685790102123833432177702057623666757312114518917912013) (((6435 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS002G012082F02AtanShifted.lo = N3.frac (730587767492031302630907151704599778159063453850168692639407609348735277081526398765015213964028108926760186515510102935585300243943849561904237710326424136243) (((6435 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_8728fff094cc5e3f
  have hBridge17 : q11EdgeS002G012082F02AtanShifted.hi = N3.frac (730587767512119754745891522409893352966197190048338434510087111452902804272027044073358214447033838354580685790102123833432177702057623666757312114518917912013) (((6435 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_e8aa3e7fd6c13006
  have hInt18 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt19 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt20 : (730587767492031302630907151704599778159063453850168692639407609348735277081526398765015213964028108926760186515510102935585300243943849561904237710326424136243 : Int) * ((6435 * 2 ^ 520 : Nat) : Int) = (730587767492031302630907151704599778159063453850168692639407609348735277081526398765015213964028108926760186515510102935585300243943849561904237710326424136243 : Int) * ((6435 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS002G012082F02AtanSeries.lo) = q11EdgeS002G012082F02AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt23 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt24 : (730587767512119754745891522409893352966197190048338434510087111452902804272027044073358214447033838354580685790102123833432177702057623666757312114518917912013 : Int) * ((6435 * 2 ^ 520 : Nat) : Int) = (730587767512119754745891522409893352966197190048338434510087111452902804272027044073358214447033838354580685790102123833432177702057623666757312114518917912013 : Int) * ((6435 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS002G012082F02AtanSeries.hi) = q11EdgeS002G012082F02AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS002G012082F02AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_9bfa041ae25545f6 : q11EdgeS002G012082F02AtanPositive.lo = N3.frac (647818657875162130097558470759954798706515146235538126215435525702232203948864495120303858078614191126804001929268246232193483228369132589799857175720348388993120008006906151) (((122737884521484375 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G012082F02AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_af5c0ee27b0c7b0d : q11EdgeS002G012082F02AtanPositive.hi = N3.frac (647818657875545286916433245751231439762516906056540927257105400704048437640349596366336390321311249254518963505610507948102375514052272818233948255167864549635835169905200857) (((122737884521484375 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G012082F02AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G012082F02AtanPositive_exact : atanP q11EdgeS002G012082F02AtanMagnitude = q11EdgeS002G012082F02AtanPositive := by
  refine q11AtanP082_exact q11EdgeS002G012082F02AtanMagnitude q11EdgeS002G012082F02AtanReduced q11EdgeS002G012082F02AtanShifted q11EdgeS002G012082F02AtanPositive
    q11EdgeS002G012082F02AtanReduced_exact q11EdgeS002G012082F02AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G012082F02AtanMagnitude = N3.frac (6147834170359296434501) (203426098675000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (203426098675000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 203426098674999999999 rfl
  have hInt7 : (1 : Int) * 203426098675000000000 < (6147834170359296434501 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5944408071684296434500 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS002G012082F02AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS002G012082F02AtanShifted.lo = N3.frac (730587767492031302630907151704599778159063453850168692639407609348735277081526398765015213964028108926760186515510102935585300243943849561904237710326424136243) (((6435 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_8728fff094cc5e3f
  have hBridge24 : q11EdgeS002G012082F02AtanShifted.hi = N3.frac (730587767512119754745891522409893352966197190048338434510087111452902804272027044073358214447033838354580685790102123833432177702057623666757312114518917912013) (((6435 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_e8aa3e7fd6c13006
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt32 : (((122737884521484375 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 122737884521484375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 122737884521484374)
  have hInt33 : ((157079632679489661923 : Int) * ((6435 * 2 ^ 520 : Nat) : Int) - (730587767512119754745891522409893352966197190048338434510087111452902804272027044073358214447033838354580685790102123833432177702057623666757312114518917912013 : Int) * 100000000000000000000) * (((122737884521484375 * 2 ^ 520 : Nat) : Int) : Int) = (647818657875162130097558470759954798706515146235538126215435525702232203948864495120303858078614191126804001929268246232193483228369132589799857175720348388993120008006906151 : Int) * 100000000000000000000 * ((6435 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS002G012082F02AtanShifted.hi) = N3.frac (647818657875162130097558470759954798706515146235538126215435525702232203948864495120303858078614191126804001929268246232193483228369132589799857175720348388993120008006906151) (((122737884521484375 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt42 : (((122737884521484375 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 122737884521484375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 122737884521484374)
  have hInt43 : ((314159265358979323847 : Int) * ((6435 * 2 ^ 520 : Nat) : Int) - (730587767492031302630907151704599778159063453850168692639407609348735277081526398765015213964028108926760186515510102935585300243943849561904237710326424136243 : Int) * 200000000000000000000) * (((122737884521484375 * 2 ^ 520 : Nat) : Int) : Int) = (647818657875545286916433245751231439762516906056540927257105400704048437640349596366336390321311249254518963505610507948102375514052272818233948255167864549635835169905200857 : Int) * 200000000000000000000 * ((6435 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS002G012082F02AtanShifted.lo) = N3.frac (647818657875545286916433245751231439762516906056540927257105400704048437640349596366336390321311249254518963505610507948102375514052272818233948255167864549635835169905200857) (((122737884521484375 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS002G012082F02AtanPositive.lo = N3.frac (647818657875162130097558470759954798706515146235538126215435525702232203948864495120303858078614191126804001929268246232193483228369132589799857175720348388993120008006906151) (((122737884521484375 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_9bfa041ae25545f6
  have hBridge46 : q11EdgeS002G012082F02AtanPositive.hi = N3.frac (647818657875545286916433245751231439762516906056540927257105400704048437640349596366336390321311249254518963505610507948102375514052272818233948255167864549635835169905200857) (((122737884521484375 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_af5c0ee27b0c7b0d
  have hInt47 : (((122737884521484375 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 122737884521484375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 122737884521484374)
  have hInt48 : (((122737884521484375 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 122737884521484375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 122737884521484374)
  have hInt49 : (647818657875162130097558470759954798706515146235538126215435525702232203948864495120303858078614191126804001929268246232193483228369132589799857175720348388993120008006906151 : Int) * ((122737884521484375 * 2 ^ 520 : Nat) : Int) = (647818657875162130097558470759954798706515146235538126215435525702232203948864495120303858078614191126804001929268246232193483228369132589799857175720348388993120008006906151 : Int) * ((122737884521484375 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS002G012082F02AtanShifted.hi) = q11EdgeS002G012082F02AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((122737884521484375 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 122737884521484375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 122737884521484374)
  have hInt52 : (((122737884521484375 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 122737884521484375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 122737884521484374)
  have hInt53 : (647818657875545286916433245751231439762516906056540927257105400704048437640349596366336390321311249254518963505610507948102375514052272818233948255167864549635835169905200857 : Int) * ((122737884521484375 * 2 ^ 520 : Nat) : Int) = (647818657875545286916433245751231439762516906056540927257105400704048437640349596366336390321311249254518963505610507948102375514052272818233948255167864549635835169905200857 : Int) * ((122737884521484375 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS002G012082F02AtanShifted.lo) = q11EdgeS002G012082F02AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS002G012082F02AtanValue_exact : atanI q11EdgeS002G012082F02AtanArgument = q11EdgeS002G012082F02AtanValue := by
  refine q11AtanI082_exact q11EdgeS002G012082F02AtanArgument q11EdgeS002G012082F02AtanMagnitude q11EdgeS002G012082F02AtanPositive q11EdgeS002G012082F02AtanValue
    q11EdgeS002G012082F02AtanMagnitude_exact q11EdgeS002G012082F02AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G012082F02AtanArgument = N3.frac (6147834170359296434501) (203426098675000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (203426098675000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 203426098674999999999 rfl
  have hInt7 : (0 : Int) * 203426098675000000000 ≤ (6147834170359296434501 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6147834170359296434501 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS002G012082F02AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS002G012082F02AtanPositive.lo = N3.frac (647818657875162130097558470759954798706515146235538126215435525702232203948864495120303858078614191126804001929268246232193483228369132589799857175720348388993120008006906151) (((122737884521484375 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_9bfa041ae25545f6
  have hBridge10 : q11EdgeS002G012082F02AtanPositive.hi = N3.frac (647818657875545286916433245751231439762516906056540927257105400704048437640349596366336390321311249254518963505610507948102375514052272818233948255167864549635835169905200857) (((122737884521484375 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_af5c0ee27b0c7b0d
  have hInt11 : 0 < ((122737884521484375 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 122737884521484375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 122737884521484374)
  have hInt12 : (1690740281187 : Int) * ((122737884521484375 * 2 ^ 520 : Nat) : Int) ≤ (647818657875162130097558470759954798706515146235538126215435525702232203948864495120303858078614191126804001929268246232193483228369132589799857175720348388993120008006906151 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 64115347805337841753571213692578032472128551498292974908722517553348689718299143617829783593426307534794934346003315813824240716640496960635150912664167268587535535676850176 rfl
  have hInt13 : (647818657875162130097558470759954798706515146235538126215435525702232203948864495120303858078614191126804001929268246232193483228369132589799857175720348388993120008006906151 : Int) * 1099511627776 < ((1690740281187 : Int)+1) * ((122737884521484375 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 357170023430895616917126300289133978418153279827449463497777081520623729878982471595647077288917557490524181901213665325062020200814953125328230588088523931412464464323149823 rfl
  have hBridge14 : (rdn q11EdgeS002G012082F02AtanPositive.lo) = N3.frac (1690740281187) 1099511627776 := root129_rdn_cert (1690740281187 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((122737884521484375 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 122737884521484375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 122737884521484374)
  have hInt16 : ((1690740281189 : Int)-1) * ((122737884521484375 * 2 ^ 520 : Nat) : Int) < (647818657875545286916433245751231439762516906056540927257105400704048437640349596366336390321311249254518963505610507948102375514052272818233948255167864549635835169905200857 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 64115354183582234447189507521032536693230886154463204971640981025773331998412916423399193161450744662850889459179367019456712524021009169051201960249130083696921888300204031 rfl
  have hInt17 : (647818657875545286916433245751231439762516906056540927257105400704048437640349596366336390321311249254518963505610507948102375514052272818233948255167864549635835169905200857 : Int) * 1099511627776 ≤ (1690740281189 : Int) * ((122737884521484375 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 357170017052651224223508006460679474197050945171279233434858618048199087598868698790077667720893120362468226788037614119429548393434440916912179540503561116303078111699795968 rfl
  have hBridge18 : (rup q11EdgeS002G012082F02AtanPositive.hi) = N3.frac (1690740281189) 1099511627776 := root129_rup_cert (1690740281189 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS002G012082F02AtanValue.lo = N3.frac (1690740281187) (1099511627776) := rfl
  have hBridge20 : q11EdgeS002G012082F02AtanValue.hi = N3.frac (1690740281189) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1690740281187 : Int) * 1099511627776 = (1690740281187 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS002G012082F02AtanPositive.lo) = q11EdgeS002G012082F02AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1690740281189 : Int) * 1099511627776 = (1690740281189 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS002G012082F02AtanPositive.hi) = q11EdgeS002G012082F02AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS002G012082F02 : EV := ⟨⟨((3440021058899 : Rat) / 1099511627776), ((3440021059025 : Rat) / 1099511627776)⟩, ⟨((1746536611815 : Rat) / 1099511627776), ((3493073223681 : Rat) / 2199023255552)⟩, ⟨((1690740281187 : Rat) / 1099511627776), ((1690740281189 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS002G012082F02AtU_exact : edge q11EdgeS002G012082F02U q11EdgeS002G012082Y = q11EdgeS002G012082F02 := by
  refine q11Edge082_exact q11EdgeS002G012082F02U q11EdgeS002G012082Y q11EdgeS002G012082F02LogArgument q11EdgeS002G012082F02AtanArgument q11EdgeS002G012082F02LogValue q11EdgeS002G012082F02AtanValue q11EdgeS002G012082F02
    q11EdgeS002G012082F02LogArgument_exact q11EdgeS002G012082F02AtanArgument_exact q11EdgeS002G012082F02LogValue_exact q11EdgeS002G012082F02AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G012082F02U = N3.frac (6147834170359296434501) (1256312950191206245000) := rfl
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
  have hInt18 : (0 : Int) * 1256312950191206245000 ≤ (6147834170359296434501 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6147834170359296434501 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS002G012082F02U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (251262590038241249 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 251262590038241248 rfl
  have hInt22 : (0 : Int) * 251262590038241249 ≤ (40685219735000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 40685219735000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS002G012082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS002G012082F02LogValue.lo = N3.frac (1746536611815) (549755813888) := rfl
  have hBridge25 : q11EdgeS002G012082F02LogValue.hi = N3.frac (3493073223681) (1099511627776) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (1746536611815 : Int) * (1099511627776 : Int) = (1746536611815 : Int) * 2 * 549755813888 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G012082F02LogValue.lo) = N3.frac (1746536611815) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (3493073223681 : Int) * (2199023255552 : Int) = (3493073223681 : Int) * 2 * 1099511627776 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G012082F02LogValue.hi) = N3.frac (3493073223681) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS002G012082F02AtanValue.lo = N3.frac (1690740281187) (1099511627776) := rfl
  have hBridge37 : q11EdgeS002G012082F02AtanValue.hi = N3.frac (1690740281189) (1099511627776) := rfl
  have hInt38 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((1746536611815 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (647024984039 : Int) * 1099511627776 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G012082F02LogValue.lo) - (1 : Rat)) = N3.frac (647024984039) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (1256312950191206245000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (1381330696860801988880886661120000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (6147834170359296434501 : Int) * (647024984039 : Int) * (1381330696860801988880886661120000 : Int) = (3977802305951142582428279133929539 : Int) * 1256312950191206245000 * 1099511627776 := rfl
  have hBridge47 : (q11EdgeS002G012082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G012082F02LogValue.lo) - (1 : Rat))) = N3.frac (3977802305951142582428279133929539) (1381330696860801988880886661120000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (251262590038241249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (4316658427690006215252770816 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (40685219735000000 : Int) * (1690740281187 : Int) * (4316658427690006215252770816 : Int) = (1074814685232949712897578125 : Int) * 251262590038241249 * 1099511627776 := rfl
  have hBridge52 : (q11EdgeS002G012082Y * q11EdgeS002G012082F02AtanValue.lo) = N3.frac (1074814685232949712897578125) (4316658427690006215252770816) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (1381330696860801988880886661120000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (4316658427690006215252770816 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (1381330696860801988880886661120000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((3977802305951142582428279133929539 : Int) * 4316658427690006215252770816 + (1074814685232949712897578125 : Int) * 1381330696860801988880886661120000) * (1381330696860801988880886661120000 : Int) = (4321743005225686490555504133929539 : Int) * 1381330696860801988880886661120000 * 4316658427690006215252770816 := rfl
  have hBridge57 : ((q11EdgeS002G012082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G012082F02LogValue.lo) - (1 : Rat))) + (q11EdgeS002G012082Y * q11EdgeS002G012082F02AtanValue.lo)) = N3.frac (4321743005225686490555504133929539) (1381330696860801988880886661120000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((3493073223681 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (1294049968129 : Int) * 2199023255552 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G012082F02LogValue.hi) - (1 : Rat)) = N3.frac (1294049968129) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (1256312950191206245000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (2762661393721603977761773322240000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (6147834170359296434501 : Int) * (1294049968129 : Int) * (2762661393721603977761773322240000 : Int) = (7955604612215824707544882386018629 : Int) * 1256312950191206245000 * 2199023255552 := rfl
  have hBridge67 : (q11EdgeS002G012082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G012082F02LogValue.hi) - (1 : Rat))) = N3.frac (7955604612215824707544882386018629) (2762661393721603977761773322240000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (251262590038241249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (27494639666815326211801088 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (40685219735000000 : Int) * (1690740281189 : Int) * (27494639666815326211801088 : Int) = (6845953409135166407734375 : Int) * 251262590038241249 * 1099511627776 := rfl
  have hBridge72 : (q11EdgeS002G012082Y * q11EdgeS002G012082F02AtanValue.hi) = N3.frac (6845953409135166407734375) (27494639666815326211801088) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (2762661393721603977761773322240000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (27494639666815326211801088 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (2762661393721603977761773322240000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((7955604612215824707544882386018629 : Int) * 27494639666815326211801088 + (6845953409135166407734375 : Int) * 2762661393721603977761773322240000) * (2762661393721603977761773322240000 : Int) = (8643486010765726228194032386018629 : Int) * 2762661393721603977761773322240000 * 27494639666815326211801088 := rfl
  have hBridge77 : ((q11EdgeS002G012082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G012082F02LogValue.hi) - (1 : Rat))) + (q11EdgeS002G012082Y * q11EdgeS002G012082F02AtanValue.hi)) = N3.frac (8643486010765726228194032386018629) (2762661393721603977761773322240000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (1381330696860801988880886661120000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (3440021058899 : Int) * 1381330696860801988880886661120000 ≤ (4321743005225686490555504133929539 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 446994481342244805137563872395264 rfl
  have hInt80 : (4321743005225686490555504133929539 : Int) * 1099511627776 < ((3440021058899 : Int)+1) * 1381330696860801988880886661120000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 934336215518557183743322788724735 rfl
  have hBridge81 : (rdn ((q11EdgeS002G012082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G012082F02LogValue.lo) - (1 : Rat))) + (q11EdgeS002G012082Y * q11EdgeS002G012082F02AtanValue.lo))) = N3.frac (3440021058899) 1099511627776 := root129_rdn_cert (3440021058899 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (2762661393721603977761773322240000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((3440021059025 : Int)-1) * 2762661393721603977761773322240000 < (8643486010765726228194032386018629 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1196365144410964364328343756079103 rfl
  have hInt84 : (8643486010765726228194032386018629 : Int) * 1099511627776 ≤ (3440021059025 : Int) * 2762661393721603977761773322240000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1566296249310639613433429566160896 rfl
  have hBridge85 : (rup ((q11EdgeS002G012082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G012082F02LogValue.hi) - (1 : Rat))) + (q11EdgeS002G012082Y * q11EdgeS002G012082F02AtanValue.hi))) = N3.frac (3440021059025) 1099511627776 := root129_rup_cert (3440021059025 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS002G012082F02.g.lo = N3.frac (3440021058899) (1099511627776) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (3440021058899 : Int) * 1099511627776 = (3440021058899 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS002G012082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G012082F02LogValue.lo) - (1 : Rat))) + (q11EdgeS002G012082Y * q11EdgeS002G012082F02AtanValue.lo))) = q11EdgeS002G012082F02.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS002G012082F02.g.hi = N3.frac (3440021059025) (1099511627776) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (3440021059025 : Int) * 1099511627776 = (3440021059025 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS002G012082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G012082F02LogValue.hi) - (1 : Rat))) + (q11EdgeS002G012082Y * q11EdgeS002G012082F02AtanValue.hi))) = q11EdgeS002G012082F02.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS002G012082F02.l.lo = N3.frac (1746536611815) (1099511627776) := rfl
  have hInt97 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (1746536611815 : Int) * 1099511627776 = (1746536611815 : Int) * 1099511627776 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G012082F02LogValue.lo) = q11EdgeS002G012082F02.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS002G012082F02.l.hi = N3.frac (3493073223681) (2199023255552) := rfl
  have hInt102 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (3493073223681 : Int) * 2199023255552 = (3493073223681 : Int) * 2199023255552 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G012082F02LogValue.hi) = q11EdgeS002G012082F02.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS002G012082F02.a.lo = N3.frac (1690740281187) (1099511627776) := rfl
  have hInt107 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (1690740281187 : Int) * 1099511627776 = (1690740281187 : Int) * 1099511627776 := rfl
  have hBridge110 : q11EdgeS002G012082F02AtanValue.lo = q11EdgeS002G012082F02.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS002G012082F02.a.hi = N3.frac (1690740281189) (1099511627776) := rfl
  have hInt112 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (1690740281189 : Int) * 1099511627776 = (1690740281189 : Int) * 1099511627776 := rfl
  have hBridge115 : q11EdgeS002G012082F02AtanValue.hi = q11EdgeS002G012082F02.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS002G012082F02_exact : edge (q11EdgeS002G012082X + frequencyEdge 2) q11EdgeS002G012082Y = q11EdgeS002G012082F02 := by
  rw [q11EdgeS002G012082F02U_exact]
  exact q11EdgeS002G012082F02AtU_exact

end Li2Lean.P0.Q11Data
end
