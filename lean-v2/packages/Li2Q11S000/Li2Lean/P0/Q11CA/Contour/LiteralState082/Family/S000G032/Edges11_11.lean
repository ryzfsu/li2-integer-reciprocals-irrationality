/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S000G032.Coordinates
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
def q11EdgeS000G032082F02U : Rat := ((23402503432225021 : Rat) / 4771335707551250)
def q11EdgeS000G032082F02LogArgument : Rat := ((547751287276847200146348684700441 : Rat) / 22765644434153587466271376562500)
def q11EdgeS000G032082F02AtanArgument : Rat := ((23402503432225021 : Rat) / 272250585937500)
theorem q11EdgeS000G032082F02U_exact : q11EdgeS000G032082X + frequencyEdge 2 = q11EdgeS000G032082F02U := by
  have hBridge1 : q11EdgeS000G032082X = N3.frac (5737082081673448) (2385667853775625) := rfl
  have hBridge2 : frequencyEdge 2 = N3.frac (5) (2) := by simp only [frequencyEdge, frequencyEdge2Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (2385667853775625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (4771335707551250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((5737082081673448 : Int) * 2 + (5 : Int) * 2385667853775625) * (4771335707551250 : Int) = (23402503432225021 : Int) * 2385667853775625 * 2 := rfl
  have hBridge7 : (q11EdgeS000G032082X + frequencyEdge 2) = N3.frac (23402503432225021) (4771335707551250) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge2).trans (N3.add hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS000G032082F02U = N3.frac (23402503432225021) (4771335707551250) := rfl
  have hInt9 : (4771335707551250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (4771335707551250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (23402503432225021 : Int) * 4771335707551250 = (23402503432225021 : Int) * 4771335707551250 := rfl
  have hBridge12 : (q11EdgeS000G032082X + frequencyEdge 2) = q11EdgeS000G032082F02U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS000G032082F02LogArgument_exact : q11EdgeS000G032082F02U ^ 2 + q11EdgeS000G032082Y ^ 2 = q11EdgeS000G032082F02LogArgument := by
  have hBridge1 : q11EdgeS000G032082F02U = N3.frac (23402503432225021) (4771335707551250) := rfl
  have hInt2 : (4771335707551250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (4771335707551250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (22765644434153587466271376562500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (23402503432225021 : Int) * (23402503432225021 : Int) * (22765644434153587466271376562500 : Int) = (547677166895303888073594778450441 : Int) * 4771335707551250 * 4771335707551250 := rfl
  have hBridge6 : (q11EdgeS000G032082F02U * q11EdgeS000G032082F02U) = N3.frac (547677166895303888073594778450441) (22765644434153587466271376562500) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G032082F02U ^ 2) = (q11EdgeS000G032082F02U * q11EdgeS000G032082F02U) := pow_two q11EdgeS000G032082F02U
  have hBridge8 : (q11EdgeS000G032082F02U ^ 2) = N3.frac (547677166895303888073594778450441) (22765644434153587466271376562500) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G032082Y = N3.frac (217800468750) (3817068566041) := rfl
  have hInt10 : (3817068566041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (3817068566041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (14570012437858295978413681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (217800468750 : Int) * (217800468750 : Int) * (14570012437858295978413681 : Int) = (47437044187719726562500 : Int) * 3817068566041 * 3817068566041 := rfl
  have hBridge14 : (q11EdgeS000G032082Y * q11EdgeS000G032082Y) = N3.frac (47437044187719726562500) (14570012437858295978413681) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS000G032082Y ^ 2) = (q11EdgeS000G032082Y * q11EdgeS000G032082Y) := pow_two q11EdgeS000G032082Y
  have hBridge16 : (q11EdgeS000G032082Y ^ 2) = N3.frac (47437044187719726562500) (14570012437858295978413681) := hBridge15.trans hBridge14
  have hInt17 : (22765644434153587466271376562500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (14570012437858295978413681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (22765644434153587466271376562500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((547677166895303888073594778450441 : Int) * 14570012437858295978413681 + (47437044187719726562500 : Int) * 22765644434153587466271376562500) * (22765644434153587466271376562500 : Int) = (547751287276847200146348684700441 : Int) * 22765644434153587466271376562500 * 14570012437858295978413681 := rfl
  have hBridge21 : ((q11EdgeS000G032082F02U ^ 2) + (q11EdgeS000G032082Y ^ 2)) = N3.frac (547751287276847200146348684700441) (22765644434153587466271376562500) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS000G032082F02LogArgument = N3.frac (547751287276847200146348684700441) (22765644434153587466271376562500) := rfl
  have hInt23 : (22765644434153587466271376562500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (22765644434153587466271376562500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (547751287276847200146348684700441 : Int) * 22765644434153587466271376562500 = (547751287276847200146348684700441 : Int) * 22765644434153587466271376562500 := rfl
  have hBridge26 : ((q11EdgeS000G032082F02U ^ 2) + (q11EdgeS000G032082Y ^ 2)) = q11EdgeS000G032082F02LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS000G032082F02AtanArgument_exact : q11EdgeS000G032082F02U / q11EdgeS000G032082Y = q11EdgeS000G032082F02AtanArgument := by
  have hBridge1 : q11EdgeS000G032082F02U = N3.frac (23402503432225021) (4771335707551250) := rfl
  have hBridge2 : q11EdgeS000G032082Y = N3.frac (217800468750) (3817068566041) := rfl
  have hInt3 : (4771335707551250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3817068566041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (272250585937500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (217800468750 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (23402503432225021 : Int) * 3817068566041 * (272250585937500 : Int) = (23402503432225021 : Int) * 4771335707551250 * (217800468750 : Int) := rfl
  have hBridge8 : (q11EdgeS000G032082F02U / q11EdgeS000G032082Y) = N3.frac (23402503432225021) (272250585937500) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS000G032082F02AtanArgument = N3.frac (23402503432225021) (272250585937500) := rfl
  have hInt10 : (272250585937500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (272250585937500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (23402503432225021 : Int) * 272250585937500 = (23402503432225021 : Int) * 272250585937500 := rfl
  have hBridge13 : (q11EdgeS000G032082F02U / q11EdgeS000G032082Y) = q11EdgeS000G032082F02AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS000G032082F02LogK : Int := 5
def q11EdgeS000G032082F02LogDown : Rat := ((413355110065 : Rat) / 549755813888)
def q11EdgeS000G032082F02LogUp : Rat := ((826710220131 : Rat) / 1099511627776)
def q11EdgeS000G032082F02LogY : Rat := ((-136400703823 : Rat) / 963110923953)
theorem q11EdgeS000G032082F02LogK_exact : logRed q11EdgeS000G032082F02LogArgument = q11EdgeS000G032082F02LogK := by
  have hBridge1 : q11EdgeS000G032082F02LogArgument = N3.frac (547751287276847200146348684700441) (22765644434153587466271376562500) := rfl
  have hInt2 : (22765644434153587466271376562500 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (-5488194758178429872835100380839 : Int) * 547751287276847200146348684700441 + (132048348216681943804284817541268 : Int) * 22765644434153587466271376562500 = 1 := rfl
  have hBridge4 : q11EdgeS000G032082F02LogArgument.num = (547751287276847200146348684700441 : Int) ∧ q11EdgeS000G032082F02LogArgument.den = (22765644434153587466271376562500 : Nat) := N3.canonical hInt2 (-5488194758178429872835100380839) (132048348216681943804284817541268) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 108 ≤ 547751287276847200146348684700441 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (547751287276847200146348684700441 : Nat) < 2 ^ (108 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 547751287276847200146348684700441 = 108 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 104 ≤ 22765644434153587466271376562500 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (22765644434153587466271376562500 : Nat) < 2 ^ (104 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 22765644434153587466271376562500 = 104 := N3.log2 hInt8 hInt9
  have hBridge11 : (16 : Rat) = N3.frac (16) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (16 : Int)
  have hInt12 : 0 ≤ (4 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4 rfl
  have hInt13 : ((2 : Int) ^ 4) = 16 := rfl
  have hBridge14 : pow2z (4 : Int) = (16 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (4 : Int) = (16 : Rat) := hBridge14
  have hBridge16 : pow2z (4 : Int) = N3.frac (16) (1) := hBridge15.trans hBridge11
  have hInt17 : (22765644434153587466271376562500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (364250310946457399460342025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (16 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (547751287276847200146348684700441 : Int) * 1 * (364250310946457399460342025000000 : Int) = (547751287276847200146348684700441 : Int) * 22765644434153587466271376562500 * (16 : Int) := rfl
  have hBridge22 : (q11EdgeS000G032082F02LogArgument / pow2z (4 : Int)) = N3.frac (547751287276847200146348684700441) (364250310946457399460342025000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt40 : 0 < (364250310946457399460342025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 364250310946457399460342024999999 rfl
  have hInt41 : (4 : Int) * 364250310946457399460342025000000 < (547751287276847200146348684700441 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 186252618044712002597677954101322 rfl
  have hBridge42 : ((4 : Rat) / (3 : Rat)) < (q11EdgeS000G032082F02LogArgument / pow2z (4 : Int)) := by simpa only [hBridge30, hBridge22] using N3.lt hInt39 hInt40 hInt41
  have hInt43 : (108 : Int) - 104 = 4 := rfl
  have he : (Nat.log2 q11EdgeS000G032082F02LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS000G032082F02LogArgument.den : Int) = 4 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 547751287276847200146348684700441 : Int) - (Nat.log2 22765644434153587466271376562500 : Int)) = 4
    rw [hBridge7, hBridge10]
    exact hInt43
  exact root129_logRed_upper q11EdgeS000G032082F02LogArgument (4) he hBridge42
theorem q11EdgeS000G032082F02LogDown_exact : rdn (q11EdgeS000G032082F02LogArgument / pow2z q11EdgeS000G032082F02LogK) = q11EdgeS000G032082F02LogDown := by
  have hBridge1 : (32 : Rat) = N3.frac (32) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (32 : Int)
  have hInt2 : 0 ≤ (5 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5 rfl
  have hInt3 : ((2 : Int) ^ 5) = 32 := rfl
  have hBridge4 : pow2z (5 : Int) = (32 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (5 : Int) = (32 : Rat) := hBridge4
  have hBridge6 : pow2z (5 : Int) = N3.frac (32) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS000G032082F02LogK = pow2z (5 : Int) := by simp only [q11EdgeS000G032082F02LogK]
  have hBridge8 : pow2z q11EdgeS000G032082F02LogK = N3.frac (32) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G032082F02LogArgument = N3.frac (547751287276847200146348684700441) (22765644434153587466271376562500) := rfl
  have hInt10 : (22765644434153587466271376562500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (728500621892914798920684050000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (547751287276847200146348684700441 : Int) * 1 * (728500621892914798920684050000000 : Int) = (547751287276847200146348684700441 : Int) * 22765644434153587466271376562500 * (32 : Int) := rfl
  have hBridge15 : (q11EdgeS000G032082F02LogArgument / pow2z q11EdgeS000G032082F02LogK) = N3.frac (547751287276847200146348684700441) (728500621892914798920684050000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (728500621892914798920684050000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (826710220130 : Int) * 728500621892914798920684050000000 ≤ (547751287276847200146348684700441 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 232172687086510352178544355049216 rfl
  have hInt18 : (547751287276847200146348684700441 : Int) * 1099511627776 < ((826710220130 : Int)+1) * 728500621892914798920684050000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 496327934806404446742139694950783 rfl
  have hBridge19 : (rdn (q11EdgeS000G032082F02LogArgument / pow2z q11EdgeS000G032082F02LogK)) = N3.frac (826710220130) 1099511627776 := root129_rdn_cert (826710220130 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS000G032082F02LogDown = N3.frac (413355110065) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (826710220130 : Int) * 549755813888 = (413355110065 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS000G032082F02LogArgument / pow2z q11EdgeS000G032082F02LogK)) = q11EdgeS000G032082F02LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS000G032082F02LogUp_exact : rup (q11EdgeS000G032082F02LogArgument / pow2z q11EdgeS000G032082F02LogK) = q11EdgeS000G032082F02LogUp := by
  have hBridge1 : (32 : Rat) = N3.frac (32) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (32 : Int)
  have hInt2 : 0 ≤ (5 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5 rfl
  have hInt3 : ((2 : Int) ^ 5) = 32 := rfl
  have hBridge4 : pow2z (5 : Int) = (32 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (5 : Int) = (32 : Rat) := hBridge4
  have hBridge6 : pow2z (5 : Int) = N3.frac (32) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS000G032082F02LogK = pow2z (5 : Int) := by simp only [q11EdgeS000G032082F02LogK]
  have hBridge8 : pow2z q11EdgeS000G032082F02LogK = N3.frac (32) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G032082F02LogArgument = N3.frac (547751287276847200146348684700441) (22765644434153587466271376562500) := rfl
  have hInt10 : (22765644434153587466271376562500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (728500621892914798920684050000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (547751287276847200146348684700441 : Int) * 1 * (728500621892914798920684050000000 : Int) = (547751287276847200146348684700441 : Int) * 22765644434153587466271376562500 * (32 : Int) := rfl
  have hBridge15 : (q11EdgeS000G032082F02LogArgument / pow2z q11EdgeS000G032082F02LogK) = N3.frac (547751287276847200146348684700441) (728500621892914798920684050000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (728500621892914798920684050000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((826710220131 : Int)-1) * 728500621892914798920684050000000 < (547751287276847200146348684700441 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 232172687086510352178544355049215 rfl
  have hInt18 : (547751287276847200146348684700441 : Int) * 1099511627776 ≤ (826710220131 : Int) * 728500621892914798920684050000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 496327934806404446742139694950784 rfl
  have hBridge19 : (rup (q11EdgeS000G032082F02LogArgument / pow2z q11EdgeS000G032082F02LogK)) = N3.frac (826710220131) 1099511627776 := root129_rup_cert (826710220131 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS000G032082F02LogUp = N3.frac (826710220131) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (826710220131 : Int) * 1099511627776 = (826710220131 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS000G032082F02LogArgument / pow2z q11EdgeS000G032082F02LogK)) = q11EdgeS000G032082F02LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS000G032082F02LogY_exact : logCoordinate q11EdgeS000G032082F02LogDown = q11EdgeS000G032082F02LogY := by
  have hBridge1 : q11EdgeS000G032082F02LogDown = N3.frac (413355110065) (549755813888) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((413355110065 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (-136400703823 : Int) * 549755813888 * 1 := rfl
  have hBridge7 : (q11EdgeS000G032082F02LogDown - (1 : Rat)) = N3.frac (-136400703823) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((413355110065 : Int) * 1 + (1 : Int) * 549755813888) * (549755813888 : Int) = (963110923953 : Int) * 549755813888 * 1 := rfl
  have hBridge13 : (q11EdgeS000G032082F02LogDown + (1 : Rat)) = N3.frac (963110923953) (549755813888) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (963110923953 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (963110923953 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-136400703823 : Int) * 549755813888 * (963110923953 : Int) = (-136400703823 : Int) * 549755813888 * (963110923953 : Int) := rfl
  have hBridge19 : ((q11EdgeS000G032082F02LogDown - (1 : Rat)) / (q11EdgeS000G032082F02LogDown + (1 : Rat))) = N3.frac (-136400703823) (963110923953) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS000G032082F02LogDown = ((q11EdgeS000G032082F02LogDown - (1 : Rat)) / (q11EdgeS000G032082F02LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS000G032082F02LogDown = N3.frac (-136400703823) (963110923953) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS000G032082F02LogY = N3.frac (-136400703823) (963110923953) := rfl
  have hInt23 : (963110923953 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (963110923953 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-136400703823 : Int) * 963110923953 = (-136400703823 : Int) * 963110923953 := rfl
  have hBridge26 : logCoordinate q11EdgeS000G032082F02LogDown = q11EdgeS000G032082F02LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS000G032082F02LogH0 : Rat := ((9858009939120621004525338551505180920345147001331657046560362260755184364605066911501336150021418466412058160557273046884 : Rat) / 9791744066180409720738718968288736039047248648428299537114720197540896986601835830734143442579372310778265309278302546995)
def q11EdgeS000G032082F02LogH1 : Rat := ((3561694789059865519429942369421611300643478801304857770841381783032369827674343184692273073106641 : Rat) / 10556195770568078360339440210068918863599799703058044529527794671444250852194291641106397408289555)
def q11EdgeS000G032082F02LogH2 : Rat := ((2309191858754979635743816829113493402868703726521993651748266270738085664 : Rat) / 11380329019366166886179272854525954874234052314222392278433914411590993395)
def q11EdgeS000G032082F02LogH3 : Rat := ((356095503822545984551508811858544911141057134293 : Rat) / 2453760642638367060705288581234755498021516611831)
def q11EdgeS000G032082F02LogH4 : Rat := ((128035253558571638789460 : Rat) / 1133712130023734982289811)
def q11EdgeS000G032082F02LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS000G032082F02LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS000G032082F02LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS000G032082F02LogP1 : Rat := ((18605152003409766815329 : Rat) / 927582651837601349146209)
def q11EdgeS000G032082F02LogP2 : Rat := ((346151681069982459779130459750918870789378241 : Rat) / 860409575990076761546010281731667512293259071681)
def q11EdgeS000G032082F02LogP3 : Rat := ((6440204642542842816707382418554703231186452411930579089134577856289 : Rat) / 798100996163341573835949005382339692478751720737674263682378413280407329)
def q11EdgeS000G032082F02LogP4 : Rat := ((119820986307574853191019339398904429354114083620312373276208310977480172091733347364254081 : Rat) / 740304638455423677218610092654183920304401537617057668304546639296090319504534738467201896165761)
def q11EdgeS000G032082F02LogP5 : Rat := ((2229287663450910517888159066490632267812006084327031635594773333241477877358941508611219023914993553904961607649 : Rat) / 686693739706158603792066005568300968972144710409257370135318039827543425034414460856680189479592343872761463248088750049)
def q11EdgeS000G032082F02LogP6 : Rat := ((41476235837830385820365157138941178145493421371858230310075922350754172920144873401232643666469753270197131724386092280845342736851521 : Rat) / 636965200076918161560037353344914119427935317494257515565863157389118126544742747284226361686182303005876193791819836430833439391806024156914241)
theorem q11EdgeS000G032082F02LogH6_exact : hsum (q11EdgeS000G032082F02LogY ^ 2) 6 0 = q11EdgeS000G032082F02LogH6 := by
  have hBridge1 : q11EdgeS000G032082F02LogY = N3.frac (-136400703823) (963110923953) := rfl
  have hInt2 : (963110923953 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (963110923953 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (927582651837601349146209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-136400703823 : Int) * (-136400703823 : Int) * (927582651837601349146209 : Int) = (18605152003409766815329 : Int) * 963110923953 * 963110923953 := rfl
  have hBridge6 : (q11EdgeS000G032082F02LogY * q11EdgeS000G032082F02LogY) = N3.frac (18605152003409766815329) (927582651837601349146209) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G032082F02LogY ^ 2) = (q11EdgeS000G032082F02LogY * q11EdgeS000G032082F02LogY) := pow_two q11EdgeS000G032082F02LogY
  have hBridge8 : (q11EdgeS000G032082F02LogY ^ 2) = N3.frac (18605152003409766815329) (927582651837601349146209) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G032082F02LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS000G032082F02LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS000G032082F02LogH5_exact : hsum (q11EdgeS000G032082F02LogY ^ 2) 5 1 = q11EdgeS000G032082F02LogH5 := by
  have hBridge1 : q11EdgeS000G032082F02LogY = N3.frac (-136400703823) (963110923953) := rfl
  have hInt2 : (963110923953 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (963110923953 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (927582651837601349146209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-136400703823 : Int) * (-136400703823 : Int) * (927582651837601349146209 : Int) = (18605152003409766815329 : Int) * 963110923953 * 963110923953 := rfl
  have hBridge6 : (q11EdgeS000G032082F02LogY * q11EdgeS000G032082F02LogY) = N3.frac (18605152003409766815329) (927582651837601349146209) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G032082F02LogY ^ 2) = (q11EdgeS000G032082F02LogY * q11EdgeS000G032082F02LogY) := pow_two q11EdgeS000G032082F02LogY
  have hBridge8 : (q11EdgeS000G032082F02LogY ^ 2) = N3.frac (18605152003409766815329) (927582651837601349146209) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G032082F02LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G032082F02LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (927582651837601349146209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (18605152003409766815329 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 927582651837601349146209 * 1 := rfl
  have hBridge23 : ((q11EdgeS000G032082F02LogY ^ 2) * q11EdgeS000G032082F02LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS000G032082F02LogY ^ 2) * q11EdgeS000G032082F02LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS000G032082F02LogY ^ 2) * q11EdgeS000G032082F02LogH6)) = q11EdgeS000G032082F02LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G032082F02LogY ^ 2) 5 0 q11EdgeS000G032082F02LogH6 q11EdgeS000G032082F02LogH5 q11EdgeS000G032082F02LogH6_exact hBridge32
theorem q11EdgeS000G032082F02LogH4_exact : hsum (q11EdgeS000G032082F02LogY ^ 2) 4 2 = q11EdgeS000G032082F02LogH4 := by
  have hBridge1 : q11EdgeS000G032082F02LogY = N3.frac (-136400703823) (963110923953) := rfl
  have hInt2 : (963110923953 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (963110923953 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (927582651837601349146209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-136400703823 : Int) * (-136400703823 : Int) * (927582651837601349146209 : Int) = (18605152003409766815329 : Int) * 963110923953 * 963110923953 := rfl
  have hBridge6 : (q11EdgeS000G032082F02LogY * q11EdgeS000G032082F02LogY) = N3.frac (18605152003409766815329) (927582651837601349146209) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G032082F02LogY ^ 2) = (q11EdgeS000G032082F02LogY * q11EdgeS000G032082F02LogY) := pow_two q11EdgeS000G032082F02LogY
  have hBridge8 : (q11EdgeS000G032082F02LogY ^ 2) = N3.frac (18605152003409766815329) (927582651837601349146209) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G032082F02LogH4 = N3.frac (128035253558571638789460) (1133712130023734982289811) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G032082F02LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (927582651837601349146209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (10203409170213614840608299 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (18605152003409766815329 : Int) * (1 : Int) * (10203409170213614840608299 : Int) = (18605152003409766815329 : Int) * 927582651837601349146209 * 11 := rfl
  have hBridge23 : ((q11EdgeS000G032082F02LogY ^ 2) * q11EdgeS000G032082F02LogH5) = N3.frac (18605152003409766815329) (10203409170213614840608299) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (10203409170213614840608299 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1133712130023734982289811 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 10203409170213614840608299 + (18605152003409766815329 : Int) * 9) * (1133712130023734982289811 : Int) = (128035253558571638789460 : Int) * 9 * 10203409170213614840608299 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS000G032082F02LogY ^ 2) * q11EdgeS000G032082F02LogH5)) = N3.frac (128035253558571638789460) (1133712130023734982289811) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1133712130023734982289811 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1133712130023734982289811 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (128035253558571638789460 : Int) * 1133712130023734982289811 = (128035253558571638789460 : Int) * 1133712130023734982289811 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS000G032082F02LogY ^ 2) * q11EdgeS000G032082F02LogH5)) = q11EdgeS000G032082F02LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G032082F02LogY ^ 2) 4 1 q11EdgeS000G032082F02LogH5 q11EdgeS000G032082F02LogH4 q11EdgeS000G032082F02LogH5_exact hBridge32
theorem q11EdgeS000G032082F02LogH3_exact : hsum (q11EdgeS000G032082F02LogY ^ 2) 3 3 = q11EdgeS000G032082F02LogH3 := by
  have hBridge1 : q11EdgeS000G032082F02LogY = N3.frac (-136400703823) (963110923953) := rfl
  have hInt2 : (963110923953 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (963110923953 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (927582651837601349146209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-136400703823 : Int) * (-136400703823 : Int) * (927582651837601349146209 : Int) = (18605152003409766815329 : Int) * 963110923953 * 963110923953 := rfl
  have hBridge6 : (q11EdgeS000G032082F02LogY * q11EdgeS000G032082F02LogY) = N3.frac (18605152003409766815329) (927582651837601349146209) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G032082F02LogY ^ 2) = (q11EdgeS000G032082F02LogY * q11EdgeS000G032082F02LogY) := pow_two q11EdgeS000G032082F02LogY
  have hBridge8 : (q11EdgeS000G032082F02LogY ^ 2) = N3.frac (18605152003409766815329) (927582651837601349146209) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G032082F02LogH3 = N3.frac (356095503822545984551508811858544911141057134293) (2453760642638367060705288581234755498021516611831) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G032082F02LogH4 = N3.frac (128035253558571638789460) (1133712130023734982289811) := rfl
  have hInt19 : (927582651837601349146209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1133712130023734982289811 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (350537234662623865815041225890679356860216658833 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (18605152003409766815329 : Int) * (128035253558571638789460 : Int) * (350537234662623865815041225890679356860216658833 : Int) = (794038451417445533781083709695079182977210780 : Int) * 927582651837601349146209 * 1133712130023734982289811 := rfl
  have hBridge23 : ((q11EdgeS000G032082F02LogY ^ 2) * q11EdgeS000G032082F02LogH4) = N3.frac (794038451417445533781083709695079182977210780) (350537234662623865815041225890679356860216658833) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (350537234662623865815041225890679356860216658833 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2453760642638367060705288581234755498021516611831 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 350537234662623865815041225890679356860216658833 + (794038451417445533781083709695079182977210780 : Int) * 7) * (2453760642638367060705288581234755498021516611831 : Int) = (356095503822545984551508811858544911141057134293 : Int) * 7 * 350537234662623865815041225890679356860216658833 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS000G032082F02LogY ^ 2) * q11EdgeS000G032082F02LogH4)) = N3.frac (356095503822545984551508811858544911141057134293) (2453760642638367060705288581234755498021516611831) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (2453760642638367060705288581234755498021516611831 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (2453760642638367060705288581234755498021516611831 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (356095503822545984551508811858544911141057134293 : Int) * 2453760642638367060705288581234755498021516611831 = (356095503822545984551508811858544911141057134293 : Int) * 2453760642638367060705288581234755498021516611831 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS000G032082F02LogY ^ 2) * q11EdgeS000G032082F02LogH4)) = q11EdgeS000G032082F02LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G032082F02LogY ^ 2) 3 2 q11EdgeS000G032082F02LogH4 q11EdgeS000G032082F02LogH3 q11EdgeS000G032082F02LogH4_exact hBridge32
theorem q11EdgeS000G032082F02LogH2_exact : hsum (q11EdgeS000G032082F02LogY ^ 2) 2 4 = q11EdgeS000G032082F02LogH2 := by
  have hBridge1 : q11EdgeS000G032082F02LogY = N3.frac (-136400703823) (963110923953) := rfl
  have hInt2 : (963110923953 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (963110923953 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (927582651837601349146209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-136400703823 : Int) * (-136400703823 : Int) * (927582651837601349146209 : Int) = (18605152003409766815329 : Int) * 963110923953 * 963110923953 := rfl
  have hBridge6 : (q11EdgeS000G032082F02LogY * q11EdgeS000G032082F02LogY) = N3.frac (18605152003409766815329) (927582651837601349146209) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G032082F02LogY ^ 2) = (q11EdgeS000G032082F02LogY * q11EdgeS000G032082F02LogY) := pow_two q11EdgeS000G032082F02LogY
  have hBridge8 : (q11EdgeS000G032082F02LogY ^ 2) = N3.frac (18605152003409766815329) (927582651837601349146209) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G032082F02LogH2 = N3.frac (2309191858754979635743816829113493402868703726521993651748266270738085664) (11380329019366166886179272854525954874234052314222392278433914411590993395) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G032082F02LogH3 = N3.frac (356095503822545984551508811858544911141057134293) (2453760642638367060705288581234755498021516611831) := rfl
  have hInt19 : (927582651837601349146209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (2453760642638367060705288581234755498021516611831 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (2276065803873233377235854570905190974846810462844478455686782882318198679 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (18605152003409766815329 : Int) * (356095503822545984551508811858544911141057134293 : Int) * (2276065803873233377235854570905190974846810462844478455686782882318198679 : Int) = (6625210976349251701592451641660485604378652735503039212296677683977397 : Int) * 927582651837601349146209 * 2453760642638367060705288581234755498021516611831 := rfl
  have hBridge23 : ((q11EdgeS000G032082F02LogY ^ 2) * q11EdgeS000G032082F02LogH3) = N3.frac (6625210976349251701592451641660485604378652735503039212296677683977397) (2276065803873233377235854570905190974846810462844478455686782882318198679) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2276065803873233377235854570905190974846810462844478455686782882318198679 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11380329019366166886179272854525954874234052314222392278433914411590993395 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 2276065803873233377235854570905190974846810462844478455686782882318198679 + (6625210976349251701592451641660485604378652735503039212296677683977397 : Int) * 5) * (11380329019366166886179272854525954874234052314222392278433914411590993395 : Int) = (2309191858754979635743816829113493402868703726521993651748266270738085664 : Int) * 5 * 2276065803873233377235854570905190974846810462844478455686782882318198679 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS000G032082F02LogY ^ 2) * q11EdgeS000G032082F02LogH3)) = N3.frac (2309191858754979635743816829113493402868703726521993651748266270738085664) (11380329019366166886179272854525954874234052314222392278433914411590993395) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11380329019366166886179272854525954874234052314222392278433914411590993395 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11380329019366166886179272854525954874234052314222392278433914411590993395 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (2309191858754979635743816829113493402868703726521993651748266270738085664 : Int) * 11380329019366166886179272854525954874234052314222392278433914411590993395 = (2309191858754979635743816829113493402868703726521993651748266270738085664 : Int) * 11380329019366166886179272854525954874234052314222392278433914411590993395 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS000G032082F02LogY ^ 2) * q11EdgeS000G032082F02LogH3)) = q11EdgeS000G032082F02LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G032082F02LogY ^ 2) 2 3 q11EdgeS000G032082F02LogH3 q11EdgeS000G032082F02LogH2 q11EdgeS000G032082F02LogH3_exact hBridge32
theorem q11EdgeS000G032082F02LogH1_exact : hsum (q11EdgeS000G032082F02LogY ^ 2) 1 5 = q11EdgeS000G032082F02LogH1 := by
  have hBridge1 : q11EdgeS000G032082F02LogY = N3.frac (-136400703823) (963110923953) := rfl
  have hInt2 : (963110923953 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (963110923953 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (927582651837601349146209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-136400703823 : Int) * (-136400703823 : Int) * (927582651837601349146209 : Int) = (18605152003409766815329 : Int) * 963110923953 * 963110923953 := rfl
  have hBridge6 : (q11EdgeS000G032082F02LogY * q11EdgeS000G032082F02LogY) = N3.frac (18605152003409766815329) (927582651837601349146209) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G032082F02LogY ^ 2) = (q11EdgeS000G032082F02LogY * q11EdgeS000G032082F02LogY) := pow_two q11EdgeS000G032082F02LogY
  have hBridge8 : (q11EdgeS000G032082F02LogY ^ 2) = N3.frac (18605152003409766815329) (927582651837601349146209) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G032082F02LogH1 = N3.frac (3561694789059865519429942369421611300643478801304857770841381783032369827674343184692273073106641) (10556195770568078360339440210068918863599799703058044529527794671444250852194291641106397408289555) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G032082F02LogH2 = N3.frac (2309191858754979635743816829113493402868703726521993651748266270738085664) (11380329019366166886179272854525954874234052314222392278433914411590993395) := rfl
  have hInt19 : (927582651837601349146209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11380329019366166886179272854525954874234052314222392278433914411590993395 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (10556195770568078360339440210068918863599799703058044529527794671444250852194291641106397408289555 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (18605152003409766815329 : Int) * (2309191858754979635743816829113493402868703726521993651748266270738085664 : Int) * (10556195770568078360339440210068918863599799703058044529527794671444250852194291641106397408289555 : Int) = (42962865537172732650128966065305012776878900285509594332116892550952876942912637656807270343456 : Int) * 927582651837601349146209 * 11380329019366166886179272854525954874234052314222392278433914411590993395 := rfl
  have hBridge23 : ((q11EdgeS000G032082F02LogY ^ 2) * q11EdgeS000G032082F02LogH2) = N3.frac (42962865537172732650128966065305012776878900285509594332116892550952876942912637656807270343456) (10556195770568078360339440210068918863599799703058044529527794671444250852194291641106397408289555) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (10556195770568078360339440210068918863599799703058044529527794671444250852194291641106397408289555 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (10556195770568078360339440210068918863599799703058044529527794671444250852194291641106397408289555 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 10556195770568078360339440210068918863599799703058044529527794671444250852194291641106397408289555 + (42962865537172732650128966065305012776878900285509594332116892550952876942912637656807270343456 : Int) * 3) * (10556195770568078360339440210068918863599799703058044529527794671444250852194291641106397408289555 : Int) = (3561694789059865519429942369421611300643478801304857770841381783032369827674343184692273073106641 : Int) * 3 * 10556195770568078360339440210068918863599799703058044529527794671444250852194291641106397408289555 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS000G032082F02LogY ^ 2) * q11EdgeS000G032082F02LogH2)) = N3.frac (3561694789059865519429942369421611300643478801304857770841381783032369827674343184692273073106641) (10556195770568078360339440210068918863599799703058044529527794671444250852194291641106397408289555) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (10556195770568078360339440210068918863599799703058044529527794671444250852194291641106397408289555 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (10556195770568078360339440210068918863599799703058044529527794671444250852194291641106397408289555 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (3561694789059865519429942369421611300643478801304857770841381783032369827674343184692273073106641 : Int) * 10556195770568078360339440210068918863599799703058044529527794671444250852194291641106397408289555 = (3561694789059865519429942369421611300643478801304857770841381783032369827674343184692273073106641 : Int) * 10556195770568078360339440210068918863599799703058044529527794671444250852194291641106397408289555 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS000G032082F02LogY ^ 2) * q11EdgeS000G032082F02LogH2)) = q11EdgeS000G032082F02LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G032082F02LogY ^ 2) 1 4 q11EdgeS000G032082F02LogH2 q11EdgeS000G032082F02LogH1 q11EdgeS000G032082F02LogH2_exact hBridge32
theorem q11EdgeS000G032082F02LogH0_exact : hsum (q11EdgeS000G032082F02LogY ^ 2) 0 6 = q11EdgeS000G032082F02LogH0 := by
  have hBridge1 : q11EdgeS000G032082F02LogY = N3.frac (-136400703823) (963110923953) := rfl
  have hInt2 : (963110923953 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (963110923953 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (927582651837601349146209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-136400703823 : Int) * (-136400703823 : Int) * (927582651837601349146209 : Int) = (18605152003409766815329 : Int) * 963110923953 * 963110923953 := rfl
  have hBridge6 : (q11EdgeS000G032082F02LogY * q11EdgeS000G032082F02LogY) = N3.frac (18605152003409766815329) (927582651837601349146209) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G032082F02LogY ^ 2) = (q11EdgeS000G032082F02LogY * q11EdgeS000G032082F02LogY) := pow_two q11EdgeS000G032082F02LogY
  have hBridge8 : (q11EdgeS000G032082F02LogY ^ 2) = N3.frac (18605152003409766815329) (927582651837601349146209) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G032082F02LogH0 = N3.frac (9858009939120621004525338551505180920345147001331657046560362260755184364605066911501336150021418466412058160557273046884) (9791744066180409720738718968288736039047248648428299537114720197540896986601835830734143442579372310778265309278302546995) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G032082F02LogH1 = N3.frac (3561694789059865519429942369421611300643478801304857770841381783032369827674343184692273073106641) (10556195770568078360339440210068918863599799703058044529527794671444250852194291641106397408289555) := rfl
  have hInt19 : (927582651837601349146209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (10556195770568078360339440210068918863599799703058044529527794671444250852194291641106397408289555 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (9791744066180409720738718968288736039047248648428299537114720197540896986601835830734143442579372310778265309278302546995 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (18605152003409766815329 : Int) * (3561694789059865519429942369421611300643478801304857770841381783032369827674343184692273073106641 : Int) * (9791744066180409720738718968288736039047248648428299537114720197540896986601835830734143442579372310778265309278302546995 : Int) = (66265872940211283786619583216444881297898352903357509445642063214287378003231080767192707442046155633792851278970499889 : Int) * 927582651837601349146209 * 10556195770568078360339440210068918863599799703058044529527794671444250852194291641106397408289555 := rfl
  have hBridge23 : ((q11EdgeS000G032082F02LogY ^ 2) * q11EdgeS000G032082F02LogH1) = N3.frac (66265872940211283786619583216444881297898352903357509445642063214287378003231080767192707442046155633792851278970499889) (9791744066180409720738718968288736039047248648428299537114720197540896986601835830734143442579372310778265309278302546995) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (9791744066180409720738718968288736039047248648428299537114720197540896986601835830734143442579372310778265309278302546995 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (9791744066180409720738718968288736039047248648428299537114720197540896986601835830734143442579372310778265309278302546995 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 9791744066180409720738718968288736039047248648428299537114720197540896986601835830734143442579372310778265309278302546995 + (66265872940211283786619583216444881297898352903357509445642063214287378003231080767192707442046155633792851278970499889 : Int) * 1) * (9791744066180409720738718968288736039047248648428299537114720197540896986601835830734143442579372310778265309278302546995 : Int) = (9858009939120621004525338551505180920345147001331657046560362260755184364605066911501336150021418466412058160557273046884 : Int) * 1 * 9791744066180409720738718968288736039047248648428299537114720197540896986601835830734143442579372310778265309278302546995 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS000G032082F02LogY ^ 2) * q11EdgeS000G032082F02LogH1)) = N3.frac (9858009939120621004525338551505180920345147001331657046560362260755184364605066911501336150021418466412058160557273046884) (9791744066180409720738718968288736039047248648428299537114720197540896986601835830734143442579372310778265309278302546995) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (9791744066180409720738718968288736039047248648428299537114720197540896986601835830734143442579372310778265309278302546995 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (9791744066180409720738718968288736039047248648428299537114720197540896986601835830734143442579372310778265309278302546995 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (9858009939120621004525338551505180920345147001331657046560362260755184364605066911501336150021418466412058160557273046884 : Int) * 9791744066180409720738718968288736039047248648428299537114720197540896986601835830734143442579372310778265309278302546995 = (9858009939120621004525338551505180920345147001331657046560362260755184364605066911501336150021418466412058160557273046884 : Int) * 9791744066180409720738718968288736039047248648428299537114720197540896986601835830734143442579372310778265309278302546995 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS000G032082F02LogY ^ 2) * q11EdgeS000G032082F02LogH1)) = q11EdgeS000G032082F02LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G032082F02LogY ^ 2) 0 5 q11EdgeS000G032082F02LogH1 q11EdgeS000G032082F02LogH0 q11EdgeS000G032082F02LogH1_exact hBridge32
theorem q11EdgeS000G032082F02LogP0_exact : (q11EdgeS000G032082F02LogY ^ 2) ^ (0 : Nat) = q11EdgeS000G032082F02LogP0 := by
  have hBridge1 : q11EdgeS000G032082F02LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS000G032082F02LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS000G032082F02LogP1_exact : (q11EdgeS000G032082F02LogY ^ 2) ^ (1 : Nat) = q11EdgeS000G032082F02LogP1 := by
  have hBridge1 : q11EdgeS000G032082F02LogP1 = N3.frac (18605152003409766815329) (927582651837601349146209) := rfl
  have hBridge2 : q11EdgeS000G032082F02LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS000G032082F02LogY = N3.frac (-136400703823) (963110923953) := rfl
  have hInt4 : (963110923953 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (963110923953 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (927582651837601349146209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-136400703823 : Int) * (-136400703823 : Int) * (927582651837601349146209 : Int) = (18605152003409766815329 : Int) * 963110923953 * 963110923953 := rfl
  have hBridge8 : (q11EdgeS000G032082F02LogY * q11EdgeS000G032082F02LogY) = N3.frac (18605152003409766815329) (927582651837601349146209) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G032082F02LogY ^ 2) = (q11EdgeS000G032082F02LogY * q11EdgeS000G032082F02LogY) := pow_two q11EdgeS000G032082F02LogY
  have hBridge10 : (q11EdgeS000G032082F02LogY ^ 2) = N3.frac (18605152003409766815329) (927582651837601349146209) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (927582651837601349146209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (927582651837601349146209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (18605152003409766815329 : Int) * (927582651837601349146209 : Int) = (18605152003409766815329 : Int) * 1 * 927582651837601349146209 := rfl
  have hBridge15 : (q11EdgeS000G032082F02LogP0 * (q11EdgeS000G032082F02LogY ^ 2)) = N3.frac (18605152003409766815329) (927582651837601349146209) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (927582651837601349146209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (927582651837601349146209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (18605152003409766815329 : Int) * 927582651837601349146209 = (18605152003409766815329 : Int) * 927582651837601349146209 := rfl
  have hBridge19 : (q11EdgeS000G032082F02LogP0 * (q11EdgeS000G032082F02LogY ^ 2)) = q11EdgeS000G032082F02LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G032082F02LogY ^ 2) 0 q11EdgeS000G032082F02LogP0 q11EdgeS000G032082F02LogP1 q11EdgeS000G032082F02LogP0_exact hBridge19
theorem q11EdgeS000G032082F02LogP2_exact : (q11EdgeS000G032082F02LogY ^ 2) ^ (2 : Nat) = q11EdgeS000G032082F02LogP2 := by
  have hBridge1 : q11EdgeS000G032082F02LogP2 = N3.frac (346151681069982459779130459750918870789378241) (860409575990076761546010281731667512293259071681) := rfl
  have hBridge2 : q11EdgeS000G032082F02LogP1 = N3.frac (18605152003409766815329) (927582651837601349146209) := rfl
  have hBridge3 : q11EdgeS000G032082F02LogY = N3.frac (-136400703823) (963110923953) := rfl
  have hInt4 : (963110923953 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (963110923953 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (927582651837601349146209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-136400703823 : Int) * (-136400703823 : Int) * (927582651837601349146209 : Int) = (18605152003409766815329 : Int) * 963110923953 * 963110923953 := rfl
  have hBridge8 : (q11EdgeS000G032082F02LogY * q11EdgeS000G032082F02LogY) = N3.frac (18605152003409766815329) (927582651837601349146209) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G032082F02LogY ^ 2) = (q11EdgeS000G032082F02LogY * q11EdgeS000G032082F02LogY) := pow_two q11EdgeS000G032082F02LogY
  have hBridge10 : (q11EdgeS000G032082F02LogY ^ 2) = N3.frac (18605152003409766815329) (927582651837601349146209) := hBridge9.trans hBridge8
  have hInt11 : (927582651837601349146209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (927582651837601349146209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (860409575990076761546010281731667512293259071681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (18605152003409766815329 : Int) * (18605152003409766815329 : Int) * (860409575990076761546010281731667512293259071681 : Int) = (346151681069982459779130459750918870789378241 : Int) * 927582651837601349146209 * 927582651837601349146209 := rfl
  have hBridge15 : (q11EdgeS000G032082F02LogP1 * (q11EdgeS000G032082F02LogY ^ 2)) = N3.frac (346151681069982459779130459750918870789378241) (860409575990076761546010281731667512293259071681) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (860409575990076761546010281731667512293259071681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (860409575990076761546010281731667512293259071681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (346151681069982459779130459750918870789378241 : Int) * 860409575990076761546010281731667512293259071681 = (346151681069982459779130459750918870789378241 : Int) * 860409575990076761546010281731667512293259071681 := rfl
  have hBridge19 : (q11EdgeS000G032082F02LogP1 * (q11EdgeS000G032082F02LogY ^ 2)) = q11EdgeS000G032082F02LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G032082F02LogY ^ 2) 1 q11EdgeS000G032082F02LogP1 q11EdgeS000G032082F02LogP2 q11EdgeS000G032082F02LogP1_exact hBridge19
theorem q11EdgeS000G032082F02LogP3_exact : (q11EdgeS000G032082F02LogY ^ 2) ^ (3 : Nat) = q11EdgeS000G032082F02LogP3 := by
  have hBridge1 : q11EdgeS000G032082F02LogP3 = N3.frac (6440204642542842816707382418554703231186452411930579089134577856289) (798100996163341573835949005382339692478751720737674263682378413280407329) := rfl
  have hBridge2 : q11EdgeS000G032082F02LogP2 = N3.frac (346151681069982459779130459750918870789378241) (860409575990076761546010281731667512293259071681) := rfl
  have hBridge3 : q11EdgeS000G032082F02LogY = N3.frac (-136400703823) (963110923953) := rfl
  have hInt4 : (963110923953 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (963110923953 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (927582651837601349146209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-136400703823 : Int) * (-136400703823 : Int) * (927582651837601349146209 : Int) = (18605152003409766815329 : Int) * 963110923953 * 963110923953 := rfl
  have hBridge8 : (q11EdgeS000G032082F02LogY * q11EdgeS000G032082F02LogY) = N3.frac (18605152003409766815329) (927582651837601349146209) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G032082F02LogY ^ 2) = (q11EdgeS000G032082F02LogY * q11EdgeS000G032082F02LogY) := pow_two q11EdgeS000G032082F02LogY
  have hBridge10 : (q11EdgeS000G032082F02LogY ^ 2) = N3.frac (18605152003409766815329) (927582651837601349146209) := hBridge9.trans hBridge8
  have hInt11 : (860409575990076761546010281731667512293259071681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (927582651837601349146209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (798100996163341573835949005382339692478751720737674263682378413280407329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (346151681069982459779130459750918870789378241 : Int) * (18605152003409766815329 : Int) * (798100996163341573835949005382339692478751720737674263682378413280407329 : Int) = (6440204642542842816707382418554703231186452411930579089134577856289 : Int) * 860409575990076761546010281731667512293259071681 * 927582651837601349146209 := rfl
  have hBridge15 : (q11EdgeS000G032082F02LogP2 * (q11EdgeS000G032082F02LogY ^ 2)) = N3.frac (6440204642542842816707382418554703231186452411930579089134577856289) (798100996163341573835949005382339692478751720737674263682378413280407329) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (798100996163341573835949005382339692478751720737674263682378413280407329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (798100996163341573835949005382339692478751720737674263682378413280407329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (6440204642542842816707382418554703231186452411930579089134577856289 : Int) * 798100996163341573835949005382339692478751720737674263682378413280407329 = (6440204642542842816707382418554703231186452411930579089134577856289 : Int) * 798100996163341573835949005382339692478751720737674263682378413280407329 := rfl
  have hBridge19 : (q11EdgeS000G032082F02LogP2 * (q11EdgeS000G032082F02LogY ^ 2)) = q11EdgeS000G032082F02LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G032082F02LogY ^ 2) 2 q11EdgeS000G032082F02LogP2 q11EdgeS000G032082F02LogP3 q11EdgeS000G032082F02LogP2_exact hBridge19
theorem q11EdgeS000G032082F02LogP4_exact : (q11EdgeS000G032082F02LogY ^ 2) ^ (4 : Nat) = q11EdgeS000G032082F02LogP4 := by
  have hBridge1 : q11EdgeS000G032082F02LogP4 = N3.frac (119820986307574853191019339398904429354114083620312373276208310977480172091733347364254081) (740304638455423677218610092654183920304401537617057668304546639296090319504534738467201896165761) := rfl
  have hBridge2 : q11EdgeS000G032082F02LogP3 = N3.frac (6440204642542842816707382418554703231186452411930579089134577856289) (798100996163341573835949005382339692478751720737674263682378413280407329) := rfl
  have hBridge3 : q11EdgeS000G032082F02LogY = N3.frac (-136400703823) (963110923953) := rfl
  have hInt4 : (963110923953 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (963110923953 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (927582651837601349146209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-136400703823 : Int) * (-136400703823 : Int) * (927582651837601349146209 : Int) = (18605152003409766815329 : Int) * 963110923953 * 963110923953 := rfl
  have hBridge8 : (q11EdgeS000G032082F02LogY * q11EdgeS000G032082F02LogY) = N3.frac (18605152003409766815329) (927582651837601349146209) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G032082F02LogY ^ 2) = (q11EdgeS000G032082F02LogY * q11EdgeS000G032082F02LogY) := pow_two q11EdgeS000G032082F02LogY
  have hBridge10 : (q11EdgeS000G032082F02LogY ^ 2) = N3.frac (18605152003409766815329) (927582651837601349146209) := hBridge9.trans hBridge8
  have hInt11 : (798100996163341573835949005382339692478751720737674263682378413280407329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (927582651837601349146209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (740304638455423677218610092654183920304401537617057668304546639296090319504534738467201896165761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (6440204642542842816707382418554703231186452411930579089134577856289 : Int) * (18605152003409766815329 : Int) * (740304638455423677218610092654183920304401537617057668304546639296090319504534738467201896165761 : Int) = (119820986307574853191019339398904429354114083620312373276208310977480172091733347364254081 : Int) * 798100996163341573835949005382339692478751720737674263682378413280407329 * 927582651837601349146209 := rfl
  have hBridge15 : (q11EdgeS000G032082F02LogP3 * (q11EdgeS000G032082F02LogY ^ 2)) = N3.frac (119820986307574853191019339398904429354114083620312373276208310977480172091733347364254081) (740304638455423677218610092654183920304401537617057668304546639296090319504534738467201896165761) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (740304638455423677218610092654183920304401537617057668304546639296090319504534738467201896165761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (740304638455423677218610092654183920304401537617057668304546639296090319504534738467201896165761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (119820986307574853191019339398904429354114083620312373276208310977480172091733347364254081 : Int) * 740304638455423677218610092654183920304401537617057668304546639296090319504534738467201896165761 = (119820986307574853191019339398904429354114083620312373276208310977480172091733347364254081 : Int) * 740304638455423677218610092654183920304401537617057668304546639296090319504534738467201896165761 := rfl
  have hBridge19 : (q11EdgeS000G032082F02LogP3 * (q11EdgeS000G032082F02LogY ^ 2)) = q11EdgeS000G032082F02LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G032082F02LogY ^ 2) 3 q11EdgeS000G032082F02LogP3 q11EdgeS000G032082F02LogP4 q11EdgeS000G032082F02LogP3_exact hBridge19
theorem q11EdgeS000G032082F02LogP5_exact : (q11EdgeS000G032082F02LogY ^ 2) ^ (5 : Nat) = q11EdgeS000G032082F02LogP5 := by
  have hBridge1 : q11EdgeS000G032082F02LogP5 = N3.frac (2229287663450910517888159066490632267812006084327031635594773333241477877358941508611219023914993553904961607649) (686693739706158603792066005568300968972144710409257370135318039827543425034414460856680189479592343872761463248088750049) := rfl
  have hBridge2 : q11EdgeS000G032082F02LogP4 = N3.frac (119820986307574853191019339398904429354114083620312373276208310977480172091733347364254081) (740304638455423677218610092654183920304401537617057668304546639296090319504534738467201896165761) := rfl
  have hBridge3 : q11EdgeS000G032082F02LogY = N3.frac (-136400703823) (963110923953) := rfl
  have hInt4 : (963110923953 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (963110923953 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (927582651837601349146209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-136400703823 : Int) * (-136400703823 : Int) * (927582651837601349146209 : Int) = (18605152003409766815329 : Int) * 963110923953 * 963110923953 := rfl
  have hBridge8 : (q11EdgeS000G032082F02LogY * q11EdgeS000G032082F02LogY) = N3.frac (18605152003409766815329) (927582651837601349146209) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G032082F02LogY ^ 2) = (q11EdgeS000G032082F02LogY * q11EdgeS000G032082F02LogY) := pow_two q11EdgeS000G032082F02LogY
  have hBridge10 : (q11EdgeS000G032082F02LogY ^ 2) = N3.frac (18605152003409766815329) (927582651837601349146209) := hBridge9.trans hBridge8
  have hInt11 : (740304638455423677218610092654183920304401537617057668304546639296090319504534738467201896165761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (927582651837601349146209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (686693739706158603792066005568300968972144710409257370135318039827543425034414460856680189479592343872761463248088750049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (119820986307574853191019339398904429354114083620312373276208310977480172091733347364254081 : Int) * (18605152003409766815329 : Int) * (686693739706158603792066005568300968972144710409257370135318039827543425034414460856680189479592343872761463248088750049 : Int) = (2229287663450910517888159066490632267812006084327031635594773333241477877358941508611219023914993553904961607649 : Int) * 740304638455423677218610092654183920304401537617057668304546639296090319504534738467201896165761 * 927582651837601349146209 := rfl
  have hBridge15 : (q11EdgeS000G032082F02LogP4 * (q11EdgeS000G032082F02LogY ^ 2)) = N3.frac (2229287663450910517888159066490632267812006084327031635594773333241477877358941508611219023914993553904961607649) (686693739706158603792066005568300968972144710409257370135318039827543425034414460856680189479592343872761463248088750049) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (686693739706158603792066005568300968972144710409257370135318039827543425034414460856680189479592343872761463248088750049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (686693739706158603792066005568300968972144710409257370135318039827543425034414460856680189479592343872761463248088750049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (2229287663450910517888159066490632267812006084327031635594773333241477877358941508611219023914993553904961607649 : Int) * 686693739706158603792066005568300968972144710409257370135318039827543425034414460856680189479592343872761463248088750049 = (2229287663450910517888159066490632267812006084327031635594773333241477877358941508611219023914993553904961607649 : Int) * 686693739706158603792066005568300968972144710409257370135318039827543425034414460856680189479592343872761463248088750049 := rfl
  have hBridge19 : (q11EdgeS000G032082F02LogP4 * (q11EdgeS000G032082F02LogY ^ 2)) = q11EdgeS000G032082F02LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G032082F02LogY ^ 2) 4 q11EdgeS000G032082F02LogP4 q11EdgeS000G032082F02LogP5 q11EdgeS000G032082F02LogP4_exact hBridge19
theorem q11EdgeS000G032082F02LogP6_exact : (q11EdgeS000G032082F02LogY ^ 2) ^ (6 : Nat) = q11EdgeS000G032082F02LogP6 := by
  have hBridge1 : q11EdgeS000G032082F02LogP6 = N3.frac (41476235837830385820365157138941178145493421371858230310075922350754172920144873401232643666469753270197131724386092280845342736851521) (636965200076918161560037353344914119427935317494257515565863157389118126544742747284226361686182303005876193791819836430833439391806024156914241) := rfl
  have hBridge2 : q11EdgeS000G032082F02LogP5 = N3.frac (2229287663450910517888159066490632267812006084327031635594773333241477877358941508611219023914993553904961607649) (686693739706158603792066005568300968972144710409257370135318039827543425034414460856680189479592343872761463248088750049) := rfl
  have hBridge3 : q11EdgeS000G032082F02LogY = N3.frac (-136400703823) (963110923953) := rfl
  have hInt4 : (963110923953 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (963110923953 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (927582651837601349146209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-136400703823 : Int) * (-136400703823 : Int) * (927582651837601349146209 : Int) = (18605152003409766815329 : Int) * 963110923953 * 963110923953 := rfl
  have hBridge8 : (q11EdgeS000G032082F02LogY * q11EdgeS000G032082F02LogY) = N3.frac (18605152003409766815329) (927582651837601349146209) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G032082F02LogY ^ 2) = (q11EdgeS000G032082F02LogY * q11EdgeS000G032082F02LogY) := pow_two q11EdgeS000G032082F02LogY
  have hBridge10 : (q11EdgeS000G032082F02LogY ^ 2) = N3.frac (18605152003409766815329) (927582651837601349146209) := hBridge9.trans hBridge8
  have hInt11 : (686693739706158603792066005568300968972144710409257370135318039827543425034414460856680189479592343872761463248088750049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (927582651837601349146209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (636965200076918161560037353344914119427935317494257515565863157389118126544742747284226361686182303005876193791819836430833439391806024156914241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (2229287663450910517888159066490632267812006084327031635594773333241477877358941508611219023914993553904961607649 : Int) * (18605152003409766815329 : Int) * (636965200076918161560037353344914119427935317494257515565863157389118126544742747284226361686182303005876193791819836430833439391806024156914241 : Int) = (41476235837830385820365157138941178145493421371858230310075922350754172920144873401232643666469753270197131724386092280845342736851521 : Int) * 686693739706158603792066005568300968972144710409257370135318039827543425034414460856680189479592343872761463248088750049 * 927582651837601349146209 := rfl
  have hBridge15 : (q11EdgeS000G032082F02LogP5 * (q11EdgeS000G032082F02LogY ^ 2)) = N3.frac (41476235837830385820365157138941178145493421371858230310075922350754172920144873401232643666469753270197131724386092280845342736851521) (636965200076918161560037353344914119427935317494257515565863157389118126544742747284226361686182303005876193791819836430833439391806024156914241) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (636965200076918161560037353344914119427935317494257515565863157389118126544742747284226361686182303005876193791819836430833439391806024156914241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (636965200076918161560037353344914119427935317494257515565863157389118126544742747284226361686182303005876193791819836430833439391806024156914241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (41476235837830385820365157138941178145493421371858230310075922350754172920144873401232643666469753270197131724386092280845342736851521 : Int) * 636965200076918161560037353344914119427935317494257515565863157389118126544742747284226361686182303005876193791819836430833439391806024156914241 = (41476235837830385820365157138941178145493421371858230310075922350754172920144873401232643666469753270197131724386092280845342736851521 : Int) * 636965200076918161560037353344914119427935317494257515565863157389118126544742747284226361686182303005876193791819836430833439391806024156914241 := rfl
  have hBridge19 : (q11EdgeS000G032082F02LogP5 * (q11EdgeS000G032082F02LogY ^ 2)) = q11EdgeS000G032082F02LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G032082F02LogY ^ 2) 5 q11EdgeS000G032082F02LogP5 q11EdgeS000G032082F02LogP6 q11EdgeS000G032082F02LogP5_exact hBridge19
def q11EdgeS000G032082F02LogPositive : QI := ⟨((3497072325847 : Rat) / 1099511627776), ((3497072325891 : Rat) / 1099511627776)⟩
theorem q11EdgeS000G032082F02LogPositive_exact : logPos q11EdgeS000G032082F02LogArgument q11EdgeS000G032082F02LogK = q11EdgeS000G032082F02LogPositive := by
  refine q11LogPos082_exact q11EdgeS000G032082F02LogArgument q11EdgeS000G032082F02LogK q11EdgeS000G032082F02LogDown q11EdgeS000G032082F02LogUp q11EdgeS000G032082F02LogY q11EdgeS000G032082F02LogH0 q11EdgeS000G032082F02LogP6 q11EdgeS000G032082F02LogPositive
    q11EdgeS000G032082F02LogDown_exact q11EdgeS000G032082F02LogUp_exact q11EdgeS000G032082F02LogY_exact q11EdgeS000G032082F02LogH0_exact q11EdgeS000G032082F02LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G032082F02LogDown = N3.frac (413355110065) (549755813888) := rfl
  have hBridge5 : q11EdgeS000G032082F02LogUp = N3.frac (826710220131) (1099511627776) := rfl
  have hBridge6 : q11EdgeS000G032082F02LogY = N3.frac (-136400703823) (963110923953) := rfl
  have hBridge7 : q11EdgeS000G032082F02LogH0 = N3.frac (9858009939120621004525338551505180920345147001331657046560362260755184364605066911501336150021418466412058160557273046884) (9791744066180409720738718968288736039047248648428299537114720197540896986601835830734143442579372310778265309278302546995) := rfl
  have hBridge8 : q11EdgeS000G032082F02LogP6 = N3.frac (41476235837830385820365157138941178145493421371858230310075922350754172920144873401232643666469753270197131724386092280845342736851521) (636965200076918161560037353344914119427935317494257515565863157389118126544742747284226361686182303005876193791819836430833439391806024156914241) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (549755813888 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 549755813887 rfl
  have hInt11 : (0 : Int) * 549755813888 < (413355110065 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 413355110064 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS000G032082F02LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (963110923953 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 963110923952 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-136400703823 : Int) * 1 < (0 : Int) * 963110923953 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 136400703822 rfl
  have hBridge16 : q11EdgeS000G032082F02LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS000G032082F02LogY) = N3.frac (136400703823) (963110923953) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-136400703823) (963110923953))
  have hInt18 : (963110923953 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (9791744066180409720738718968288736039047248648428299537114720197540896986601835830734143442579372310778265309278302546995 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (9430535674690319585728770331250171473849325131610310028463200385210683975270487568664382205286655467772439762529593269651827653671235 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-136400703823 : Int) * (9858009939120621004525338551505180920345147001331657046560362260755184364605066911501336150021418466412058160557273046884 : Int) * (9430535674690319585728770331250171473849325131610310028463200385210683975270487568664382205286655467772439762529593269651827653671235 : Int) = (-1344639493990182086710093446462662013566028951064035939401690893620854598828256176160791104467834595343414018634022781496565277037532 : Int) * 963110923953 * 9791744066180409720738718968288736039047248648428299537114720197540896986601835830734143442579372310778265309278302546995 := rfl
  have hBridge22 : (q11EdgeS000G032082F02LogY * q11EdgeS000G032082F02LogH0) = N3.frac (-1344639493990182086710093446462662013566028951064035939401690893620854598828256176160791104467834595343414018634022781496565277037532) (9430535674690319585728770331250171473849325131610310028463200385210683975270487568664382205286655467772439762529593269651827653671235) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (9430535674690319585728770331250171473849325131610310028463200385210683975270487568664382205286655467772439762529593269651827653671235 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (9430535674690319585728770331250171473849325131610310028463200385210683975270487568664382205286655467772439762529593269651827653671235 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-1344639493990182086710093446462662013566028951064035939401690893620854598828256176160791104467834595343414018634022781496565277037532 : Int) * (9430535674690319585728770331250171473849325131610310028463200385210683975270487568664382205286655467772439762529593269651827653671235 : Int) = (-2689278987980364173420186892925324027132057902128071878803381787241709197656512352321582208935669190686828037268045562993130554075064 : Int) * 1 * 9430535674690319585728770331250171473849325131610310028463200385210683975270487568664382205286655467772439762529593269651827653671235 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS000G032082F02LogY * q11EdgeS000G032082F02LogH0)) = N3.frac (-2689278987980364173420186892925324027132057902128071878803381787241709197656512352321582208935669190686828037268045562993130554075064) (9430535674690319585728770331250171473849325131610310028463200385210683975270487568664382205286655467772439762529593269651827653671235) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (963110923953 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (636965200076918161560037353344914119427935317494257515565863157389118126544742747284226361686182303005876193791819836430833439391806024156914241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (613468142371988157248853703261212972655674171431014760588352745138995418004367562731606832706378596881186830191166485198213323590491126303117112502893714673 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (136400703823 : Int) * (41476235837830385820365157138941178145493421371858230310075922350754172920144873401232643666469753270197131724386092280845342736851521 : Int) * (613468142371988157248853703261212972655674171431014760588352745138995418004367562731606832706378596881186830191166485198213323590491126303117112502893714673 : Int) = (5657387760208800715193446680617569700042128570737772819669587337208765861162007907053364471869437611796044657162104639699932130718208543448064783 : Int) * 963110923953 * 636965200076918161560037353344914119427935317494257515565863157389118126544742747284226361686182303005876193791819836430833439391806024156914241 := rfl
  have hBridge32 : ((-q11EdgeS000G032082F02LogY) * q11EdgeS000G032082F02LogP6) = N3.frac (5657387760208800715193446680617569700042128570737772819669587337208765861162007907053364471869437611796044657162104639699932130718208543448064783) (613468142371988157248853703261212972655674171431014760588352745138995418004367562731606832706378596881186830191166485198213323590491126303117112502893714673) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (963110923953 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (963110923953 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (927582651837601349146209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-136400703823 : Int) * (-136400703823 : Int) * (927582651837601349146209 : Int) = (18605152003409766815329 : Int) * 963110923953 * 963110923953 := rfl
  have hBridge37 : (q11EdgeS000G032082F02LogY * q11EdgeS000G032082F02LogY) = N3.frac (18605152003409766815329) (927582651837601349146209) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS000G032082F02LogY ^ 2) = (q11EdgeS000G032082F02LogY * q11EdgeS000G032082F02LogY) := pow_two q11EdgeS000G032082F02LogY
  have hBridge39 : (q11EdgeS000G032082F02LogY ^ 2) = N3.frac (18605152003409766815329) (927582651837601349146209) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (927582651837601349146209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (927582651837601349146209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 927582651837601349146209 - (18605152003409766815329 : Int) * 1) * (927582651837601349146209 : Int) = (908977499834191582330880 : Int) * 1 * 927582651837601349146209 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS000G032082F02LogY ^ 2)) = N3.frac (908977499834191582330880) (927582651837601349146209) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (613468142371988157248853703261212972655674171431014760588352745138995418004367562731606832706378596881186830191166485198213323590491126303117112502893714673 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (927582651837601349146209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (601163397328008467214527220985889190367651574878692009011863910372527876631259999404410132325071791404709807415857220969445092310625030490123295838814863360 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (908977499834191582330880 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (5657387760208800715193446680617569700042128570737772819669587337208765861162007907053364471869437611796044657162104639699932130718208543448064783 : Int) * 927582651837601349146209 * (601163397328008467214527220985889190367651574878692009011863910372527876631259999404410132325071791404709807415857220969445092310625030490123295838814863360 : Int) = (5657387760208800715193446680617569700042128570737772819669587337208765861162007907053364471869437611796044657162104639699932130718208543448064783 : Int) * 613468142371988157248853703261212972655674171431014760588352745138995418004367562731606832706378596881186830191166485198213323590491126303117112502893714673 * (908977499834191582330880 : Int) := rfl
  have hBridge50 : (((-q11EdgeS000G032082F02LogY) * q11EdgeS000G032082F02LogP6) / ((1 : Rat) - (q11EdgeS000G032082F02LogY ^ 2))) = N3.frac (5657387760208800715193446680617569700042128570737772819669587337208765861162007907053364471869437611796044657162104639699932130718208543448064783) (601163397328008467214527220985889190367651574878692009011863910372527876631259999404410132325071791404709807415857220969445092310625030490123295838814863360) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (601163397328008467214527220985889190367651574878692009011863910372527876631259999404410132325071791404709807415857220969445092310625030490123295838814863360 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (300581698664004233607263610492944595183825787439346004505931955186263938315629999702205066162535895702354903707928610484722546155312515245061647919407431680 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (5657387760208800715193446680617569700042128570737772819669587337208765861162007907053364471869437611796044657162104639699932130718208543448064783 : Int) * (300581698664004233607263610492944595183825787439346004505931955186263938315629999702205066162535895702354903707928610484722546155312515245061647919407431680 : Int) = (5657387760208800715193446680617569700042128570737772819669587337208765861162007907053364471869437611796044657162104639699932130718208543448064783 : Int) * 1 * 601163397328008467214527220985889190367651574878692009011863910372527876631259999404410132325071791404709807415857220969445092310625030490123295838814863360 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS000G032082F02LogY) * q11EdgeS000G032082F02LogP6) / ((1 : Rat) - (q11EdgeS000G032082F02LogY ^ 2)))) = N3.frac (5657387760208800715193446680617569700042128570737772819669587337208765861162007907053364471869437611796044657162104639699932130718208543448064783) (300581698664004233607263610492944595183825787439346004505931955186263938315629999702205066162535895702354903707928610484722546155312515245061647919407431680) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hBridge61 : (q11EdgeS000G032082F02LogK : Rat) = (5 : Rat) := by simp only [q11EdgeS000G032082F02LogK, Int.cast_ofNat]
  have hBridge62 : (q11EdgeS000G032082F02LogK : Rat) = N3.frac (5) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (5 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS000G032082F02LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((826710220131 : Int) * 549755813888 - (413355110065 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := rfl
  have hBridge71 : (q11EdgeS000G032082F02LogUp - q11EdgeS000G032082F02LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (826710220130 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (413355110065 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 549755813888 * (826710220130 : Int) = (1 : Int) * 1099511627776 * (413355110065 : Int) := rfl
  have hBridge77 : ((q11EdgeS000G032082F02LogUp - q11EdgeS000G032082F02LogDown) / q11EdgeS000G032082F02LogDown) = N3.frac (1) (826710220130) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (9430535674690319585728770331250171473849325131610310028463200385210683975270487568664382205286655467772439762529593269651827653671235 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (300581698664004233607263610492944595183825787439346004505931955186263938315629999702205066162535895702354903707928610484722546155312515245061647919407431680 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (4628958159425665197551859601591346765830917126565928469391352109868464650060701995413958018903052793816265517102100601464727210791812734773949377958874447872 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-2689278987980364173420186892925324027132057902128071878803381787241709197656512352321582208935669190686828037268045562993130554075064 : Int) * 300581698664004233607263610492944595183825787439346004505931955186263938315629999702205066162535895702354903707928610484722546155312515245061647919407431680 - (5657387760208800715193446680617569700042128570737772819669587337208765861162007907053364471869437611796044657162104639699932130718208543448064783 : Int) * 9430535674690319585728770331250171473849325131610310028463200385210683975270487568664382205286655467772439762529593269651827653671235) * (4628958159425665197551859601591346765830917126565928469391352109868464650060701995413958018903052793816265517102100601464727210791812734773949377958874447872 : Int) = (-1320026809146672617666909667762057180401956418545410119126510703422050411263526514142239061766676605687080933101695029036693020166930778501499711796646992871 : Int) * 9430535674690319585728770331250171473849325131610310028463200385210683975270487568664382205286655467772439762529593269651827653671235 * 300581698664004233607263610492944595183825787439346004505931955186263938315629999702205066162535895702354903707928610484722546155312515245061647919407431680 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS000G032082F02LogY * q11EdgeS000G032082F02LogH0)) - ((2 : Rat) * (((-q11EdgeS000G032082F02LogY) * q11EdgeS000G032082F02LogP6) / ((1 : Rat) - (q11EdgeS000G032082F02LogY ^ 2))))) = N3.frac (-1320026809146672617666909667762057180401956418545410119126510703422050411263526514142239061766676605687080933101695029036693020166930778501499711796646992871) (4628958159425665197551859601591346765830917126565928469391352109868464650060701995413958018903052793816265517102100601464727210791812734773949377958874447872) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (5 : Int) * (693147180559945309417 : Int) * (200000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS000G032082F02LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (4628958159425665197551859601591346765830917126565928469391352109868464650060701995413958018903052793816265517102100601464727210791812734773949377958874447872 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (441451850836340446238695106658110310156909668594925734461913310038420166975088309804340173616700438863398124418458995958779069022351525761980951114547200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-1320026809146672617666909667762057180401956418545410119126510703422050411263526514142239061766676605687080933101695029036693020166930778501499711796646992871 : Int) * 200000000000000000000 + (693147180559945309417 : Int) * 4628958159425665197551859601591346765830917126565928469391352109868464650060701995413958018903052793816265517102100601464727210791812734773949377958874447872) * (441451850836340446238695106658110310156909668594925734461913310038420166975088309804340173616700438863398124418458995958779069022351525761980951114547200000000000000000000 : Int) = (1404067962315806930843249972868336936270827431567539936234890584040258518071580091362989677306175448504814112782267998407079772026087231614433274163693724124245850360270537 : Int) * 4628958159425665197551859601591346765830917126565928469391352109868464650060701995413958018903052793816265517102100601464727210791812734773949377958874447872 * 200000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS000G032082F02LogY * q11EdgeS000G032082F02LogH0)) - ((2 : Rat) * (((-q11EdgeS000G032082F02LogY) * q11EdgeS000G032082F02LogP6) / ((1 : Rat) - (q11EdgeS000G032082F02LogY ^ 2))))) + ((q11EdgeS000G032082F02LogK : Rat) * L2.lo)) = N3.frac (1404067962315806930843249972868336936270827431567539936234890584040258518071580091362989677306175448504814112782267998407079772026087231614433274163693724124245850360270537) (441451850836340446238695106658110310156909668594925734461913310038420166975088309804340173616700438863398124418458995958779069022351525761980951114547200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (9430535674690319585728770331250171473849325131610310028463200385210683975270487568664382205286655467772439762529593269651827653671235 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (300581698664004233607263610492944595183825787439346004505931955186263938315629999702205066162535895702354903707928610484722546155312515245061647919407431680 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (23144790797128325987759298007956733829154585632829642346956760549342323250303509977069790094515263969081327585510503007323636053959063673869746889794372239360 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-2689278987980364173420186892925324027132057902128071878803381787241709197656512352321582208935669190686828037268045562993130554075064 : Int) * 300581698664004233607263610492944595183825787439346004505931955186263938315629999702205066162535895702354903707928610484722546155312515245061647919407431680 + (5657387760208800715193446680617569700042128570737772819669587337208765861162007907053364471869437611796044657162104639699932130718208543448064783 : Int) * 9430535674690319585728770331250171473849325131610310028463200385210683975270487568664382205286655467772439762529593269651827653671235) * (23144790797128325987759298007956733829154585632829642346956760549342323250303509977069790094515263969081327585510503007323636053959063673869746889794372239360 : Int) = (-6600134044862125373262393028670495113194676358920562795738936502881135606387482628092246091147164899767511273291884267980500986320864344376894443292232987773 : Int) * 9430535674690319585728770331250171473849325131610310028463200385210683975270487568664382205286655467772439762529593269651827653671235 * 300581698664004233607263610492944595183825787439346004505931955186263938315629999702205066162535895702354903707928610484722546155312515245061647919407431680 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS000G032082F02LogY * q11EdgeS000G032082F02LogH0)) + ((2 : Rat) * (((-q11EdgeS000G032082F02LogY) * q11EdgeS000G032082F02LogP6) / ((1 : Rat) - (q11EdgeS000G032082F02LogY ^ 2))))) = N3.frac (-6600134044862125373262393028670495113194676358920562795738936502881135606387482628092246091147164899767511273291884267980500986320864344376894443292232987773) (23144790797128325987759298007956733829154585632829642346956760549342323250303509977069790094515263969081327585510503007323636053959063673869746889794372239360) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (23144790797128325987759298007956733829154585632829642346956760549342323250303509977069790094515263969081327585510503007323636053959063673869746889794372239360 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (826710220130 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (23144790797128325987759298007956733829154585632829642346956760549342323250303509977069790094515263969081327585510503007323636053959063673869746889794372239360 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-6600134044862125373262393028670495113194676358920562795738936502881135606387482628092246091147164899767511273291884267980500986320864344376894443292232987773 : Int) * 826710220130 + (1 : Int) * 23144790797128325987759298007956733829154585632829642346956760549342323250303509977069790094515263969081327585510503007323636053959063673869746889794372239360) * (23144790797128325987759298007956733829154585632829642346956760549342323250303509977069790094515263969081327585510503007323636053959063673869746889794372239360 : Int) = (-6600134044834129117460101371100976518730077485873176576010493525870086712449887460781484965892573461655837297597518579909966472355191887541388473273797784701 : Int) * 23144790797128325987759298007956733829154585632829642346956760549342323250303509977069790094515263969081327585510503007323636053959063673869746889794372239360 * 826710220130 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS000G032082F02LogY * q11EdgeS000G032082F02LogH0)) + ((2 : Rat) * (((-q11EdgeS000G032082F02LogY) * q11EdgeS000G032082F02LogP6) / ((1 : Rat) - (q11EdgeS000G032082F02LogY ^ 2))))) + ((q11EdgeS000G032082F02LogUp - q11EdgeS000G032082F02LogDown) / q11EdgeS000G032082F02LogDown)) = N3.frac (-6600134044834129117460101371100976518730077485873176576010493525870086712449887460781484965892573461655837297597518579909966472355191887541388473273797784701) (23144790797128325987759298007956733829154585632829642346956760549342323250303509977069790094515263969081327585510503007323636053959063673869746889794372239360) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (5 : Int) * (693147180559945309418 : Int) * (100000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS000G032082F02LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (23144790797128325987759298007956733829154585632829642346956760549342323250303509977069790094515263969081327585510503007323636053959063673869746889794372239360 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (441451850836340446238695106658110310156909668594925734461913310038420166975088309804340173616700438863398124418458995958779069022351525761980951114547200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-6600134044834129117460101371100976518730077485873176576010493525870086712449887460781484965892573461655837297597518579909966472355191887541388473273797784701 : Int) * 100000000000000000000 + (346573590279972654709 : Int) * 23144790797128325987759298007956733829154585632829642346956760549342323250303509977069790094515263969081327585510503007323636053959063673869746889794372239360) * (441451850836340446238695106658110310156909668594925734461913310038420166975088309804340173616700438863398124418458995958779069022351525761980951114547200000000000000000000 : Int) = (1404067962332958457694716550812042514373292128392446432068627631605800997693515533575598433546873826431925096027803522491531547889868483903303671082548103740474883533812023 : Int) * 23144790797128325987759298007956733829154585632829642346956760549342323250303509977069790094515263969081327585510503007323636053959063673869746889794372239360 * 100000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS000G032082F02LogY * q11EdgeS000G032082F02LogH0)) + ((2 : Rat) * (((-q11EdgeS000G032082F02LogY) * q11EdgeS000G032082F02LogP6) / ((1 : Rat) - (q11EdgeS000G032082F02LogY ^ 2))))) + ((q11EdgeS000G032082F02LogUp - q11EdgeS000G032082F02LogDown) / q11EdgeS000G032082F02LogDown)) + ((q11EdgeS000G032082F02LogK : Rat) * L2.hi)) = N3.frac (1404067962332958457694716550812042514373292128392446432068627631605800997693515533575598433546873826431925096027803522491531547889868483903303671082548103740474883533812023) (441451850836340446238695106658110310156909668594925734461913310038420166975088309804340173616700438863398124418458995958779069022351525761980951114547200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (441451850836340446238695106658110310156909668594925734461913310038420166975088309804340173616700438863398124418458995958779069022351525761980951114547200000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (3497072325847 : Int) * 441451850836340446238695106658110310156909668594925734461913310038420166975088309804340173616700438863398124418458995958779069022351525761980951114547200000000000000000000 ≤ (1404067962315806930843249972868336936270827431567539936234890584040258518071580091362989677306175448504814112782267998407079772026087231614433274163693724124245850360270537 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 280308628533078399357422742847602194080171856553890569615543667730364663191594131863544504685722439530849900473762578669962942875194051201388072303556598034374176603635712 rfl
  have hInt115 : (1404067962315806930843249972868336936270827431567539936234890584040258518071580091362989677306175448504814112782267998407079772026087231614433274163693724124245850360270537 : Int) * 1099511627776 < ((3497072325847 : Int)+1) * 441451850836340446238695106658110310156909668594925734461913310038420166975088309804340173616700438863398124418458995958779069022351525761980951114547200000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 161143222303262046881272363810508116076737812041035164846369642308055503783494177940795668930977999332548223944696417288816126147157474560592878810990601965625823396364287 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS000G032082F02LogY * q11EdgeS000G032082F02LogH0)) - ((2 : Rat) * (((-q11EdgeS000G032082F02LogY) * q11EdgeS000G032082F02LogP6) / ((1 : Rat) - (q11EdgeS000G032082F02LogY ^ 2))))) + ((q11EdgeS000G032082F02LogK : Rat) * L2.lo))) = N3.frac (3497072325847) 1099511627776 := root129_rdn_cert (3497072325847 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (441451850836340446238695106658110310156909668594925734461913310038420166975088309804340173616700438863398124418458995958779069022351525761980951114547200000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((3497072325891 : Int)-1) * 441451850836340446238695106658110310156909668594925734461913310038420166975088309804340173616700438863398124418458995958779069022351525761980951114547200000000000000000000 < (1404067962332958457694716550812042514373292128392446432068627631605800997693515533575598433546873826431925096027803522491531547889868483903303671082548103740474883533812023 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 156182249870228498837632229280918980860336200120467413699221153667844626034633455917989012848229437711358121408849925002496121441694327985001091324645449505676543129550847 rfl
  have hInt119 : (1404067962332958457694716550812042514373292128392446432068627631605800997693515533575598433546873826431925096027803522491531547889868483903303671082548103740474883533812023 : Int) * 1099511627776 ≤ (3497072325891 : Int) * 441451850836340446238695106658110310156909668594925734461913310038420166975088309804340173616700438863398124418458995958779069022351525761980951114547200000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 285269600966111947401062877377191329296573468474458320762692156370575540940454853886351160768471001152040003009609070956282947580657197776979859789901750494323456870449152 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS000G032082F02LogY * q11EdgeS000G032082F02LogH0)) + ((2 : Rat) * (((-q11EdgeS000G032082F02LogY) * q11EdgeS000G032082F02LogP6) / ((1 : Rat) - (q11EdgeS000G032082F02LogY ^ 2))))) + ((q11EdgeS000G032082F02LogUp - q11EdgeS000G032082F02LogDown) / q11EdgeS000G032082F02LogDown)) + ((q11EdgeS000G032082F02LogK : Rat) * L2.hi))) = N3.frac (3497072325891) 1099511627776 := root129_rup_cert (3497072325891 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS000G032082F02LogPositive.lo = N3.frac (3497072325847) (1099511627776) := rfl
  have hBridge122 : q11EdgeS000G032082F02LogPositive.hi = N3.frac (3497072325891) (1099511627776) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (3497072325847 : Int) * 1099511627776 = (3497072325847 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS000G032082F02LogY * q11EdgeS000G032082F02LogH0)) - ((2 : Rat) * (((-q11EdgeS000G032082F02LogY) * q11EdgeS000G032082F02LogP6) / ((1 : Rat) - (q11EdgeS000G032082F02LogY ^ 2))))) + ((q11EdgeS000G032082F02LogK : Rat) * L2.lo))) = q11EdgeS000G032082F02LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (3497072325891 : Int) * 1099511627776 = (3497072325891 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS000G032082F02LogY * q11EdgeS000G032082F02LogH0)) + ((2 : Rat) * (((-q11EdgeS000G032082F02LogY) * q11EdgeS000G032082F02LogP6) / ((1 : Rat) - (q11EdgeS000G032082F02LogY ^ 2))))) + ((q11EdgeS000G032082F02LogUp - q11EdgeS000G032082F02LogDown) / q11EdgeS000G032082F02LogDown)) + ((q11EdgeS000G032082F02LogK : Rat) * L2.hi))) = q11EdgeS000G032082F02LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS000G032082F02LogValue : QI := ⟨((3497072325847 : Rat) / 1099511627776), ((3497072325891 : Rat) / 1099511627776)⟩
theorem q11EdgeS000G032082F02LogValue_exact : logI q11EdgeS000G032082F02LogArgument = q11EdgeS000G032082F02LogValue := by
  refine q11LogI082_exact q11EdgeS000G032082F02LogArgument q11EdgeS000G032082F02LogK q11EdgeS000G032082F02LogPositive q11EdgeS000G032082F02LogValue q11EdgeS000G032082F02LogK_exact q11EdgeS000G032082F02LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G032082F02LogArgument = N3.frac (547751287276847200146348684700441) (22765644434153587466271376562500) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (22765644434153587466271376562500 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 22765644434153587466271376562499 rfl
  have hInt7 : (0 : Int) * 22765644434153587466271376562500 < (547751287276847200146348684700441 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 547751287276847200146348684700440 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS000G032082F02LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS000G032082F02LogPositive.lo = N3.frac (3497072325847) (1099511627776) := rfl
  have hBridge10 : q11EdgeS000G032082F02LogPositive.hi = N3.frac (3497072325891) (1099511627776) := rfl
  have hBridge11 : q11EdgeS000G032082F02LogValue.lo = N3.frac (3497072325847) (1099511627776) := rfl
  have hBridge12 : q11EdgeS000G032082F02LogValue.hi = N3.frac (3497072325891) (1099511627776) := rfl
  have hInt13 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3497072325847 : Int) * 1099511627776 = (3497072325847 : Int) * 1099511627776 := rfl
  have hBridge16 : q11EdgeS000G032082F02LogPositive.lo = q11EdgeS000G032082F02LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (3497072325891 : Int) * 1099511627776 = (3497072325891 : Int) * 1099511627776 := rfl
  have hBridge20 : q11EdgeS000G032082F02LogPositive.hi = q11EdgeS000G032082F02LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS000G032082F02AtanMagnitude : Rat := ((23402503432225021 : Rat) / 272250585937500)
def q11EdgeS000G032082F02AtanReduced : Rat := ((272250585937500 : Rat) / 23402503432225021)
def q11EdgeS000G032082F02AtanRatio : Rat := ((272250585937500 : Rat) / 23402503432225021)
def q11EdgeS000G032082F02AtanDown : Rat := ((6395526995 : Rat) / 549755813888)
def q11EdgeS000G032082F02AtanUp : Rat := ((12791053991 : Rat) / 1099511627776)
def q11EdgeS000G032082F02AtanIndex : Nat := 0
theorem q11EdgeS000G032082F02AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS000G032082F02AtanArgument = q11EdgeS000G032082F02AtanMagnitude := by
  have hBridge1 : q11EdgeS000G032082F02AtanArgument = N3.frac (23402503432225021) (272250585937500) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (272250585937500 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 272250585937499 rfl
  have hInt5 : (0 : Int) * 272250585937500 ≤ (23402503432225021 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 23402503432225021 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS000G032082F02AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS000G032082F02AtanMagnitude = N3.frac (23402503432225021) (272250585937500) := rfl
  have hInt8 : (272250585937500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (272250585937500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (23402503432225021 : Int) * 272250585937500 = (23402503432225021 : Int) * 272250585937500 := rfl
  have hBridge11 : q11EdgeS000G032082F02AtanArgument = q11EdgeS000G032082F02AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS000G032082F02AtanReduced_exact : q11AtanPArg082 q11EdgeS000G032082F02AtanMagnitude = q11EdgeS000G032082F02AtanReduced := by
  have hBridge1 : q11EdgeS000G032082F02AtanMagnitude = N3.frac (23402503432225021) (272250585937500) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (272250585937500 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 272250585937499 rfl
  have hInt5 : (1 : Int) * 272250585937500 < (23402503432225021 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 23130252846287520 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS000G032082F02AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (272250585937500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (23402503432225021 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (23402503432225021 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 272250585937500 * (23402503432225021 : Int) = (272250585937500 : Int) * 1 * (23402503432225021 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS000G032082F02AtanMagnitude) = N3.frac (272250585937500) (23402503432225021) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS000G032082F02AtanReduced = N3.frac (272250585937500) (23402503432225021) := rfl
  have hInt14 : (23402503432225021 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (23402503432225021 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (272250585937500 : Int) * 23402503432225021 = (272250585937500 : Int) * 23402503432225021 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS000G032082F02AtanMagnitude) = q11EdgeS000G032082F02AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS000G032082F02AtanIndex_exact : atIdx q11EdgeS000G032082F02AtanReduced = q11EdgeS000G032082F02AtanIndex := by
  have hBridge1 : q11EdgeS000G032082F02AtanReduced = N3.frac (272250585937500) (23402503432225021) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (23402503432225021 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 23402503432225020 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (272250585937500 : Int) * 8 < (1 : Int) * 23402503432225021 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 21224498744725020 rfl
  have hBridge13 : q11EdgeS000G032082F02AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS000G032082F02AtanIndex]
theorem q11EdgeS000G032082F02AtanRatio_exact : (q11EdgeS000G032082F02AtanReduced - (q11EdgeS000G032082F02AtanIndex : Rat) / 4) / (1 + q11EdgeS000G032082F02AtanReduced * ((q11EdgeS000G032082F02AtanIndex : Rat) / 4)) = q11EdgeS000G032082F02AtanRatio := by
  have hBridge1 : q11EdgeS000G032082F02AtanReduced = N3.frac (272250585937500) (23402503432225021) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS000G032082F02AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS000G032082F02AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS000G032082F02AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS000G032082F02AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (23402503432225021 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (23402503432225021 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((272250585937500 : Int) * 1 - (0 : Int) * 23402503432225021) * (23402503432225021 : Int) = (272250585937500 : Int) * 23402503432225021 * 1 := rfl
  have hBridge16 : (q11EdgeS000G032082F02AtanReduced - ((q11EdgeS000G032082F02AtanIndex : Rat) / (4 : Rat))) = N3.frac (272250585937500) (23402503432225021) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (23402503432225021 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (272250585937500 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 23402503432225021 * 1 := rfl
  have hBridge22 : (q11EdgeS000G032082F02AtanReduced * ((q11EdgeS000G032082F02AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS000G032082F02AtanReduced * ((q11EdgeS000G032082F02AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (23402503432225021 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (23402503432225021 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (272250585937500 : Int) * 1 * (23402503432225021 : Int) = (272250585937500 : Int) * 23402503432225021 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS000G032082F02AtanReduced - ((q11EdgeS000G032082F02AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS000G032082F02AtanReduced * ((q11EdgeS000G032082F02AtanIndex : Rat) / (4 : Rat))))) = N3.frac (272250585937500) (23402503432225021) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS000G032082F02AtanRatio = N3.frac (272250585937500) (23402503432225021) := rfl
  have hInt35 : (23402503432225021 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (23402503432225021 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (272250585937500 : Int) * 23402503432225021 = (272250585937500 : Int) * 23402503432225021 := rfl
  have hBridge38 : ((q11EdgeS000G032082F02AtanReduced - ((q11EdgeS000G032082F02AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS000G032082F02AtanReduced * ((q11EdgeS000G032082F02AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS000G032082F02AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS000G032082F02AtanDown_exact : rdn q11EdgeS000G032082F02AtanRatio = q11EdgeS000G032082F02AtanDown := by
  have hBridge1 : q11EdgeS000G032082F02AtanRatio = N3.frac (272250585937500) (23402503432225021) := rfl
  have hInt2 : 0 < (23402503432225021 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (12791053990 : Int) * 23402503432225021 ≤ (272250585937500 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4359850560116210 rfl
  have hInt4 : (272250585937500 : Int) * 1099511627776 < ((12791053990 : Int)+1) * 23402503432225021 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 19042652872108810 rfl
  have hBridge5 : (rdn q11EdgeS000G032082F02AtanRatio) = N3.frac (12791053990) 1099511627776 := root129_rdn_cert (12791053990 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS000G032082F02AtanDown = N3.frac (6395526995) (549755813888) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (12791053990 : Int) * 549755813888 = (6395526995 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS000G032082F02AtanRatio) = q11EdgeS000G032082F02AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS000G032082F02AtanUp_exact : rup q11EdgeS000G032082F02AtanRatio = q11EdgeS000G032082F02AtanUp := by
  have hBridge1 : q11EdgeS000G032082F02AtanRatio = N3.frac (272250585937500) (23402503432225021) := rfl
  have hInt2 : 0 < (23402503432225021 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((12791053991 : Int)-1) * 23402503432225021 < (272250585937500 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4359850560116209 rfl
  have hInt4 : (272250585937500 : Int) * 1099511627776 ≤ (12791053991 : Int) * 23402503432225021 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 19042652872108811 rfl
  have hBridge5 : (rup q11EdgeS000G032082F02AtanRatio) = N3.frac (12791053991) 1099511627776 := root129_rup_cert (12791053991 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS000G032082F02AtanUp = N3.frac (12791053991) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (12791053991 : Int) * 1099511627776 = (12791053991 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS000G032082F02AtanRatio) = q11EdgeS000G032082F02AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS000G032082F02AtanH0 : Rat := ((158861722677816937580903550853789189016802081173295598703035915338920810850568131139660986733359474838233864880339022587 : Rat) / (63 * 2 ^ 390))
def q11EdgeS000G032082F02AtanH1 : Rat := ((175203459969798229153356089166629858060763216003728233701110207387733412491623400531548924917181 : Rat) / (63 * 2 ^ 312))
def q11EdgeS000G032082F02AtanH2 : Rat := ((1739071967358895299132327442495522288871861836829767077137136210191278967 : Rat) / (315 * 2 ^ 234))
def q11EdgeS000G032082F02AtanH3 : Rat := ((822008145864188512896448319084675818864794778349 : Rat) / (63 * 2 ^ 156))
def q11EdgeS000G032082F02AtanH4 : Rat := ((302197989004576024261069 : Rat) / (9 * 2 ^ 78))
def q11EdgeS000G032082F02AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS000G032082F02AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS000G032082F02AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS000G032082F02AtanP1 : Rat := ((40902765543773730025 : Rat) / (1 * 2 ^ 78))
def q11EdgeS000G032082F02AtanP2 : Rat := ((1673036229128923480461907715301586500625 : Rat) / (1 * 2 ^ 156))
def q11EdgeS000G032082F02AtanP3 : Rat := ((68431808626299662604710780314244465039106187370043243765625 : Rat) / (1 * 2 ^ 234))
def q11EdgeS000G032082F02AtanP4 : Rat := ((2799050223977927748179711788122755653850330586068325837848034061109233125390625 : Rat) / (1 * 2 ^ 312))
def q11EdgeS000G032082F02AtanP5 : Rat := ((114488895056616524690563393934945648718834751610117021554644083267255402380684753139073691416015625 : Rat) / (1 * 2 ^ 390))
def q11EdgeS000G032082F02AtanP6 : Rat := ((4682912431866500915911963406763672796047906518426123509777248934033117438089748093607756745752233100335765429931640625 : Rat) / (1 * 2 ^ 468))
theorem q11EdgeS000G032082F02AtanH6_exact : hsum (-q11EdgeS000G032082F02AtanDown ^ 2) 6 0 = q11EdgeS000G032082F02AtanH6 := by
  have hBridge1 : q11EdgeS000G032082F02AtanDown = N3.frac (6395526995) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (6395526995 : Int) * (6395526995 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (40902765543773730025 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS000G032082F02AtanDown * q11EdgeS000G032082F02AtanDown) = N3.frac (40902765543773730025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G032082F02AtanDown ^ 2) = (q11EdgeS000G032082F02AtanDown * q11EdgeS000G032082F02AtanDown) := pow_two q11EdgeS000G032082F02AtanDown
  have hBridge8 : (q11EdgeS000G032082F02AtanDown ^ 2) = N3.frac (40902765543773730025) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G032082F02AtanDown ^ 2)) = N3.frac (-40902765543773730025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (40902765543773730025) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G032082F02AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS000G032082F02AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS000G032082F02AtanH5_exact : hsum (-q11EdgeS000G032082F02AtanDown ^ 2) 5 1 = q11EdgeS000G032082F02AtanH5 := by
  have hBridge1 : q11EdgeS000G032082F02AtanDown = N3.frac (6395526995) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (6395526995 : Int) * (6395526995 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (40902765543773730025 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS000G032082F02AtanDown * q11EdgeS000G032082F02AtanDown) = N3.frac (40902765543773730025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G032082F02AtanDown ^ 2) = (q11EdgeS000G032082F02AtanDown * q11EdgeS000G032082F02AtanDown) := pow_two q11EdgeS000G032082F02AtanDown
  have hBridge8 : (q11EdgeS000G032082F02AtanDown ^ 2) = N3.frac (40902765543773730025) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G032082F02AtanDown ^ 2)) = N3.frac (-40902765543773730025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (40902765543773730025) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G032082F02AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G032082F02AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-40902765543773730025 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS000G032082F02AtanDown ^ 2)) * q11EdgeS000G032082F02AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS000G032082F02AtanDown ^ 2)) * q11EdgeS000G032082F02AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS000G032082F02AtanDown ^ 2)) * q11EdgeS000G032082F02AtanH6)) = q11EdgeS000G032082F02AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G032082F02AtanDown ^ 2) 5 0 q11EdgeS000G032082F02AtanH6 q11EdgeS000G032082F02AtanH5 q11EdgeS000G032082F02AtanH6_exact hBridge33
private theorem root158SharedFracBridge_06f3001c4a2cfee1 : q11EdgeS000G032082F02AtanH4 = N3.frac (302197989004576024261069) (((9 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS000G032082F02AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G032082F02AtanH4_exact : hsum (-q11EdgeS000G032082F02AtanDown ^ 2) 4 2 = q11EdgeS000G032082F02AtanH4 := by
  have hBridge1 : q11EdgeS000G032082F02AtanDown = N3.frac (6395526995) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (6395526995 : Int) * (6395526995 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (40902765543773730025 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS000G032082F02AtanDown * q11EdgeS000G032082F02AtanDown) = N3.frac (40902765543773730025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G032082F02AtanDown ^ 2) = (q11EdgeS000G032082F02AtanDown * q11EdgeS000G032082F02AtanDown) := pow_two q11EdgeS000G032082F02AtanDown
  have hBridge8 : (q11EdgeS000G032082F02AtanDown ^ 2) = N3.frac (40902765543773730025) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G032082F02AtanDown ^ 2)) = N3.frac (-40902765543773730025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (40902765543773730025) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G032082F02AtanH4 = N3.frac (302197989004576024261069) (((9 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_06f3001c4a2cfee1
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G032082F02AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt23 : (-40902765543773730025 : Int) * (1 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (-3718433231252157275 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS000G032082F02AtanDown ^ 2)) * q11EdgeS000G032082F02AtanH5) = N3.frac (-3718433231252157275) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt27 : (((9 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt28 : ((1 : Int) * ((1 * 2 ^ 78 : Nat) : Int) + (-3718433231252157275 : Int) * 9) * (((9 * 2 ^ 78 : Nat) : Int) : Int) = (302197989004576024261069 : Int) * 9 * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS000G032082F02AtanDown ^ 2)) * q11EdgeS000G032082F02AtanH5)) = N3.frac (302197989004576024261069) (((9 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((9 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt31 : (((9 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt32 : (302197989004576024261069 : Int) * ((9 * 2 ^ 78 : Nat) : Int) = (302197989004576024261069 : Int) * ((9 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS000G032082F02AtanDown ^ 2)) * q11EdgeS000G032082F02AtanH5)) = q11EdgeS000G032082F02AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G032082F02AtanDown ^ 2) 4 1 q11EdgeS000G032082F02AtanH5 q11EdgeS000G032082F02AtanH4 q11EdgeS000G032082F02AtanH5_exact hBridge33
private theorem root158SharedFracBridge_1303172a5f7999a6 : q11EdgeS000G032082F02AtanH3 = N3.frac (822008145864188512896448319084675818864794778349) (((63 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS000G032082F02AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G032082F02AtanH3_exact : hsum (-q11EdgeS000G032082F02AtanDown ^ 2) 3 3 = q11EdgeS000G032082F02AtanH3 := by
  have hBridge1 : q11EdgeS000G032082F02AtanDown = N3.frac (6395526995) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (6395526995 : Int) * (6395526995 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (40902765543773730025 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS000G032082F02AtanDown * q11EdgeS000G032082F02AtanDown) = N3.frac (40902765543773730025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G032082F02AtanDown ^ 2) = (q11EdgeS000G032082F02AtanDown * q11EdgeS000G032082F02AtanDown) := pow_two q11EdgeS000G032082F02AtanDown
  have hBridge8 : (q11EdgeS000G032082F02AtanDown ^ 2) = N3.frac (40902765543773730025) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G032082F02AtanDown ^ 2)) = N3.frac (-40902765543773730025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (40902765543773730025) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G032082F02AtanH3 = N3.frac (822008145864188512896448319084675818864794778349) (((63 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_1303172a5f7999a6
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G032082F02AtanH4 = N3.frac (302197989004576024261069) (((9 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_06f3001c4a2cfee1
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((9 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt22 : (((9 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt23 : (-40902765543773730025 : Int) * (302197989004576024261069 : Int) * (((9 * 2 ^ 156 : Nat) : Int) : Int) = (-12360733492054084732057045461911384523896725 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((9 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G032082F02AtanDown ^ 2)) * q11EdgeS000G032082F02AtanH4) = N3.frac (-12360733492054084732057045461911384523896725) (((9 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((9 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt27 : (((63 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt28 : ((1 : Int) * ((9 * 2 ^ 156 : Nat) : Int) + (-12360733492054084732057045461911384523896725 : Int) * 7) * (((63 * 2 ^ 156 : Nat) : Int) : Int) = (822008145864188512896448319084675818864794778349 : Int) * 7 * ((9 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS000G032082F02AtanDown ^ 2)) * q11EdgeS000G032082F02AtanH4)) = N3.frac (822008145864188512896448319084675818864794778349) (((63 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((63 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt31 : (((63 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt32 : (822008145864188512896448319084675818864794778349 : Int) * ((63 * 2 ^ 156 : Nat) : Int) = (822008145864188512896448319084675818864794778349 : Int) * ((63 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS000G032082F02AtanDown ^ 2)) * q11EdgeS000G032082F02AtanH4)) = q11EdgeS000G032082F02AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G032082F02AtanDown ^ 2) 3 2 q11EdgeS000G032082F02AtanH4 q11EdgeS000G032082F02AtanH3 q11EdgeS000G032082F02AtanH4_exact hBridge33
private theorem root158SharedFracBridge_8e112ad476dcdfa5 : q11EdgeS000G032082F02AtanH2 = N3.frac (1739071967358895299132327442495522288871861836829767077137136210191278967) (((315 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS000G032082F02AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G032082F02AtanH2_exact : hsum (-q11EdgeS000G032082F02AtanDown ^ 2) 2 4 = q11EdgeS000G032082F02AtanH2 := by
  have hBridge1 : q11EdgeS000G032082F02AtanDown = N3.frac (6395526995) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (6395526995 : Int) * (6395526995 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (40902765543773730025 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS000G032082F02AtanDown * q11EdgeS000G032082F02AtanDown) = N3.frac (40902765543773730025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G032082F02AtanDown ^ 2) = (q11EdgeS000G032082F02AtanDown * q11EdgeS000G032082F02AtanDown) := pow_two q11EdgeS000G032082F02AtanDown
  have hBridge8 : (q11EdgeS000G032082F02AtanDown ^ 2) = N3.frac (40902765543773730025) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G032082F02AtanDown ^ 2)) = N3.frac (-40902765543773730025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (40902765543773730025) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G032082F02AtanH2 = N3.frac (1739071967358895299132327442495522288871861836829767077137136210191278967) (((315 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_8e112ad476dcdfa5
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G032082F02AtanH3 = N3.frac (822008145864188512896448319084675818864794778349) (((63 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_1303172a5f7999a6
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((63 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt22 : (((63 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt23 : (-40902765543773730025 : Int) * (822008145864188512896448319084675818864794778349 : Int) * (((63 * 2 ^ 234 : Nat) : Int) : Int) = (-33622406465355060246206959657625029163524831434066952763978841228725 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((63 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G032082F02AtanDown ^ 2)) * q11EdgeS000G032082F02AtanH3) = N3.frac (-33622406465355060246206959657625029163524831434066952763978841228725) (((63 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((63 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt27 : (((315 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt28 : ((1 : Int) * ((63 * 2 ^ 234 : Nat) : Int) + (-33622406465355060246206959657625029163524831434066952763978841228725 : Int) * 5) * (((315 * 2 ^ 234 : Nat) : Int) : Int) = (1739071967358895299132327442495522288871861836829767077137136210191278967 : Int) * 5 * ((63 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS000G032082F02AtanDown ^ 2)) * q11EdgeS000G032082F02AtanH3)) = N3.frac (1739071967358895299132327442495522288871861836829767077137136210191278967) (((315 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((315 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt31 : (((315 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt32 : (1739071967358895299132327442495522288871861836829767077137136210191278967 : Int) * ((315 * 2 ^ 234 : Nat) : Int) = (1739071967358895299132327442495522288871861836829767077137136210191278967 : Int) * ((315 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS000G032082F02AtanDown ^ 2)) * q11EdgeS000G032082F02AtanH3)) = q11EdgeS000G032082F02AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G032082F02AtanDown ^ 2) 2 3 q11EdgeS000G032082F02AtanH3 q11EdgeS000G032082F02AtanH2 q11EdgeS000G032082F02AtanH3_exact hBridge33
private theorem root158SharedFracBridge_6e44753a1eed8355 : q11EdgeS000G032082F02AtanH1 = N3.frac (175203459969798229153356089166629858060763216003728233701110207387733412491623400531548924917181) (((63 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS000G032082F02AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G032082F02AtanH1_exact : hsum (-q11EdgeS000G032082F02AtanDown ^ 2) 1 5 = q11EdgeS000G032082F02AtanH1 := by
  have hBridge1 : q11EdgeS000G032082F02AtanDown = N3.frac (6395526995) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (6395526995 : Int) * (6395526995 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (40902765543773730025 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS000G032082F02AtanDown * q11EdgeS000G032082F02AtanDown) = N3.frac (40902765543773730025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G032082F02AtanDown ^ 2) = (q11EdgeS000G032082F02AtanDown * q11EdgeS000G032082F02AtanDown) := pow_two q11EdgeS000G032082F02AtanDown
  have hBridge8 : (q11EdgeS000G032082F02AtanDown ^ 2) = N3.frac (40902765543773730025) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G032082F02AtanDown ^ 2)) = N3.frac (-40902765543773730025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (40902765543773730025) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G032082F02AtanH1 = N3.frac (175203459969798229153356089166629858060763216003728233701110207387733412491623400531548924917181) (((63 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_6e44753a1eed8355
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G032082F02AtanH2 = N3.frac (1739071967358895299132327442495522288871861836829767077137136210191278967) (((315 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_8e112ad476dcdfa5
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((315 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt22 : (((63 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt23 : (-40902765543773730025 : Int) * (1739071967358895299132327442495522288871861836829767077137136210191278967 : Int) * (((63 * 2 ^ 312 : Nat) : Int) : Int) = (-14226570588926043110535167591213840239889345840938833608049503933049388819769587522183776835 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((315 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G032082F02AtanDown ^ 2)) * q11EdgeS000G032082F02AtanH2) = N3.frac (-14226570588926043110535167591213840239889345840938833608049503933049388819769587522183776835) (((63 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((63 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt27 : (((63 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt28 : ((1 : Int) * ((63 * 2 ^ 312 : Nat) : Int) + (-14226570588926043110535167591213840239889345840938833608049503933049388819769587522183776835 : Int) * 3) * (((63 * 2 ^ 312 : Nat) : Int) : Int) = (175203459969798229153356089166629858060763216003728233701110207387733412491623400531548924917181 : Int) * 3 * ((63 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS000G032082F02AtanDown ^ 2)) * q11EdgeS000G032082F02AtanH2)) = N3.frac (175203459969798229153356089166629858060763216003728233701110207387733412491623400531548924917181) (((63 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((63 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt31 : (((63 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt32 : (175203459969798229153356089166629858060763216003728233701110207387733412491623400531548924917181 : Int) * ((63 * 2 ^ 312 : Nat) : Int) = (175203459969798229153356089166629858060763216003728233701110207387733412491623400531548924917181 : Int) * ((63 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS000G032082F02AtanDown ^ 2)) * q11EdgeS000G032082F02AtanH2)) = q11EdgeS000G032082F02AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G032082F02AtanDown ^ 2) 1 4 q11EdgeS000G032082F02AtanH2 q11EdgeS000G032082F02AtanH1 q11EdgeS000G032082F02AtanH2_exact hBridge33
private theorem root158SharedFracBridge_6ac5ce24ca44b314 : q11EdgeS000G032082F02AtanH0 = N3.frac (158861722677816937580903550853789189016802081173295598703035915338920810850568131139660986733359474838233864880339022587) (((63 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS000G032082F02AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G032082F02AtanH0_exact : hsum (-q11EdgeS000G032082F02AtanDown ^ 2) 0 6 = q11EdgeS000G032082F02AtanH0 := by
  have hBridge1 : q11EdgeS000G032082F02AtanDown = N3.frac (6395526995) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (6395526995 : Int) * (6395526995 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (40902765543773730025 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS000G032082F02AtanDown * q11EdgeS000G032082F02AtanDown) = N3.frac (40902765543773730025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G032082F02AtanDown ^ 2) = (q11EdgeS000G032082F02AtanDown * q11EdgeS000G032082F02AtanDown) := pow_two q11EdgeS000G032082F02AtanDown
  have hBridge8 : (q11EdgeS000G032082F02AtanDown ^ 2) = N3.frac (40902765543773730025) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G032082F02AtanDown ^ 2)) = N3.frac (-40902765543773730025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (40902765543773730025) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G032082F02AtanH0 = N3.frac (158861722677816937580903550853789189016802081173295598703035915338920810850568131139660986733359474838233864880339022587) (((63 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_6ac5ce24ca44b314
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G032082F02AtanH1 = N3.frac (175203459969798229153356089166629858060763216003728233701110207387733412491623400531548924917181) (((63 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_6e44753a1eed8355
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((63 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt22 : (((63 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt23 : (-40902765543773730025 : Int) * (175203459969798229153356089166629858060763216003728233701110207387733412491623400531548924917181 : Int) * (((63 * 2 ^ 390 : Nat) : Int) : Int) = (-7166306045602603005538829989861845279427565221082262131603666997939332108622045561334806336505025498459176578059525 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((63 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G032082F02AtanDown ^ 2)) * q11EdgeS000G032082F02AtanH1) = N3.frac (-7166306045602603005538829989861845279427565221082262131603666997939332108622045561334806336505025498459176578059525) (((63 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((63 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt27 : (((63 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt28 : ((1 : Int) * ((63 * 2 ^ 390 : Nat) : Int) + (-7166306045602603005538829989861845279427565221082262131603666997939332108622045561334806336505025498459176578059525 : Int) * 1) * (((63 * 2 ^ 390 : Nat) : Int) : Int) = (158861722677816937580903550853789189016802081173295598703035915338920810850568131139660986733359474838233864880339022587 : Int) * 1 * ((63 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS000G032082F02AtanDown ^ 2)) * q11EdgeS000G032082F02AtanH1)) = N3.frac (158861722677816937580903550853789189016802081173295598703035915338920810850568131139660986733359474838233864880339022587) (((63 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((63 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt31 : (((63 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt32 : (158861722677816937580903550853789189016802081173295598703035915338920810850568131139660986733359474838233864880339022587 : Int) * ((63 * 2 ^ 390 : Nat) : Int) = (158861722677816937580903550853789189016802081173295598703035915338920810850568131139660986733359474838233864880339022587 : Int) * ((63 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS000G032082F02AtanDown ^ 2)) * q11EdgeS000G032082F02AtanH1)) = q11EdgeS000G032082F02AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G032082F02AtanDown ^ 2) 0 5 q11EdgeS000G032082F02AtanH1 q11EdgeS000G032082F02AtanH0 q11EdgeS000G032082F02AtanH1_exact hBridge33
theorem q11EdgeS000G032082F02AtanP0_exact : (q11EdgeS000G032082F02AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS000G032082F02AtanP0 := by
  have hBridge1 : q11EdgeS000G032082F02AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS000G032082F02AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_fd99a3ed893ed6b1 : q11EdgeS000G032082F02AtanP1 = N3.frac (40902765543773730025) (((1 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS000G032082F02AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G032082F02AtanP1_exact : (q11EdgeS000G032082F02AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS000G032082F02AtanP1 := by
  have hBridge1 : q11EdgeS000G032082F02AtanP1 = N3.frac (40902765543773730025) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_fd99a3ed893ed6b1
  have hBridge2 : q11EdgeS000G032082F02AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS000G032082F02AtanDown = N3.frac (6395526995) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (6395526995 : Int) * (6395526995 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (40902765543773730025 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS000G032082F02AtanDown * q11EdgeS000G032082F02AtanDown) = N3.frac (40902765543773730025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G032082F02AtanDown ^ 2) = (q11EdgeS000G032082F02AtanDown * q11EdgeS000G032082F02AtanDown) := pow_two q11EdgeS000G032082F02AtanDown
  have hBridge10 : (q11EdgeS000G032082F02AtanDown ^ 2) = N3.frac (40902765543773730025) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (40902765543773730025 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (40902765543773730025 : Int) * 1 * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G032082F02AtanP0 * (q11EdgeS000G032082F02AtanDown ^ 2)) = N3.frac (40902765543773730025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (40902765543773730025 : Int) * ((1 * 2 ^ 78 : Nat) : Int) = (40902765543773730025 : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G032082F02AtanP0 * (q11EdgeS000G032082F02AtanDown ^ 2)) = q11EdgeS000G032082F02AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G032082F02AtanDown ^ 2) 0 q11EdgeS000G032082F02AtanP0 q11EdgeS000G032082F02AtanP1 q11EdgeS000G032082F02AtanP0_exact hBridge19
private theorem root158SharedFracBridge_9586550827c37129 : q11EdgeS000G032082F02AtanP2 = N3.frac (1673036229128923480461907715301586500625) (((1 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS000G032082F02AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G032082F02AtanP2_exact : (q11EdgeS000G032082F02AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS000G032082F02AtanP2 := by
  have hBridge1 : q11EdgeS000G032082F02AtanP2 = N3.frac (1673036229128923480461907715301586500625) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_9586550827c37129
  have hBridge2 : q11EdgeS000G032082F02AtanP1 = N3.frac (40902765543773730025) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_fd99a3ed893ed6b1
  have hBridge3 : q11EdgeS000G032082F02AtanDown = N3.frac (6395526995) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (6395526995 : Int) * (6395526995 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (40902765543773730025 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS000G032082F02AtanDown * q11EdgeS000G032082F02AtanDown) = N3.frac (40902765543773730025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G032082F02AtanDown ^ 2) = (q11EdgeS000G032082F02AtanDown * q11EdgeS000G032082F02AtanDown) := pow_two q11EdgeS000G032082F02AtanDown
  have hBridge10 : (q11EdgeS000G032082F02AtanDown ^ 2) = N3.frac (40902765543773730025) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (40902765543773730025 : Int) * (40902765543773730025 : Int) * (((1 * 2 ^ 156 : Nat) : Int) : Int) = (1673036229128923480461907715301586500625 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G032082F02AtanP1 * (q11EdgeS000G032082F02AtanDown ^ 2)) = N3.frac (1673036229128923480461907715301586500625) (((1 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1673036229128923480461907715301586500625 : Int) * ((1 * 2 ^ 156 : Nat) : Int) = (1673036229128923480461907715301586500625 : Int) * ((1 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G032082F02AtanP1 * (q11EdgeS000G032082F02AtanDown ^ 2)) = q11EdgeS000G032082F02AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G032082F02AtanDown ^ 2) 1 q11EdgeS000G032082F02AtanP1 q11EdgeS000G032082F02AtanP2 q11EdgeS000G032082F02AtanP1_exact hBridge19
private theorem root158SharedFracBridge_685f372c89c1ea84 : q11EdgeS000G032082F02AtanP3 = N3.frac (68431808626299662604710780314244465039106187370043243765625) (((1 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS000G032082F02AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G032082F02AtanP3_exact : (q11EdgeS000G032082F02AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS000G032082F02AtanP3 := by
  have hBridge1 : q11EdgeS000G032082F02AtanP3 = N3.frac (68431808626299662604710780314244465039106187370043243765625) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_685f372c89c1ea84
  have hBridge2 : q11EdgeS000G032082F02AtanP2 = N3.frac (1673036229128923480461907715301586500625) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_9586550827c37129
  have hBridge3 : q11EdgeS000G032082F02AtanDown = N3.frac (6395526995) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (6395526995 : Int) * (6395526995 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (40902765543773730025 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS000G032082F02AtanDown * q11EdgeS000G032082F02AtanDown) = N3.frac (40902765543773730025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G032082F02AtanDown ^ 2) = (q11EdgeS000G032082F02AtanDown * q11EdgeS000G032082F02AtanDown) := pow_two q11EdgeS000G032082F02AtanDown
  have hBridge10 : (q11EdgeS000G032082F02AtanDown ^ 2) = N3.frac (40902765543773730025) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1673036229128923480461907715301586500625 : Int) * (40902765543773730025 : Int) * (((1 * 2 ^ 234 : Nat) : Int) : Int) = (68431808626299662604710780314244465039106187370043243765625 : Int) * ((1 * 2 ^ 156 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G032082F02AtanP2 * (q11EdgeS000G032082F02AtanDown ^ 2)) = N3.frac (68431808626299662604710780314244465039106187370043243765625) (((1 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (68431808626299662604710780314244465039106187370043243765625 : Int) * ((1 * 2 ^ 234 : Nat) : Int) = (68431808626299662604710780314244465039106187370043243765625 : Int) * ((1 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G032082F02AtanP2 * (q11EdgeS000G032082F02AtanDown ^ 2)) = q11EdgeS000G032082F02AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G032082F02AtanDown ^ 2) 2 q11EdgeS000G032082F02AtanP2 q11EdgeS000G032082F02AtanP3 q11EdgeS000G032082F02AtanP2_exact hBridge19
private theorem root158SharedFracBridge_d29f31d8320f59b4 : q11EdgeS000G032082F02AtanP4 = N3.frac (2799050223977927748179711788122755653850330586068325837848034061109233125390625) (((1 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS000G032082F02AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G032082F02AtanP4_exact : (q11EdgeS000G032082F02AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS000G032082F02AtanP4 := by
  have hBridge1 : q11EdgeS000G032082F02AtanP4 = N3.frac (2799050223977927748179711788122755653850330586068325837848034061109233125390625) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_d29f31d8320f59b4
  have hBridge2 : q11EdgeS000G032082F02AtanP3 = N3.frac (68431808626299662604710780314244465039106187370043243765625) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_685f372c89c1ea84
  have hBridge3 : q11EdgeS000G032082F02AtanDown = N3.frac (6395526995) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (6395526995 : Int) * (6395526995 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (40902765543773730025 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS000G032082F02AtanDown * q11EdgeS000G032082F02AtanDown) = N3.frac (40902765543773730025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G032082F02AtanDown ^ 2) = (q11EdgeS000G032082F02AtanDown * q11EdgeS000G032082F02AtanDown) := pow_two q11EdgeS000G032082F02AtanDown
  have hBridge10 : (q11EdgeS000G032082F02AtanDown ^ 2) = N3.frac (40902765543773730025) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (68431808626299662604710780314244465039106187370043243765625 : Int) * (40902765543773730025 : Int) * (((1 * 2 ^ 312 : Nat) : Int) : Int) = (2799050223977927748179711788122755653850330586068325837848034061109233125390625 : Int) * ((1 * 2 ^ 234 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G032082F02AtanP3 * (q11EdgeS000G032082F02AtanDown ^ 2)) = N3.frac (2799050223977927748179711788122755653850330586068325837848034061109233125390625) (((1 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (2799050223977927748179711788122755653850330586068325837848034061109233125390625 : Int) * ((1 * 2 ^ 312 : Nat) : Int) = (2799050223977927748179711788122755653850330586068325837848034061109233125390625 : Int) * ((1 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G032082F02AtanP3 * (q11EdgeS000G032082F02AtanDown ^ 2)) = q11EdgeS000G032082F02AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G032082F02AtanDown ^ 2) 3 q11EdgeS000G032082F02AtanP3 q11EdgeS000G032082F02AtanP4 q11EdgeS000G032082F02AtanP3_exact hBridge19
private theorem root158SharedFracBridge_b533df0529f13435 : q11EdgeS000G032082F02AtanP5 = N3.frac (114488895056616524690563393934945648718834751610117021554644083267255402380684753139073691416015625) (((1 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS000G032082F02AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G032082F02AtanP5_exact : (q11EdgeS000G032082F02AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS000G032082F02AtanP5 := by
  have hBridge1 : q11EdgeS000G032082F02AtanP5 = N3.frac (114488895056616524690563393934945648718834751610117021554644083267255402380684753139073691416015625) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_b533df0529f13435
  have hBridge2 : q11EdgeS000G032082F02AtanP4 = N3.frac (2799050223977927748179711788122755653850330586068325837848034061109233125390625) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_d29f31d8320f59b4
  have hBridge3 : q11EdgeS000G032082F02AtanDown = N3.frac (6395526995) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (6395526995 : Int) * (6395526995 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (40902765543773730025 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS000G032082F02AtanDown * q11EdgeS000G032082F02AtanDown) = N3.frac (40902765543773730025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G032082F02AtanDown ^ 2) = (q11EdgeS000G032082F02AtanDown * q11EdgeS000G032082F02AtanDown) := pow_two q11EdgeS000G032082F02AtanDown
  have hBridge10 : (q11EdgeS000G032082F02AtanDown ^ 2) = N3.frac (40902765543773730025) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (2799050223977927748179711788122755653850330586068325837848034061109233125390625 : Int) * (40902765543773730025 : Int) * (((1 * 2 ^ 390 : Nat) : Int) : Int) = (114488895056616524690563393934945648718834751610117021554644083267255402380684753139073691416015625 : Int) * ((1 * 2 ^ 312 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G032082F02AtanP4 * (q11EdgeS000G032082F02AtanDown ^ 2)) = N3.frac (114488895056616524690563393934945648718834751610117021554644083267255402380684753139073691416015625) (((1 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (114488895056616524690563393934945648718834751610117021554644083267255402380684753139073691416015625 : Int) * ((1 * 2 ^ 390 : Nat) : Int) = (114488895056616524690563393934945648718834751610117021554644083267255402380684753139073691416015625 : Int) * ((1 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G032082F02AtanP4 * (q11EdgeS000G032082F02AtanDown ^ 2)) = q11EdgeS000G032082F02AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G032082F02AtanDown ^ 2) 4 q11EdgeS000G032082F02AtanP4 q11EdgeS000G032082F02AtanP5 q11EdgeS000G032082F02AtanP4_exact hBridge19
private theorem root158SharedFracBridge_2b3de17b31237bfd : q11EdgeS000G032082F02AtanP6 = N3.frac (4682912431866500915911963406763672796047906518426123509777248934033117438089748093607756745752233100335765429931640625) (((1 * 2 ^ 468 : Nat) : Int)) := by simp only [q11EdgeS000G032082F02AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G032082F02AtanP6_exact : (q11EdgeS000G032082F02AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS000G032082F02AtanP6 := by
  have hBridge1 : q11EdgeS000G032082F02AtanP6 = N3.frac (4682912431866500915911963406763672796047906518426123509777248934033117438089748093607756745752233100335765429931640625) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_2b3de17b31237bfd
  have hBridge2 : q11EdgeS000G032082F02AtanP5 = N3.frac (114488895056616524690563393934945648718834751610117021554644083267255402380684753139073691416015625) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_b533df0529f13435
  have hBridge3 : q11EdgeS000G032082F02AtanDown = N3.frac (6395526995) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (6395526995 : Int) * (6395526995 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (40902765543773730025 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS000G032082F02AtanDown * q11EdgeS000G032082F02AtanDown) = N3.frac (40902765543773730025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G032082F02AtanDown ^ 2) = (q11EdgeS000G032082F02AtanDown * q11EdgeS000G032082F02AtanDown) := pow_two q11EdgeS000G032082F02AtanDown
  have hBridge10 : (q11EdgeS000G032082F02AtanDown ^ 2) = N3.frac (40902765543773730025) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (114488895056616524690563393934945648718834751610117021554644083267255402380684753139073691416015625 : Int) * (40902765543773730025 : Int) * (((1 * 2 ^ 468 : Nat) : Int) : Int) = (4682912431866500915911963406763672796047906518426123509777248934033117438089748093607756745752233100335765429931640625 : Int) * ((1 * 2 ^ 390 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G032082F02AtanP5 * (q11EdgeS000G032082F02AtanDown ^ 2)) = N3.frac (4682912431866500915911963406763672796047906518426123509777248934033117438089748093607756745752233100335765429931640625) (((1 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (4682912431866500915911963406763672796047906518426123509777248934033117438089748093607756745752233100335765429931640625 : Int) * ((1 * 2 ^ 468 : Nat) : Int) = (4682912431866500915911963406763672796047906518426123509777248934033117438089748093607756745752233100335765429931640625 : Int) * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G032082F02AtanP5 * (q11EdgeS000G032082F02AtanDown ^ 2)) = q11EdgeS000G032082F02AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G032082F02AtanDown ^ 2) 5 q11EdgeS000G032082F02AtanP5 q11EdgeS000G032082F02AtanP6 q11EdgeS000G032082F02AtanP5_exact hBridge19
def q11EdgeS000G032082F02AtanSeries : QI := ⟨((307068498837987875921224139048493650797016021365605358106229617880331848276093688596590811205743212850778490186322118953268042923931488976741167846218735 : Rat) / (63 * 2 ^ 507)), ((307068498861995463649484623492368672669293634108387035909749519416841452449077756914440856012960317060932391438178031585691911927355971648606663692690449 : Rat) / (63 * 2 ^ 507))⟩
def q11EdgeS000G032082F02AtanShifted : QI := ⟨((307068498837987875921224139048493650797016021365605358106229617880331848276093688596590811205743212850778490186322118953268042923931488976741167846218735 : Rat) / (63 * 2 ^ 507)), ((307068498861995463649484623492368672669293634108387035909749519416841452449077756914440856012960317060932391438178031585691911927355971648606663692690449 : Rat) / (63 * 2 ^ 507))⟩
def q11EdgeS000G032082F02AtanPositive : QI := ⟨((3925003830135199982150420387357520580146513325810648413094059133430682138143596451651992051052092063104106619961472447036706308052809596880978012564112717617629884474047 : Rat) / (6008148193359375 * 2 ^ 507)), ((3925003830137489524144538466901039358191329287774194257708173409251697112402491407885921318885635228526836813230671472023807635959174772579731096330134619038977522244929 : Rat) / (6008148193359375 * 2 ^ 507))⟩
def q11EdgeS000G032082F02AtanValue : QI := ⟨((857159174585 : Rat) / 549755813888), ((428579587293 : Rat) / 274877906944)⟩
private theorem root158SharedFracBridge_b28da58d1e066fd3 : q11EdgeS000G032082F02AtanSeries.lo = N3.frac (307068498837987875921224139048493650797016021365605358106229617880331848276093688596590811205743212850778490186322118953268042923931488976741167846218735) (((63 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS000G032082F02AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_f7a8476feeba783d : q11EdgeS000G032082F02AtanSeries.hi = N3.frac (307068498861995463649484623492368672669293634108387035909749519416841452449077756914440856012960317060932391438178031585691911927355971648606663692690449) (((63 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS000G032082F02AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G032082F02AtanSeries_exact : atser q11EdgeS000G032082F02AtanRatio = q11EdgeS000G032082F02AtanSeries := by
  refine q11Atser082_exact q11EdgeS000G032082F02AtanRatio q11EdgeS000G032082F02AtanDown q11EdgeS000G032082F02AtanUp q11EdgeS000G032082F02AtanH0 q11EdgeS000G032082F02AtanP6 q11EdgeS000G032082F02AtanSeries
    q11EdgeS000G032082F02AtanDown_exact q11EdgeS000G032082F02AtanUp_exact q11EdgeS000G032082F02AtanH0_exact q11EdgeS000G032082F02AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G032082F02AtanDown = N3.frac (6395526995) (549755813888) := rfl
  have hBridge5 : q11EdgeS000G032082F02AtanUp = N3.frac (12791053991) (1099511627776) := rfl
  have hBridge6 : q11EdgeS000G032082F02AtanH0 = N3.frac (158861722677816937580903550853789189016802081173295598703035915338920810850568131139660986733359474838233864880339022587) (((63 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_6ac5ce24ca44b314
  have hBridge7 : q11EdgeS000G032082F02AtanP6 = N3.frac (4682912431866500915911963406763672796047906518426123509777248934033117438089748093607756745752233100335765429931640625) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_2b3de17b31237bfd
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (549755813888 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 549755813887 rfl
  have hInt10 : (0 : Int) * 549755813888 ≤ (6395526995 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6395526995 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS000G032082F02AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((63 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt14 : (((63 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt15 : (6395526995 : Int) * (158861722677816937580903550853789189016802081173295598703035915338920810850568131139660986733359474838233864880339022587 : Int) * (((63 * 2 ^ 429 : Nat) : Int) : Int) = (1016004435858181911966898655976764056396115218715993274619953185004602619962097393790401955801537388366947940965390663707073236065 : Int) * 549755813888 * ((63 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS000G032082F02AtanDown * q11EdgeS000G032082F02AtanH0) = N3.frac (1016004435858181911966898655976764056396115218715993274619953185004602619962097393790401955801537388366947940965390663707073236065) (((63 * 2 ^ 429 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (6395526995 : Int) * (4682912431866500915911963406763672796047906518426123509777248934033117438089748093607756745752233100335765429931640625 : Int) * (((1 * 2 ^ 507 : Nat) : Int) : Int) = (29949692873223304843907187011409234952471515451830737819984541994443776799308225165418195208851758374729931371115588621826171875 : Int) * 549755813888 * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS000G032082F02AtanDown * q11EdgeS000G032082F02AtanP6) = N3.frac (29949692873223304843907187011409234952471515451830737819984541994443776799308225165418195208851758374729931371115588621826171875) (((1 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (29949692873223304843907187011409234952471515451830737819984541994443776799308225165418195208851758374729931371115588621826171875 : Int) * 1 * (((1 * 2 ^ 507 : Nat) : Int) : Int) = (2303822528709484987992860539339171919420885803986979832306503230341828984562171166570630400680904490363840874701199124755859375 : Int) * ((1 * 2 ^ 507 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS000G032082F02AtanDown * q11EdgeS000G032082F02AtanP6) / (13 : Rat)) = N3.frac (2303822528709484987992860539339171919420885803986979832306503230341828984562171166570630400680904490363840874701199124755859375) (((1 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((63 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt30 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt31 : (((63 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt32 : ((1016004435858181911966898655976764056396115218715993274619953185004602619962097393790401955801537388366947940965390663707073236065 : Int) * ((1 * 2 ^ 507 : Nat) : Int) - (2303822528709484987992860539339171919420885803986979832306503230341828984562171166570630400680904490363840874701199124755859375 : Int) * ((63 * 2 ^ 429 : Nat) : Int)) * (((63 * 2 ^ 507 : Nat) : Int) : Int) = (307068498837987875921224139048493650797016021365605358106229617880331848276093688596590811205743212850778490186322118953268042923931488976741167846218735 : Int) * ((63 * 2 ^ 429 : Nat) : Int) * ((1 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS000G032082F02AtanDown * q11EdgeS000G032082F02AtanH0) - ((q11EdgeS000G032082F02AtanDown * q11EdgeS000G032082F02AtanP6) / (13 : Rat))) = N3.frac (307068498837987875921224139048493650797016021365605358106229617880331848276093688596590811205743212850778490186322118953268042923931488976741167846218735) (((63 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((63 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt35 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt36 : (((63 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt37 : ((1016004435858181911966898655976764056396115218715993274619953185004602619962097393790401955801537388366947940965390663707073236065 : Int) * ((1 * 2 ^ 507 : Nat) : Int) + (2303822528709484987992860539339171919420885803986979832306503230341828984562171166570630400680904490363840874701199124755859375 : Int) * ((63 * 2 ^ 429 : Nat) : Int)) * (((63 * 2 ^ 507 : Nat) : Int) : Int) = (307068498837987875921224429330132268192124508466033314841891464911943150635552559215997834276195267684345478085752604747233828767881701327830887084499985 : Int) * ((63 * 2 ^ 429 : Nat) : Int) * ((1 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS000G032082F02AtanDown * q11EdgeS000G032082F02AtanH0) + ((q11EdgeS000G032082F02AtanDown * q11EdgeS000G032082F02AtanP6) / (13 : Rat))) = N3.frac (307068498837987875921224429330132268192124508466033314841891464911943150635552559215997834276195267684345478085752604747233828767881701327830887084499985) (((63 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((12791053991 : Int) * 549755813888 - (6395526995 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := rfl
  have hBridge43 : (q11EdgeS000G032082F02AtanUp - q11EdgeS000G032082F02AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((63 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((63 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt47 : ((307068498837987875921224429330132268192124508466033314841891464911943150635552559215997834276195267684345478085752604747233828767881701327830887084499985 : Int) * 1099511627776 + (1 : Int) * ((63 * 2 ^ 507 : Nat) : Int)) * (((63 * 2 ^ 507 : Nat) : Int) : Int) = (307068498861995463649484623492368672669293634108387035909749519416841452449077756914440856012960317060932391438178031585691911927355971648606663692690449 : Int) * ((63 * 2 ^ 507 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS000G032082F02AtanDown * q11EdgeS000G032082F02AtanH0) + ((q11EdgeS000G032082F02AtanDown * q11EdgeS000G032082F02AtanP6) / (13 : Rat))) + (q11EdgeS000G032082F02AtanUp - q11EdgeS000G032082F02AtanDown)) = N3.frac (307068498861995463649484623492368672669293634108387035909749519416841452449077756914440856012960317060932391438178031585691911927355971648606663692690449) (((63 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS000G032082F02AtanSeries.lo = N3.frac (307068498837987875921224139048493650797016021365605358106229617880331848276093688596590811205743212850778490186322118953268042923931488976741167846218735) (((63 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_b28da58d1e066fd3
  have hBridge52 : q11EdgeS000G032082F02AtanSeries.hi = N3.frac (307068498861995463649484623492368672669293634108387035909749519416841452449077756914440856012960317060932391438178031585691911927355971648606663692690449) (((63 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_f7a8476feeba783d
  have hInt53 : (((63 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt54 : (((63 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt55 : (307068498837987875921224139048493650797016021365605358106229617880331848276093688596590811205743212850778490186322118953268042923931488976741167846218735 : Int) * ((63 * 2 ^ 507 : Nat) : Int) = (307068498837987875921224139048493650797016021365605358106229617880331848276093688596590811205743212850778490186322118953268042923931488976741167846218735 : Int) * ((63 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS000G032082F02AtanDown * q11EdgeS000G032082F02AtanH0) - ((q11EdgeS000G032082F02AtanDown * q11EdgeS000G032082F02AtanP6) / (13 : Rat))) = q11EdgeS000G032082F02AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((63 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt58 : (((63 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt59 : (307068498861995463649484623492368672669293634108387035909749519416841452449077756914440856012960317060932391438178031585691911927355971648606663692690449 : Int) * ((63 * 2 ^ 507 : Nat) : Int) = (307068498861995463649484623492368672669293634108387035909749519416841452449077756914440856012960317060932391438178031585691911927355971648606663692690449 : Int) * ((63 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS000G032082F02AtanDown * q11EdgeS000G032082F02AtanH0) + ((q11EdgeS000G032082F02AtanDown * q11EdgeS000G032082F02AtanP6) / (13 : Rat))) + (q11EdgeS000G032082F02AtanUp - q11EdgeS000G032082F02AtanDown)) = q11EdgeS000G032082F02AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_579ab0592513b336 : q11EdgeS000G032082F02AtanShifted.lo = N3.frac (307068498837987875921224139048493650797016021365605358106229617880331848276093688596590811205743212850778490186322118953268042923931488976741167846218735) (((63 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS000G032082F02AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_413a4ff248771087 : q11EdgeS000G032082F02AtanShifted.hi = N3.frac (307068498861995463649484623492368672669293634108387035909749519416841452449077756914440856012960317060932391438178031585691911927355971648606663692690449) (((63 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS000G032082F02AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G032082F02AtanShifted_exact : atanS q11EdgeS000G032082F02AtanReduced = q11EdgeS000G032082F02AtanShifted := by
  refine q11AtanS082_exact q11EdgeS000G032082F02AtanReduced q11EdgeS000G032082F02AtanRatio q11EdgeS000G032082F02AtanIndex q11EdgeS000G032082F02AtanSeries q11EdgeS000G032082F02AtanShifted
    q11EdgeS000G032082F02AtanIndex_exact q11EdgeS000G032082F02AtanRatio_exact q11EdgeS000G032082F02AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G032082F02AtanSeries.lo = N3.frac (307068498837987875921224139048493650797016021365605358106229617880331848276093688596590811205743212850778490186322118953268042923931488976741167846218735) (((63 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_b28da58d1e066fd3
  have hBridge5 : q11EdgeS000G032082F02AtanSeries.hi = N3.frac (307068498861995463649484623492368672669293634108387035909749519416841452449077756914440856012960317060932391438178031585691911927355971648606663692690449) (((63 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_f7a8476feeba783d
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((63 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt8 : (((63 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt9 : ((0 : Int) * ((63 * 2 ^ 507 : Nat) : Int) + (307068498837987875921224139048493650797016021365605358106229617880331848276093688596590811205743212850778490186322118953268042923931488976741167846218735 : Int) * 1) * (((63 * 2 ^ 507 : Nat) : Int) : Int) = (307068498837987875921224139048493650797016021365605358106229617880331848276093688596590811205743212850778490186322118953268042923931488976741167846218735 : Int) * 1 * ((63 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS000G032082F02AtanSeries.lo) = N3.frac (307068498837987875921224139048493650797016021365605358106229617880331848276093688596590811205743212850778490186322118953268042923931488976741167846218735) (((63 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((63 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt13 : (((63 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt14 : ((0 : Int) * ((63 * 2 ^ 507 : Nat) : Int) + (307068498861995463649484623492368672669293634108387035909749519416841452449077756914440856012960317060932391438178031585691911927355971648606663692690449 : Int) * 1) * (((63 * 2 ^ 507 : Nat) : Int) : Int) = (307068498861995463649484623492368672669293634108387035909749519416841452449077756914440856012960317060932391438178031585691911927355971648606663692690449 : Int) * 1 * ((63 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS000G032082F02AtanSeries.hi) = N3.frac (307068498861995463649484623492368672669293634108387035909749519416841452449077756914440856012960317060932391438178031585691911927355971648606663692690449) (((63 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS000G032082F02AtanShifted.lo = N3.frac (307068498837987875921224139048493650797016021365605358106229617880331848276093688596590811205743212850778490186322118953268042923931488976741167846218735) (((63 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_579ab0592513b336
  have hBridge17 : q11EdgeS000G032082F02AtanShifted.hi = N3.frac (307068498861995463649484623492368672669293634108387035909749519416841452449077756914440856012960317060932391438178031585691911927355971648606663692690449) (((63 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_413a4ff248771087
  have hInt18 : (((63 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt19 : (((63 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt20 : (307068498837987875921224139048493650797016021365605358106229617880331848276093688596590811205743212850778490186322118953268042923931488976741167846218735 : Int) * ((63 * 2 ^ 507 : Nat) : Int) = (307068498837987875921224139048493650797016021365605358106229617880331848276093688596590811205743212850778490186322118953268042923931488976741167846218735 : Int) * ((63 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS000G032082F02AtanSeries.lo) = q11EdgeS000G032082F02AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((63 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt23 : (((63 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt24 : (307068498861995463649484623492368672669293634108387035909749519416841452449077756914440856012960317060932391438178031585691911927355971648606663692690449 : Int) * ((63 * 2 ^ 507 : Nat) : Int) = (307068498861995463649484623492368672669293634108387035909749519416841452449077756914440856012960317060932391438178031585691911927355971648606663692690449 : Int) * ((63 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS000G032082F02AtanSeries.hi) = q11EdgeS000G032082F02AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS000G032082F02AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_c3010ff8f949c857 : q11EdgeS000G032082F02AtanPositive.lo = N3.frac (3925003830135199982150420387357520580146513325810648413094059133430682138143596451651992051052092063104106619961472447036706308052809596880978012564112717617629884474047) (((6008148193359375 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS000G032082F02AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_a1636afbfc0fe30f : q11EdgeS000G032082F02AtanPositive.hi = N3.frac (3925003830137489524144538466901039358191329287774194257708173409251697112402491407885921318885635228526836813230671472023807635959174772579731096330134619038977522244929) (((6008148193359375 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS000G032082F02AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G032082F02AtanPositive_exact : atanP q11EdgeS000G032082F02AtanMagnitude = q11EdgeS000G032082F02AtanPositive := by
  refine q11AtanP082_exact q11EdgeS000G032082F02AtanMagnitude q11EdgeS000G032082F02AtanReduced q11EdgeS000G032082F02AtanShifted q11EdgeS000G032082F02AtanPositive
    q11EdgeS000G032082F02AtanReduced_exact q11EdgeS000G032082F02AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G032082F02AtanMagnitude = N3.frac (23402503432225021) (272250585937500) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (272250585937500 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 272250585937499 rfl
  have hInt7 : (1 : Int) * 272250585937500 < (23402503432225021 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 23130252846287520 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS000G032082F02AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS000G032082F02AtanShifted.lo = N3.frac (307068498837987875921224139048493650797016021365605358106229617880331848276093688596590811205743212850778490186322118953268042923931488976741167846218735) (((63 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_579ab0592513b336
  have hBridge24 : q11EdgeS000G032082F02AtanShifted.hi = N3.frac (307068498861995463649484623492368672669293634108387035909749519416841452449077756914440856012960317060932391438178031585691911927355971648606663692690449) (((63 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_413a4ff248771087
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((63 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt32 : (((6008148193359375 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6008148193359375 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6008148193359374)
  have hInt33 : ((157079632679489661923 : Int) * ((63 * 2 ^ 507 : Nat) : Int) - (307068498861995463649484623492368672669293634108387035909749519416841452449077756914440856012960317060932391438178031585691911927355971648606663692690449 : Int) * 100000000000000000000) * (((6008148193359375 * 2 ^ 507 : Nat) : Int) : Int) = (3925003830135199982150420387357520580146513325810648413094059133430682138143596451651992051052092063104106619961472447036706308052809596880978012564112717617629884474047 : Int) * 100000000000000000000 * ((63 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS000G032082F02AtanShifted.hi) = N3.frac (3925003830135199982150420387357520580146513325810648413094059133430682138143596451651992051052092063104106619961472447036706308052809596880978012564112717617629884474047) (((6008148193359375 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((63 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt42 : (((6008148193359375 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6008148193359375 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6008148193359374)
  have hInt43 : ((314159265358979323847 : Int) * ((63 * 2 ^ 507 : Nat) : Int) - (307068498837987875921224139048493650797016021365605358106229617880331848276093688596590811205743212850778490186322118953268042923931488976741167846218735 : Int) * 200000000000000000000) * (((6008148193359375 * 2 ^ 507 : Nat) : Int) : Int) = (3925003830137489524144538466901039358191329287774194257708173409251697112402491407885921318885635228526836813230671472023807635959174772579731096330134619038977522244929 : Int) * 200000000000000000000 * ((63 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS000G032082F02AtanShifted.lo) = N3.frac (3925003830137489524144538466901039358191329287774194257708173409251697112402491407885921318885635228526836813230671472023807635959174772579731096330134619038977522244929) (((6008148193359375 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS000G032082F02AtanPositive.lo = N3.frac (3925003830135199982150420387357520580146513325810648413094059133430682138143596451651992051052092063104106619961472447036706308052809596880978012564112717617629884474047) (((6008148193359375 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_c3010ff8f949c857
  have hBridge46 : q11EdgeS000G032082F02AtanPositive.hi = N3.frac (3925003830137489524144538466901039358191329287774194257708173409251697112402491407885921318885635228526836813230671472023807635959174772579731096330134619038977522244929) (((6008148193359375 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_a1636afbfc0fe30f
  have hInt47 : (((6008148193359375 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6008148193359375 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6008148193359374)
  have hInt48 : (((6008148193359375 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6008148193359375 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6008148193359374)
  have hInt49 : (3925003830135199982150420387357520580146513325810648413094059133430682138143596451651992051052092063104106619961472447036706308052809596880978012564112717617629884474047 : Int) * ((6008148193359375 * 2 ^ 507 : Nat) : Int) = (3925003830135199982150420387357520580146513325810648413094059133430682138143596451651992051052092063104106619961472447036706308052809596880978012564112717617629884474047 : Int) * ((6008148193359375 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS000G032082F02AtanShifted.hi) = q11EdgeS000G032082F02AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((6008148193359375 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6008148193359375 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6008148193359374)
  have hInt52 : (((6008148193359375 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6008148193359375 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6008148193359374)
  have hInt53 : (3925003830137489524144538466901039358191329287774194257708173409251697112402491407885921318885635228526836813230671472023807635959174772579731096330134619038977522244929 : Int) * ((6008148193359375 * 2 ^ 507 : Nat) : Int) = (3925003830137489524144538466901039358191329287774194257708173409251697112402491407885921318885635228526836813230671472023807635959174772579731096330134619038977522244929 : Int) * ((6008148193359375 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS000G032082F02AtanShifted.lo) = q11EdgeS000G032082F02AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS000G032082F02AtanValue_exact : atanI q11EdgeS000G032082F02AtanArgument = q11EdgeS000G032082F02AtanValue := by
  refine q11AtanI082_exact q11EdgeS000G032082F02AtanArgument q11EdgeS000G032082F02AtanMagnitude q11EdgeS000G032082F02AtanPositive q11EdgeS000G032082F02AtanValue
    q11EdgeS000G032082F02AtanMagnitude_exact q11EdgeS000G032082F02AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G032082F02AtanArgument = N3.frac (23402503432225021) (272250585937500) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (272250585937500 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 272250585937499 rfl
  have hInt7 : (0 : Int) * 272250585937500 ≤ (23402503432225021 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 23402503432225021 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS000G032082F02AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS000G032082F02AtanPositive.lo = N3.frac (3925003830135199982150420387357520580146513325810648413094059133430682138143596451651992051052092063104106619961472447036706308052809596880978012564112717617629884474047) (((6008148193359375 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_c3010ff8f949c857
  have hBridge10 : q11EdgeS000G032082F02AtanPositive.hi = N3.frac (3925003830137489524144538466901039358191329287774194257708173409251697112402491407885921318885635228526836813230671472023807635959174772579731096330134619038977522244929) (((6008148193359375 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_a1636afbfc0fe30f
  have hInt11 : 0 < ((6008148193359375 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 6008148193359375 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6008148193359374)
  have hInt12 : (1714318349170 : Int) * ((6008148193359375 * 2 ^ 507 : Nat) : Int) ≤ (3925003830135199982150420387357520580146513325810648413094059133430682138143596451651992051052092063104106619961472447036706308052809596880978012564112717617629884474047 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 1416411470082395588371160486112829059387375732394353519563945045432564532841695235640647929952089207119380327652874814768865598547517464427174547815267033162246596329472 rfl
  have hInt13 : (3925003830135199982150420387357520580146513325810648413094059133430682138143596451651992051052092063104106619961472447036706308052809596880978012564112717617629884474047 : Int) * 1099511627776 < ((1714318349170 : Int)+1) * ((6008148193359375 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 1100966560892420547014959519992380249568293809850679216488879126809335237342563760424366911558310718423904109603427485934023649040260608843817850111132966837753403670527 rfl
  have hBridge14 : (rdn q11EdgeS000G032082F02AtanPositive.lo) = N3.frac (1714318349170) 1099511627776 := root129_rdn_cert (1714318349170 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((6008148193359375 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 6008148193359375 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6008148193359374)
  have hInt16 : ((1714318349172 : Int)-1) * ((6008148193359375 * 2 ^ 507 : Nat) : Int) < (3925003830137489524144538466901039358191329287774194257708173409251697112402491407885921318885635228526836813230671472023807635959174772579731096330134619038977522244929 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 1416411483921858109430419158885668767317298974614870775954734049058997338421284155682555915947403233056194817676450964244684794975980736234603301741416274197134551547903 rfl
  have hInt17 : (3925003830137489524144538466901039358191329287774194257708173409251697112402491407885921318885635228526836813230671472023807635959174772579731096330134619038977522244929 : Int) * 1099511627776 ≤ (1714318349172 : Int) * ((6008148193359375 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 1100966547052958025955700847219540541638370567630161960098090123182902431762974840382458925562996692487089619579851336458204452611797337036389096184983725802865448452096 rfl
  have hBridge18 : (rup q11EdgeS000G032082F02AtanPositive.hi) = N3.frac (1714318349172) 1099511627776 := root129_rup_cert (1714318349172 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS000G032082F02AtanValue.lo = N3.frac (857159174585) (549755813888) := rfl
  have hBridge20 : q11EdgeS000G032082F02AtanValue.hi = N3.frac (428579587293) (274877906944) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1714318349170 : Int) * 549755813888 = (857159174585 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS000G032082F02AtanPositive.lo) = q11EdgeS000G032082F02AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1714318349172 : Int) * 274877906944 = (428579587293 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS000G032082F02AtanPositive.hi) = q11EdgeS000G032082F02AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS000G032082F02 : EV := ⟨⟨((3281161512415 : Rat) / 1099511627776), ((820290378131 : Rat) / 274877906944)⟩, ⟨((3497072325847 : Rat) / 2199023255552), ((3497072325891 : Rat) / 2199023255552)⟩, ⟨((857159174585 : Rat) / 549755813888), ((428579587293 : Rat) / 274877906944)⟩⟩
theorem q11EdgeS000G032082F02AtU_exact : edge q11EdgeS000G032082F02U q11EdgeS000G032082Y = q11EdgeS000G032082F02 := by
  refine q11Edge082_exact q11EdgeS000G032082F02U q11EdgeS000G032082Y q11EdgeS000G032082F02LogArgument q11EdgeS000G032082F02AtanArgument q11EdgeS000G032082F02LogValue q11EdgeS000G032082F02AtanValue q11EdgeS000G032082F02
    q11EdgeS000G032082F02LogArgument_exact q11EdgeS000G032082F02AtanArgument_exact q11EdgeS000G032082F02LogValue_exact q11EdgeS000G032082F02AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G032082F02U = N3.frac (23402503432225021) (4771335707551250) := rfl
  have hBridge5 : q11EdgeS000G032082Y = N3.frac (217800468750) (3817068566041) := rfl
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
  have hInt17 : 0 < (4771335707551250 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4771335707551249 rfl
  have hInt18 : (0 : Int) * 4771335707551250 ≤ (23402503432225021 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 23402503432225021 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS000G032082F02U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (3817068566041 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3817068566040 rfl
  have hInt22 : (0 : Int) * 3817068566041 ≤ (217800468750 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 217800468750 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS000G032082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS000G032082F02LogValue.lo = N3.frac (3497072325847) (1099511627776) := rfl
  have hBridge25 : q11EdgeS000G032082F02LogValue.hi = N3.frac (3497072325891) (1099511627776) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (3497072325847 : Int) * (2199023255552 : Int) = (3497072325847 : Int) * 2 * 1099511627776 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G032082F02LogValue.lo) = N3.frac (3497072325847) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (3497072325891 : Int) * (2199023255552 : Int) = (3497072325891 : Int) * 2 * 1099511627776 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G032082F02LogValue.hi) = N3.frac (3497072325891) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS000G032082F02AtanValue.lo = N3.frac (857159174585) (549755813888) := rfl
  have hBridge37 : q11EdgeS000G032082F02AtanValue.hi = N3.frac (428579587293) (274877906944) := rfl
  have hInt38 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((3497072325847 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (1298049070295 : Int) * 2199023255552 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G032082F02LogValue.lo) - (1 : Rat)) = N3.frac (1298049070295) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (4771335707551250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (2098455636190171032977408000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (23402503432225021 : Int) * (1298049070295 : Int) * (2098455636190171032977408000 : Int) = (6075519564555047010457370239 : Int) * 4771335707551250 * 2199023255552 := rfl
  have hBridge47 : (q11EdgeS000G032082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G032082F02LogValue.lo) - (1 : Rat))) = N3.frac (6075519564555047010457370239) (2098455636190171032977408000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (3817068566041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (1049227818095085516488704 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (217800468750 : Int) * (857159174585 : Int) * (1049227818095085516488704 : Int) = (93344835008988043359375 : Int) * 3817068566041 * 549755813888 := rfl
  have hBridge52 : (q11EdgeS000G032082Y * q11EdgeS000G032082F02AtanValue.lo) = N3.frac (93344835008988043359375) (1049227818095085516488704) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (2098455636190171032977408000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (1049227818095085516488704 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (2098455636190171032977408000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((6075519564555047010457370239 : Int) * 1049227818095085516488704 + (93344835008988043359375 : Int) * 2098455636190171032977408000) * (2098455636190171032977408000 : Int) = (6262209234573023097176120239 : Int) * 2098455636190171032977408000 * 1049227818095085516488704 := rfl
  have hBridge57 : ((q11EdgeS000G032082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G032082F02LogValue.lo) - (1 : Rat))) + (q11EdgeS000G032082Y * q11EdgeS000G032082F02AtanValue.lo)) = N3.frac (6262209234573023097176120239) (2098455636190171032977408000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((3497072325891 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (1298049070339 : Int) * 2199023255552 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G032082F02LogValue.hi) - (1 : Rat)) = N3.frac (1298049070339) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (4771335707551250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (10492278180950855164887040000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (23402503432225021 : Int) * (1298049070339 : Int) * (10492278180950855164887040000 : Int) = (30377597823804945203304752119 : Int) * 4771335707551250 * 2199023255552 := rfl
  have hBridge67 : (q11EdgeS000G032082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G032082F02LogValue.hi) - (1 : Rat))) = N3.frac (30377597823804945203304752119) (10492278180950855164887040000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (3817068566041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (524613909047542758244352 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (217800468750 : Int) * (428579587293 : Int) * (524613909047542758244352 : Int) = (46672417504548471796875 : Int) * 3817068566041 * 274877906944 := rfl
  have hBridge72 : (q11EdgeS000G032082Y * q11EdgeS000G032082F02AtanValue.hi) = N3.frac (46672417504548471796875) (524613909047542758244352) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (10492278180950855164887040000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (524613909047542758244352 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (10492278180950855164887040000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((30377597823804945203304752119 : Int) * 524613909047542758244352 + (46672417504548471796875 : Int) * 10492278180950855164887040000) * (10492278180950855164887040000 : Int) = (31311046173895914639242252119 : Int) * 10492278180950855164887040000 * 524613909047542758244352 := rfl
  have hBridge77 : ((q11EdgeS000G032082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G032082F02LogValue.hi) - (1 : Rat))) + (q11EdgeS000G032082Y * q11EdgeS000G032082F02AtanValue.hi)) = N3.frac (31311046173895914639242252119) (10492278180950855164887040000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (2098455636190171032977408000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (3281161512415 : Int) * 2098455636190171032977408000 ≤ (6262209234573023097176120239 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1761046791686119132667838464 rfl
  have hInt80 : (6262209234573023097176120239 : Int) * 1099511627776 < ((3281161512415 : Int)+1) * 2098455636190171032977408000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 337408844504051900309569535 rfl
  have hBridge81 : (rdn ((q11EdgeS000G032082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G032082F02LogValue.lo) - (1 : Rat))) + (q11EdgeS000G032082Y * q11EdgeS000G032082F02AtanValue.lo))) = N3.frac (3281161512415) 1099511627776 := root129_rdn_cert (3281161512415 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (10492278180950855164887040000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((3281161512524 : Int)-1) * 10492278180950855164887040000 < (31311046173895914639242252119 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 9014845438529707717473337343 rfl
  have hInt84 : (31311046173895914639242252119 : Int) * 1099511627776 ≤ (3281161512524 : Int) * 10492278180950855164887040000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1477432742421147447413702656 rfl
  have hBridge85 : (rup ((q11EdgeS000G032082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G032082F02LogValue.hi) - (1 : Rat))) + (q11EdgeS000G032082Y * q11EdgeS000G032082F02AtanValue.hi))) = N3.frac (3281161512524) 1099511627776 := root129_rup_cert (3281161512524 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS000G032082F02.g.lo = N3.frac (3281161512415) (1099511627776) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (3281161512415 : Int) * 1099511627776 = (3281161512415 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS000G032082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G032082F02LogValue.lo) - (1 : Rat))) + (q11EdgeS000G032082Y * q11EdgeS000G032082F02AtanValue.lo))) = q11EdgeS000G032082F02.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS000G032082F02.g.hi = N3.frac (820290378131) (274877906944) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (3281161512524 : Int) * 274877906944 = (820290378131 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS000G032082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G032082F02LogValue.hi) - (1 : Rat))) + (q11EdgeS000G032082Y * q11EdgeS000G032082F02AtanValue.hi))) = q11EdgeS000G032082F02.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS000G032082F02.l.lo = N3.frac (3497072325847) (2199023255552) := rfl
  have hInt97 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (3497072325847 : Int) * 2199023255552 = (3497072325847 : Int) * 2199023255552 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G032082F02LogValue.lo) = q11EdgeS000G032082F02.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS000G032082F02.l.hi = N3.frac (3497072325891) (2199023255552) := rfl
  have hInt102 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (3497072325891 : Int) * 2199023255552 = (3497072325891 : Int) * 2199023255552 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G032082F02LogValue.hi) = q11EdgeS000G032082F02.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS000G032082F02.a.lo = N3.frac (857159174585) (549755813888) := rfl
  have hInt107 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (857159174585 : Int) * 549755813888 = (857159174585 : Int) * 549755813888 := rfl
  have hBridge110 : q11EdgeS000G032082F02AtanValue.lo = q11EdgeS000G032082F02.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS000G032082F02.a.hi = N3.frac (428579587293) (274877906944) := rfl
  have hInt112 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (428579587293 : Int) * 274877906944 = (428579587293 : Int) * 274877906944 := rfl
  have hBridge115 : q11EdgeS000G032082F02AtanValue.hi = q11EdgeS000G032082F02.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS000G032082F02_exact : edge (q11EdgeS000G032082X + frequencyEdge 2) q11EdgeS000G032082Y = q11EdgeS000G032082F02 := by
  rw [q11EdgeS000G032082F02U_exact]
  exact q11EdgeS000G032082F02AtU_exact

end Li2Lean.P0.Q11Data
end
