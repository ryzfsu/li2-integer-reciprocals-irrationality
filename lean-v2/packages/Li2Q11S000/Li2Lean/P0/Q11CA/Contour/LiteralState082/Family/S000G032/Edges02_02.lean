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
def q11EdgeS000G032082P02U : Rat := ((9088496309571271 : Rat) / 4771335707551250)
def q11EdgeS000G032082P02LogArgument : Rat := ((82674885550633924303957734805441 : Rat) / 22765644434153587466271376562500)
def q11EdgeS000G032082P02AtanArgument : Rat := ((9088496309571271 : Rat) / 272250585937500)
theorem q11EdgeS000G032082P02U_exact : q11EdgeS000G032082X - pinnedEdge 2 = q11EdgeS000G032082P02U := by
  have hBridge1 : q11EdgeS000G032082X = N3.frac (5737082081673448) (2385667853775625) := rfl
  have hBridge2 : pinnedEdge 2 = N3.frac (16) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (2385667853775625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (4771335707551250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((5737082081673448 : Int) * 32 - (16 : Int) * 2385667853775625) * (4771335707551250 : Int) = (9088496309571271 : Int) * 2385667853775625 * 32 := rfl
  have hBridge7 : (q11EdgeS000G032082X - pinnedEdge 2) = N3.frac (9088496309571271) (4771335707551250) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS000G032082P02U = N3.frac (9088496309571271) (4771335707551250) := rfl
  have hInt9 : (4771335707551250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (4771335707551250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (9088496309571271 : Int) * 4771335707551250 = (9088496309571271 : Int) * 4771335707551250 := rfl
  have hBridge12 : (q11EdgeS000G032082X - pinnedEdge 2) = q11EdgeS000G032082P02U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS000G032082P02LogArgument_exact : q11EdgeS000G032082P02U ^ 2 + q11EdgeS000G032082Y ^ 2 = q11EdgeS000G032082P02LogArgument := by
  have hBridge1 : q11EdgeS000G032082P02U = N3.frac (9088496309571271) (4771335707551250) := rfl
  have hInt2 : (4771335707551250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (4771335707551250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (22765644434153587466271376562500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (9088496309571271 : Int) * (9088496309571271 : Int) * (22765644434153587466271376562500 : Int) = (82600765169090612231203828555441 : Int) * 4771335707551250 * 4771335707551250 := rfl
  have hBridge6 : (q11EdgeS000G032082P02U * q11EdgeS000G032082P02U) = N3.frac (82600765169090612231203828555441) (22765644434153587466271376562500) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G032082P02U ^ 2) = (q11EdgeS000G032082P02U * q11EdgeS000G032082P02U) := pow_two q11EdgeS000G032082P02U
  have hBridge8 : (q11EdgeS000G032082P02U ^ 2) = N3.frac (82600765169090612231203828555441) (22765644434153587466271376562500) := hBridge7.trans hBridge6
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
  have hInt20 : ((82600765169090612231203828555441 : Int) * 14570012437858295978413681 + (47437044187719726562500 : Int) * 22765644434153587466271376562500) * (22765644434153587466271376562500 : Int) = (82674885550633924303957734805441 : Int) * 22765644434153587466271376562500 * 14570012437858295978413681 := rfl
  have hBridge21 : ((q11EdgeS000G032082P02U ^ 2) + (q11EdgeS000G032082Y ^ 2)) = N3.frac (82674885550633924303957734805441) (22765644434153587466271376562500) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS000G032082P02LogArgument = N3.frac (82674885550633924303957734805441) (22765644434153587466271376562500) := rfl
  have hInt23 : (22765644434153587466271376562500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (22765644434153587466271376562500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (82674885550633924303957734805441 : Int) * 22765644434153587466271376562500 = (82674885550633924303957734805441 : Int) * 22765644434153587466271376562500 := rfl
  have hBridge26 : ((q11EdgeS000G032082P02U ^ 2) + (q11EdgeS000G032082Y ^ 2)) = q11EdgeS000G032082P02LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS000G032082P02AtanArgument_exact : q11EdgeS000G032082P02U / q11EdgeS000G032082Y = q11EdgeS000G032082P02AtanArgument := by
  have hBridge1 : q11EdgeS000G032082P02U = N3.frac (9088496309571271) (4771335707551250) := rfl
  have hBridge2 : q11EdgeS000G032082Y = N3.frac (217800468750) (3817068566041) := rfl
  have hInt3 : (4771335707551250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3817068566041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (272250585937500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (217800468750 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (9088496309571271 : Int) * 3817068566041 * (272250585937500 : Int) = (9088496309571271 : Int) * 4771335707551250 * (217800468750 : Int) := rfl
  have hBridge8 : (q11EdgeS000G032082P02U / q11EdgeS000G032082Y) = N3.frac (9088496309571271) (272250585937500) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS000G032082P02AtanArgument = N3.frac (9088496309571271) (272250585937500) := rfl
  have hInt10 : (272250585937500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (272250585937500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (9088496309571271 : Int) * 272250585937500 = (9088496309571271 : Int) * 272250585937500 := rfl
  have hBridge13 : (q11EdgeS000G032082P02U / q11EdgeS000G032082Y) = q11EdgeS000G032082P02AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS000G032082P02LogK : Int := 2
def q11EdgeS000G032082P02LogDown : Rat := ((499118300005 : Rat) / 549755813888)
def q11EdgeS000G032082P02LogUp : Rat := ((998236600011 : Rat) / 1099511627776)
def q11EdgeS000G032082P02LogY : Rat := ((-50637513883 : Rat) / 1048874113893)
theorem q11EdgeS000G032082P02LogK_exact : logRed q11EdgeS000G032082P02LogArgument = q11EdgeS000G032082P02LogK := by
  have hBridge1 : q11EdgeS000G032082P02LogArgument = N3.frac (82674885550633924303957734805441) (22765644434153587466271376562500) := rfl
  have hInt2 : (22765644434153587466271376562500 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (188684533784038308205911351661 : Int) * 82674885550633924303957734805441 + (-685219883886413073444257852187 : Int) * 22765644434153587466271376562500 = 1 := rfl
  have hBridge4 : q11EdgeS000G032082P02LogArgument.num = (82674885550633924303957734805441 : Int) ∧ q11EdgeS000G032082P02LogArgument.den = (22765644434153587466271376562500 : Nat) := N3.canonical hInt2 (188684533784038308205911351661) (-685219883886413073444257852187) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 106 ≤ 82674885550633924303957734805441 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (82674885550633924303957734805441 : Nat) < 2 ^ (106 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 82674885550633924303957734805441 = 106 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 104 ≤ 22765644434153587466271376562500 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (22765644434153587466271376562500 : Nat) < 2 ^ (104 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 22765644434153587466271376562500 = 104 := N3.log2 hInt8 hInt9
  have hBridge11 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt12 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt13 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge14 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (2 : Int) = (4 : Rat) := hBridge14
  have hBridge16 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge15.trans hBridge11
  have hInt17 : (22765644434153587466271376562500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (91062577736614349865085506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (82674885550633924303957734805441 : Int) * 1 * (91062577736614349865085506250000 : Int) = (82674885550633924303957734805441 : Int) * 22765644434153587466271376562500 * (4 : Int) := rfl
  have hBridge22 : (q11EdgeS000G032082P02LogArgument / pow2z (2 : Int)) = N3.frac (82674885550633924303957734805441) (91062577736614349865085506250000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (91062577736614349865085506250000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 91062577736614349865085506249999 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (82674885550633924303957734805441 : Int) * 3 ≤ (4 : Int) * 91062577736614349865085506250000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 116225654294555626548468820583677 rfl
  have hBridge42 : (q11EdgeS000G032082P02LogArgument / pow2z (2 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (91062577736614349865085506250000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 91062577736614349865085506249999 rfl
  have hInt45 : (2 : Int) * 91062577736614349865085506250000 ≤ (82674885550633924303957734805441 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 65899501178673073181702191916323 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS000G032082P02LogArgument / pow2z (2 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (106 : Int) - 104 = 2 := rfl
  have he : (Nat.log2 q11EdgeS000G032082P02LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS000G032082P02LogArgument.den : Int) = 2 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 82674885550633924303957734805441 : Int) - (Nat.log2 22765644434153587466271376562500 : Int)) = 2
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS000G032082P02LogArgument (2) he hBridge42 hBridge46
theorem q11EdgeS000G032082P02LogDown_exact : rdn (q11EdgeS000G032082P02LogArgument / pow2z q11EdgeS000G032082P02LogK) = q11EdgeS000G032082P02LogDown := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS000G032082P02LogK = pow2z (2 : Int) := by simp only [q11EdgeS000G032082P02LogK]
  have hBridge8 : pow2z q11EdgeS000G032082P02LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G032082P02LogArgument = N3.frac (82674885550633924303957734805441) (22765644434153587466271376562500) := rfl
  have hInt10 : (22765644434153587466271376562500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (91062577736614349865085506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (82674885550633924303957734805441 : Int) * 1 * (91062577736614349865085506250000 : Int) = (82674885550633924303957734805441 : Int) * 22765644434153587466271376562500 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS000G032082P02LogArgument / pow2z q11EdgeS000G032082P02LogK) = N3.frac (82674885550633924303957734805441) (91062577736614349865085506250000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (91062577736614349865085506250000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (998236600010 : Int) * 91062577736614349865085506250000 ≤ (82674885550633924303957734805441 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 27778282231778828106559509029216 rfl
  have hInt18 : (82674885550633924303957734805441 : Int) * 1099511627776 < ((998236600010 : Int)+1) * 91062577736614349865085506250000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 63284295504835521758525997220783 rfl
  have hBridge19 : (rdn (q11EdgeS000G032082P02LogArgument / pow2z q11EdgeS000G032082P02LogK)) = N3.frac (998236600010) 1099511627776 := root129_rdn_cert (998236600010 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS000G032082P02LogDown = N3.frac (499118300005) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (998236600010 : Int) * 549755813888 = (499118300005 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS000G032082P02LogArgument / pow2z q11EdgeS000G032082P02LogK)) = q11EdgeS000G032082P02LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS000G032082P02LogUp_exact : rup (q11EdgeS000G032082P02LogArgument / pow2z q11EdgeS000G032082P02LogK) = q11EdgeS000G032082P02LogUp := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS000G032082P02LogK = pow2z (2 : Int) := by simp only [q11EdgeS000G032082P02LogK]
  have hBridge8 : pow2z q11EdgeS000G032082P02LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G032082P02LogArgument = N3.frac (82674885550633924303957734805441) (22765644434153587466271376562500) := rfl
  have hInt10 : (22765644434153587466271376562500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (91062577736614349865085506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (82674885550633924303957734805441 : Int) * 1 * (91062577736614349865085506250000 : Int) = (82674885550633924303957734805441 : Int) * 22765644434153587466271376562500 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS000G032082P02LogArgument / pow2z q11EdgeS000G032082P02LogK) = N3.frac (82674885550633924303957734805441) (91062577736614349865085506250000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (91062577736614349865085506250000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((998236600011 : Int)-1) * 91062577736614349865085506250000 < (82674885550633924303957734805441 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 27778282231778828106559509029215 rfl
  have hInt18 : (82674885550633924303957734805441 : Int) * 1099511627776 ≤ (998236600011 : Int) * 91062577736614349865085506250000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 63284295504835521758525997220784 rfl
  have hBridge19 : (rup (q11EdgeS000G032082P02LogArgument / pow2z q11EdgeS000G032082P02LogK)) = N3.frac (998236600011) 1099511627776 := root129_rup_cert (998236600011 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS000G032082P02LogUp = N3.frac (998236600011) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (998236600011 : Int) * 1099511627776 = (998236600011 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS000G032082P02LogArgument / pow2z q11EdgeS000G032082P02LogK)) = q11EdgeS000G032082P02LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS000G032082P02LogY_exact : logCoordinate q11EdgeS000G032082P02LogDown = q11EdgeS000G032082P02LogY := by
  have hBridge1 : q11EdgeS000G032082P02LogDown = N3.frac (499118300005) (549755813888) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((499118300005 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (-50637513883 : Int) * 549755813888 * 1 := rfl
  have hBridge7 : (q11EdgeS000G032082P02LogDown - (1 : Rat)) = N3.frac (-50637513883) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((499118300005 : Int) * 1 + (1 : Int) * 549755813888) * (549755813888 : Int) = (1048874113893 : Int) * 549755813888 * 1 := rfl
  have hBridge13 : (q11EdgeS000G032082P02LogDown + (1 : Rat)) = N3.frac (1048874113893) (549755813888) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1048874113893 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1048874113893 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-50637513883 : Int) * 549755813888 * (1048874113893 : Int) = (-50637513883 : Int) * 549755813888 * (1048874113893 : Int) := rfl
  have hBridge19 : ((q11EdgeS000G032082P02LogDown - (1 : Rat)) / (q11EdgeS000G032082P02LogDown + (1 : Rat))) = N3.frac (-50637513883) (1048874113893) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS000G032082P02LogDown = ((q11EdgeS000G032082P02LogDown - (1 : Rat)) / (q11EdgeS000G032082P02LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS000G032082P02LogDown = N3.frac (-50637513883) (1048874113893) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS000G032082P02LogY = N3.frac (-50637513883) (1048874113893) := rfl
  have hInt23 : (1048874113893 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1048874113893 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-50637513883 : Int) * 1048874113893 = (-50637513883 : Int) * 1048874113893 := rfl
  have hBridge26 : logCoordinate q11EdgeS000G032082P02LogDown = q11EdgeS000G032082P02LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS000G032082P02LogH0 : Rat := ((18815606216286237490043944387333248287314259140776687065007876689766199168246761225761812478494684063156166306966342131756 : Rat) / 18800978883145282315272139916183220643936457725285051918139795560619539826114313442027271442812339040214982510522016442905)
def q11EdgeS000G032082P02LogH1 : Rat := ((5704537010580546435121432115415386014545369858757085766406859521397253821230647324946475701926859 : Rat) / 17089671991752968048383928373046478911095562312726064776906671646227987088618523468704318917537345)
def q11EdgeS000G032082P02LogH2 : Rat := ((3112008144778954456418288998533823677887678827531015543347550582332486496 : Rat) / 15534132057747762714916704047192348580781862378517200875694281205784244905)
def q11EdgeS000G032082P02LogH3 : Rat := ((404166483407897879678112627148571379375417169127 : Rat) / 2824036165281537565017910545579977717942950767069)
def q11EdgeS000G032082P02LogH4 : Rat := ((40823513114657725425620 : Rat) / 366712302264941978538483)
def q11EdgeS000G032082P02LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS000G032082P02LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS000G032082P02LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS000G032082P02LogP1 : Rat := ((2564157812251017737689 : Rat) / 1100136906794825935615449)
def q11EdgeS000G032082P02LogP2 : Rat := ((6574905286127925530154642257570503611060721 : Rat) / 1210301213692087527864818805248561879118407471601)
def q11EdgeS000G032082P02LogP3 : Rat := ((16859094754235433329943546614040807224892024808367319343029213769 : Rat) / 1331497033521236804135717489759344164067016775301474360773795531924363849)
def q11EdgeS000G032082P02LogP4 : Rat := ((43229379521552938284872584494743901705634565741192627173621894489207916420530749039841 : Rat) / 1464829027864540118432908146261126763808191055376519838020571855390970321881587725888941621503201)
def q11EdgeS000G032082P02LogP5 : Rat := ((110846951218954130123909322741147000469352109480084022280560177838631222752906224742150822764533496748267449 : Rat) / 1611512475698167055594754849958561769480267805024433021554839619481674842238369723602337552241057632018427072330458552249)
def q11EdgeS000G032082P02LogP6 : Rat := ((284229075932288706151591424526707978536915758312841691848330977015537211493653365119808061058646499113129775917872120978299185361 : Rat) / 1772884350275853605665907739867165594198741898405546203381376582839469917650629093026417817508772430623383916287407794794932472602766163338094801)
theorem q11EdgeS000G032082P02LogH6_exact : hsum (q11EdgeS000G032082P02LogY ^ 2) 6 0 = q11EdgeS000G032082P02LogH6 := by
  have hBridge1 : q11EdgeS000G032082P02LogY = N3.frac (-50637513883) (1048874113893) := rfl
  have hInt2 : (1048874113893 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1048874113893 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1100136906794825935615449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-50637513883 : Int) * (-50637513883 : Int) * (1100136906794825935615449 : Int) = (2564157812251017737689 : Int) * 1048874113893 * 1048874113893 := rfl
  have hBridge6 : (q11EdgeS000G032082P02LogY * q11EdgeS000G032082P02LogY) = N3.frac (2564157812251017737689) (1100136906794825935615449) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G032082P02LogY ^ 2) = (q11EdgeS000G032082P02LogY * q11EdgeS000G032082P02LogY) := pow_two q11EdgeS000G032082P02LogY
  have hBridge8 : (q11EdgeS000G032082P02LogY ^ 2) = N3.frac (2564157812251017737689) (1100136906794825935615449) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G032082P02LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS000G032082P02LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS000G032082P02LogH5_exact : hsum (q11EdgeS000G032082P02LogY ^ 2) 5 1 = q11EdgeS000G032082P02LogH5 := by
  have hBridge1 : q11EdgeS000G032082P02LogY = N3.frac (-50637513883) (1048874113893) := rfl
  have hInt2 : (1048874113893 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1048874113893 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1100136906794825935615449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-50637513883 : Int) * (-50637513883 : Int) * (1100136906794825935615449 : Int) = (2564157812251017737689 : Int) * 1048874113893 * 1048874113893 := rfl
  have hBridge6 : (q11EdgeS000G032082P02LogY * q11EdgeS000G032082P02LogY) = N3.frac (2564157812251017737689) (1100136906794825935615449) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G032082P02LogY ^ 2) = (q11EdgeS000G032082P02LogY * q11EdgeS000G032082P02LogY) := pow_two q11EdgeS000G032082P02LogY
  have hBridge8 : (q11EdgeS000G032082P02LogY ^ 2) = N3.frac (2564157812251017737689) (1100136906794825935615449) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G032082P02LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G032082P02LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (1100136906794825935615449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (2564157812251017737689 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 1100136906794825935615449 * 1 := rfl
  have hBridge23 : ((q11EdgeS000G032082P02LogY ^ 2) * q11EdgeS000G032082P02LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS000G032082P02LogY ^ 2) * q11EdgeS000G032082P02LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS000G032082P02LogY ^ 2) * q11EdgeS000G032082P02LogH6)) = q11EdgeS000G032082P02LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G032082P02LogY ^ 2) 5 0 q11EdgeS000G032082P02LogH6 q11EdgeS000G032082P02LogH5 q11EdgeS000G032082P02LogH6_exact hBridge32
theorem q11EdgeS000G032082P02LogH4_exact : hsum (q11EdgeS000G032082P02LogY ^ 2) 4 2 = q11EdgeS000G032082P02LogH4 := by
  have hBridge1 : q11EdgeS000G032082P02LogY = N3.frac (-50637513883) (1048874113893) := rfl
  have hInt2 : (1048874113893 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1048874113893 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1100136906794825935615449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-50637513883 : Int) * (-50637513883 : Int) * (1100136906794825935615449 : Int) = (2564157812251017737689 : Int) * 1048874113893 * 1048874113893 := rfl
  have hBridge6 : (q11EdgeS000G032082P02LogY * q11EdgeS000G032082P02LogY) = N3.frac (2564157812251017737689) (1100136906794825935615449) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G032082P02LogY ^ 2) = (q11EdgeS000G032082P02LogY * q11EdgeS000G032082P02LogY) := pow_two q11EdgeS000G032082P02LogY
  have hBridge8 : (q11EdgeS000G032082P02LogY ^ 2) = N3.frac (2564157812251017737689) (1100136906794825935615449) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G032082P02LogH4 = N3.frac (40823513114657725425620) (366712302264941978538483) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G032082P02LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (1100136906794825935615449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1100136906794825935615449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (2564157812251017737689 : Int) * (1 : Int) * (1100136906794825935615449 : Int) = (233105255659183430699 : Int) * 1100136906794825935615449 * 11 := rfl
  have hBridge23 : ((q11EdgeS000G032082P02LogY ^ 2) * q11EdgeS000G032082P02LogH5) = N3.frac (233105255659183430699) (1100136906794825935615449) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1100136906794825935615449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (366712302264941978538483 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1100136906794825935615449 + (233105255659183430699 : Int) * 9) * (366712302264941978538483 : Int) = (40823513114657725425620 : Int) * 9 * 1100136906794825935615449 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS000G032082P02LogY ^ 2) * q11EdgeS000G032082P02LogH5)) = N3.frac (40823513114657725425620) (366712302264941978538483) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (366712302264941978538483 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (366712302264941978538483 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (40823513114657725425620 : Int) * 366712302264941978538483 = (40823513114657725425620 : Int) * 366712302264941978538483 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS000G032082P02LogY ^ 2) * q11EdgeS000G032082P02LogH5)) = q11EdgeS000G032082P02LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G032082P02LogY ^ 2) 4 1 q11EdgeS000G032082P02LogH5 q11EdgeS000G032082P02LogH4 q11EdgeS000G032082P02LogH5_exact hBridge32
theorem q11EdgeS000G032082P02LogH3_exact : hsum (q11EdgeS000G032082P02LogY ^ 2) 3 3 = q11EdgeS000G032082P02LogH3 := by
  have hBridge1 : q11EdgeS000G032082P02LogY = N3.frac (-50637513883) (1048874113893) := rfl
  have hInt2 : (1048874113893 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1048874113893 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1100136906794825935615449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-50637513883 : Int) * (-50637513883 : Int) * (1100136906794825935615449 : Int) = (2564157812251017737689 : Int) * 1048874113893 * 1048874113893 := rfl
  have hBridge6 : (q11EdgeS000G032082P02LogY * q11EdgeS000G032082P02LogY) = N3.frac (2564157812251017737689) (1100136906794825935615449) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G032082P02LogY ^ 2) = (q11EdgeS000G032082P02LogY * q11EdgeS000G032082P02LogY) := pow_two q11EdgeS000G032082P02LogY
  have hBridge8 : (q11EdgeS000G032082P02LogY ^ 2) = N3.frac (2564157812251017737689) (1100136906794825935615449) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G032082P02LogH3 = N3.frac (404166483407897879678112627148571379375417169127) (2824036165281537565017910545579977717942950767069) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G032082P02LogH4 = N3.frac (40823513114657725425620) (366712302264941978538483) := rfl
  have hInt19 : (1100136906794825935615449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (366712302264941978538483 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (403433737897362509288272935082853959706135823867 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (2564157812251017737689 : Int) * (40823513114657725425620 : Int) * (403433737897362509288272935082853959706135823867 : Int) = (104677930076481484262813152245345667040192180 : Int) * 1100136906794825935615449 * 366712302264941978538483 := rfl
  have hBridge23 : ((q11EdgeS000G032082P02LogY ^ 2) * q11EdgeS000G032082P02LogH4) = N3.frac (104677930076481484262813152245345667040192180) (403433737897362509288272935082853959706135823867) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (403433737897362509288272935082853959706135823867 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2824036165281537565017910545579977717942950767069 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 403433737897362509288272935082853959706135823867 + (104677930076481484262813152245345667040192180 : Int) * 7) * (2824036165281537565017910545579977717942950767069 : Int) = (404166483407897879678112627148571379375417169127 : Int) * 7 * 403433737897362509288272935082853959706135823867 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS000G032082P02LogY ^ 2) * q11EdgeS000G032082P02LogH4)) = N3.frac (404166483407897879678112627148571379375417169127) (2824036165281537565017910545579977717942950767069) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (2824036165281537565017910545579977717942950767069 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (2824036165281537565017910545579977717942950767069 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (404166483407897879678112627148571379375417169127 : Int) * 2824036165281537565017910545579977717942950767069 = (404166483407897879678112627148571379375417169127 : Int) * 2824036165281537565017910545579977717942950767069 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS000G032082P02LogY ^ 2) * q11EdgeS000G032082P02LogH4)) = q11EdgeS000G032082P02LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G032082P02LogY ^ 2) 3 2 q11EdgeS000G032082P02LogH4 q11EdgeS000G032082P02LogH3 q11EdgeS000G032082P02LogH4_exact hBridge32
theorem q11EdgeS000G032082P02LogH2_exact : hsum (q11EdgeS000G032082P02LogY ^ 2) 2 4 = q11EdgeS000G032082P02LogH2 := by
  have hBridge1 : q11EdgeS000G032082P02LogY = N3.frac (-50637513883) (1048874113893) := rfl
  have hInt2 : (1048874113893 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1048874113893 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1100136906794825935615449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-50637513883 : Int) * (-50637513883 : Int) * (1100136906794825935615449 : Int) = (2564157812251017737689 : Int) * 1048874113893 * 1048874113893 := rfl
  have hBridge6 : (q11EdgeS000G032082P02LogY * q11EdgeS000G032082P02LogY) = N3.frac (2564157812251017737689) (1100136906794825935615449) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G032082P02LogY ^ 2) = (q11EdgeS000G032082P02LogY * q11EdgeS000G032082P02LogY) := pow_two q11EdgeS000G032082P02LogY
  have hBridge8 : (q11EdgeS000G032082P02LogY ^ 2) = N3.frac (2564157812251017737689) (1100136906794825935615449) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G032082P02LogH2 = N3.frac (3112008144778954456418288998533823677887678827531015543347550582332486496) (15534132057747762714916704047192348580781862378517200875694281205784244905) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G032082P02LogH3 = N3.frac (404166483407897879678112627148571379375417169127) (2824036165281537565017910545579977717942950767069) := rfl
  have hInt19 : (1100136906794825935615449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (2824036165281537565017910545579977717942950767069 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (3106826411549552542983340809438469716156372475703440175138856241156848981 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (2564157812251017737689 : Int) * (404166483407897879678112627148571379375417169127 : Int) * (3106826411549552542983340809438469716156372475703440175138856241156848981 : Int) = (1036346645880382686989637819070792346261270365515073641738868235127503 : Int) * 1100136906794825935615449 * 2824036165281537565017910545579977717942950767069 := rfl
  have hBridge23 : ((q11EdgeS000G032082P02LogY ^ 2) * q11EdgeS000G032082P02LogH3) = N3.frac (1036346645880382686989637819070792346261270365515073641738868235127503) (3106826411549552542983340809438469716156372475703440175138856241156848981) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (3106826411549552542983340809438469716156372475703440175138856241156848981 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (15534132057747762714916704047192348580781862378517200875694281205784244905 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 3106826411549552542983340809438469716156372475703440175138856241156848981 + (1036346645880382686989637819070792346261270365515073641738868235127503 : Int) * 5) * (15534132057747762714916704047192348580781862378517200875694281205784244905 : Int) = (3112008144778954456418288998533823677887678827531015543347550582332486496 : Int) * 5 * 3106826411549552542983340809438469716156372475703440175138856241156848981 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS000G032082P02LogY ^ 2) * q11EdgeS000G032082P02LogH3)) = N3.frac (3112008144778954456418288998533823677887678827531015543347550582332486496) (15534132057747762714916704047192348580781862378517200875694281205784244905) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (15534132057747762714916704047192348580781862378517200875694281205784244905 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (15534132057747762714916704047192348580781862378517200875694281205784244905 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (3112008144778954456418288998533823677887678827531015543347550582332486496 : Int) * 15534132057747762714916704047192348580781862378517200875694281205784244905 = (3112008144778954456418288998533823677887678827531015543347550582332486496 : Int) * 15534132057747762714916704047192348580781862378517200875694281205784244905 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS000G032082P02LogY ^ 2) * q11EdgeS000G032082P02LogH3)) = q11EdgeS000G032082P02LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G032082P02LogY ^ 2) 2 3 q11EdgeS000G032082P02LogH3 q11EdgeS000G032082P02LogH2 q11EdgeS000G032082P02LogH3_exact hBridge32
theorem q11EdgeS000G032082P02LogH1_exact : hsum (q11EdgeS000G032082P02LogY ^ 2) 1 5 = q11EdgeS000G032082P02LogH1 := by
  have hBridge1 : q11EdgeS000G032082P02LogY = N3.frac (-50637513883) (1048874113893) := rfl
  have hInt2 : (1048874113893 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1048874113893 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1100136906794825935615449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-50637513883 : Int) * (-50637513883 : Int) * (1100136906794825935615449 : Int) = (2564157812251017737689 : Int) * 1048874113893 * 1048874113893 := rfl
  have hBridge6 : (q11EdgeS000G032082P02LogY * q11EdgeS000G032082P02LogY) = N3.frac (2564157812251017737689) (1100136906794825935615449) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G032082P02LogY ^ 2) = (q11EdgeS000G032082P02LogY * q11EdgeS000G032082P02LogY) := pow_two q11EdgeS000G032082P02LogY
  have hBridge8 : (q11EdgeS000G032082P02LogY ^ 2) = N3.frac (2564157812251017737689) (1100136906794825935615449) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G032082P02LogH1 = N3.frac (5704537010580546435121432115415386014545369858757085766406859521397253821230647324946475701926859) (17089671991752968048383928373046478911095562312726064776906671646227987088618523468704318917537345) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G032082P02LogH2 = N3.frac (3112008144778954456418288998533823677887678827531015543347550582332486496) (15534132057747762714916704047192348580781862378517200875694281205784244905) := rfl
  have hInt19 : (1100136906794825935615449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (15534132057747762714916704047192348580781862378517200875694281205784244905 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (17089671991752968048383928373046478911095562312726064776906671646227987088618523468704318917537345 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (2564157812251017737689 : Int) * (3112008144778954456418288998533823677887678827531015543347550582332486496 : Int) * (17089671991752968048383928373046478911095562312726064776906671646227987088618523468704318917537345 : Int) = (7979679996223752326789324399893044180182421181730840771302305987924791691139502045036062747744 : Int) * 1100136906794825935615449 * 15534132057747762714916704047192348580781862378517200875694281205784244905 := rfl
  have hBridge23 : ((q11EdgeS000G032082P02LogY ^ 2) * q11EdgeS000G032082P02LogH2) = N3.frac (7979679996223752326789324399893044180182421181730840771302305987924791691139502045036062747744) (17089671991752968048383928373046478911095562312726064776906671646227987088618523468704318917537345) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (17089671991752968048383928373046478911095562312726064776906671646227987088618523468704318917537345 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (17089671991752968048383928373046478911095562312726064776906671646227987088618523468704318917537345 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 17089671991752968048383928373046478911095562312726064776906671646227987088618523468704318917537345 + (7979679996223752326789324399893044180182421181730840771302305987924791691139502045036062747744 : Int) * 3) * (17089671991752968048383928373046478911095562312726064776906671646227987088618523468704318917537345 : Int) = (5704537010580546435121432115415386014545369858757085766406859521397253821230647324946475701926859 : Int) * 3 * 17089671991752968048383928373046478911095562312726064776906671646227987088618523468704318917537345 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS000G032082P02LogY ^ 2) * q11EdgeS000G032082P02LogH2)) = N3.frac (5704537010580546435121432115415386014545369858757085766406859521397253821230647324946475701926859) (17089671991752968048383928373046478911095562312726064776906671646227987088618523468704318917537345) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (17089671991752968048383928373046478911095562312726064776906671646227987088618523468704318917537345 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (17089671991752968048383928373046478911095562312726064776906671646227987088618523468704318917537345 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (5704537010580546435121432115415386014545369858757085766406859521397253821230647324946475701926859 : Int) * 17089671991752968048383928373046478911095562312726064776906671646227987088618523468704318917537345 = (5704537010580546435121432115415386014545369858757085766406859521397253821230647324946475701926859 : Int) * 17089671991752968048383928373046478911095562312726064776906671646227987088618523468704318917537345 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS000G032082P02LogY ^ 2) * q11EdgeS000G032082P02LogH2)) = q11EdgeS000G032082P02LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G032082P02LogY ^ 2) 1 4 q11EdgeS000G032082P02LogH2 q11EdgeS000G032082P02LogH1 q11EdgeS000G032082P02LogH2_exact hBridge32
theorem q11EdgeS000G032082P02LogH0_exact : hsum (q11EdgeS000G032082P02LogY ^ 2) 0 6 = q11EdgeS000G032082P02LogH0 := by
  have hBridge1 : q11EdgeS000G032082P02LogY = N3.frac (-50637513883) (1048874113893) := rfl
  have hInt2 : (1048874113893 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1048874113893 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1100136906794825935615449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-50637513883 : Int) * (-50637513883 : Int) * (1100136906794825935615449 : Int) = (2564157812251017737689 : Int) * 1048874113893 * 1048874113893 := rfl
  have hBridge6 : (q11EdgeS000G032082P02LogY * q11EdgeS000G032082P02LogY) = N3.frac (2564157812251017737689) (1100136906794825935615449) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G032082P02LogY ^ 2) = (q11EdgeS000G032082P02LogY * q11EdgeS000G032082P02LogY) := pow_two q11EdgeS000G032082P02LogY
  have hBridge8 : (q11EdgeS000G032082P02LogY ^ 2) = N3.frac (2564157812251017737689) (1100136906794825935615449) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G032082P02LogH0 = N3.frac (18815606216286237490043944387333248287314259140776687065007876689766199168246761225761812478494684063156166306966342131756) (18800978883145282315272139916183220643936457725285051918139795560619539826114313442027271442812339040214982510522016442905) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G032082P02LogH1 = N3.frac (5704537010580546435121432115415386014545369858757085766406859521397253821230647324946475701926859) (17089671991752968048383928373046478911095562312726064776906671646227987088618523468704318917537345) := rfl
  have hInt19 : (1100136906794825935615449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (17089671991752968048383928373046478911095562312726064776906671646227987088618523468704318917537345 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (18800978883145282315272139916183220643936457725285051918139795560619539826114313442027271442812339040214982510522016442905 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (2564157812251017737689 : Int) * (5704537010580546435121432115415386014545369858757085766406859521397253821230647324946475701926859 : Int) * (18800978883145282315272139916183220643936457725285051918139795560619539826114313442027271442812339040214982510522016442905 : Int) = (14627333140955174771804471150027643377801415491635146868081129146659342132447783734541035682345022941183796444325688851 : Int) * 1100136906794825935615449 * 17089671991752968048383928373046478911095562312726064776906671646227987088618523468704318917537345 := rfl
  have hBridge23 : ((q11EdgeS000G032082P02LogY ^ 2) * q11EdgeS000G032082P02LogH1) = N3.frac (14627333140955174771804471150027643377801415491635146868081129146659342132447783734541035682345022941183796444325688851) (18800978883145282315272139916183220643936457725285051918139795560619539826114313442027271442812339040214982510522016442905) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (18800978883145282315272139916183220643936457725285051918139795560619539826114313442027271442812339040214982510522016442905 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (18800978883145282315272139916183220643936457725285051918139795560619539826114313442027271442812339040214982510522016442905 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 18800978883145282315272139916183220643936457725285051918139795560619539826114313442027271442812339040214982510522016442905 + (14627333140955174771804471150027643377801415491635146868081129146659342132447783734541035682345022941183796444325688851 : Int) * 1) * (18800978883145282315272139916183220643936457725285051918139795560619539826114313442027271442812339040214982510522016442905 : Int) = (18815606216286237490043944387333248287314259140776687065007876689766199168246761225761812478494684063156166306966342131756 : Int) * 1 * 18800978883145282315272139916183220643936457725285051918139795560619539826114313442027271442812339040214982510522016442905 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS000G032082P02LogY ^ 2) * q11EdgeS000G032082P02LogH1)) = N3.frac (18815606216286237490043944387333248287314259140776687065007876689766199168246761225761812478494684063156166306966342131756) (18800978883145282315272139916183220643936457725285051918139795560619539826114313442027271442812339040214982510522016442905) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (18800978883145282315272139916183220643936457725285051918139795560619539826114313442027271442812339040214982510522016442905 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (18800978883145282315272139916183220643936457725285051918139795560619539826114313442027271442812339040214982510522016442905 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (18815606216286237490043944387333248287314259140776687065007876689766199168246761225761812478494684063156166306966342131756 : Int) * 18800978883145282315272139916183220643936457725285051918139795560619539826114313442027271442812339040214982510522016442905 = (18815606216286237490043944387333248287314259140776687065007876689766199168246761225761812478494684063156166306966342131756 : Int) * 18800978883145282315272139916183220643936457725285051918139795560619539826114313442027271442812339040214982510522016442905 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS000G032082P02LogY ^ 2) * q11EdgeS000G032082P02LogH1)) = q11EdgeS000G032082P02LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G032082P02LogY ^ 2) 0 5 q11EdgeS000G032082P02LogH1 q11EdgeS000G032082P02LogH0 q11EdgeS000G032082P02LogH1_exact hBridge32
theorem q11EdgeS000G032082P02LogP0_exact : (q11EdgeS000G032082P02LogY ^ 2) ^ (0 : Nat) = q11EdgeS000G032082P02LogP0 := by
  have hBridge1 : q11EdgeS000G032082P02LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS000G032082P02LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS000G032082P02LogP1_exact : (q11EdgeS000G032082P02LogY ^ 2) ^ (1 : Nat) = q11EdgeS000G032082P02LogP1 := by
  have hBridge1 : q11EdgeS000G032082P02LogP1 = N3.frac (2564157812251017737689) (1100136906794825935615449) := rfl
  have hBridge2 : q11EdgeS000G032082P02LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS000G032082P02LogY = N3.frac (-50637513883) (1048874113893) := rfl
  have hInt4 : (1048874113893 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1048874113893 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1100136906794825935615449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-50637513883 : Int) * (-50637513883 : Int) * (1100136906794825935615449 : Int) = (2564157812251017737689 : Int) * 1048874113893 * 1048874113893 := rfl
  have hBridge8 : (q11EdgeS000G032082P02LogY * q11EdgeS000G032082P02LogY) = N3.frac (2564157812251017737689) (1100136906794825935615449) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G032082P02LogY ^ 2) = (q11EdgeS000G032082P02LogY * q11EdgeS000G032082P02LogY) := pow_two q11EdgeS000G032082P02LogY
  have hBridge10 : (q11EdgeS000G032082P02LogY ^ 2) = N3.frac (2564157812251017737689) (1100136906794825935615449) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1100136906794825935615449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1100136906794825935615449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (2564157812251017737689 : Int) * (1100136906794825935615449 : Int) = (2564157812251017737689 : Int) * 1 * 1100136906794825935615449 := rfl
  have hBridge15 : (q11EdgeS000G032082P02LogP0 * (q11EdgeS000G032082P02LogY ^ 2)) = N3.frac (2564157812251017737689) (1100136906794825935615449) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1100136906794825935615449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1100136906794825935615449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (2564157812251017737689 : Int) * 1100136906794825935615449 = (2564157812251017737689 : Int) * 1100136906794825935615449 := rfl
  have hBridge19 : (q11EdgeS000G032082P02LogP0 * (q11EdgeS000G032082P02LogY ^ 2)) = q11EdgeS000G032082P02LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G032082P02LogY ^ 2) 0 q11EdgeS000G032082P02LogP0 q11EdgeS000G032082P02LogP1 q11EdgeS000G032082P02LogP0_exact hBridge19
theorem q11EdgeS000G032082P02LogP2_exact : (q11EdgeS000G032082P02LogY ^ 2) ^ (2 : Nat) = q11EdgeS000G032082P02LogP2 := by
  have hBridge1 : q11EdgeS000G032082P02LogP2 = N3.frac (6574905286127925530154642257570503611060721) (1210301213692087527864818805248561879118407471601) := rfl
  have hBridge2 : q11EdgeS000G032082P02LogP1 = N3.frac (2564157812251017737689) (1100136906794825935615449) := rfl
  have hBridge3 : q11EdgeS000G032082P02LogY = N3.frac (-50637513883) (1048874113893) := rfl
  have hInt4 : (1048874113893 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1048874113893 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1100136906794825935615449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-50637513883 : Int) * (-50637513883 : Int) * (1100136906794825935615449 : Int) = (2564157812251017737689 : Int) * 1048874113893 * 1048874113893 := rfl
  have hBridge8 : (q11EdgeS000G032082P02LogY * q11EdgeS000G032082P02LogY) = N3.frac (2564157812251017737689) (1100136906794825935615449) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G032082P02LogY ^ 2) = (q11EdgeS000G032082P02LogY * q11EdgeS000G032082P02LogY) := pow_two q11EdgeS000G032082P02LogY
  have hBridge10 : (q11EdgeS000G032082P02LogY ^ 2) = N3.frac (2564157812251017737689) (1100136906794825935615449) := hBridge9.trans hBridge8
  have hInt11 : (1100136906794825935615449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1100136906794825935615449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1210301213692087527864818805248561879118407471601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (2564157812251017737689 : Int) * (2564157812251017737689 : Int) * (1210301213692087527864818805248561879118407471601 : Int) = (6574905286127925530154642257570503611060721 : Int) * 1100136906794825935615449 * 1100136906794825935615449 := rfl
  have hBridge15 : (q11EdgeS000G032082P02LogP1 * (q11EdgeS000G032082P02LogY ^ 2)) = N3.frac (6574905286127925530154642257570503611060721) (1210301213692087527864818805248561879118407471601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1210301213692087527864818805248561879118407471601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1210301213692087527864818805248561879118407471601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (6574905286127925530154642257570503611060721 : Int) * 1210301213692087527864818805248561879118407471601 = (6574905286127925530154642257570503611060721 : Int) * 1210301213692087527864818805248561879118407471601 := rfl
  have hBridge19 : (q11EdgeS000G032082P02LogP1 * (q11EdgeS000G032082P02LogY ^ 2)) = q11EdgeS000G032082P02LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G032082P02LogY ^ 2) 1 q11EdgeS000G032082P02LogP1 q11EdgeS000G032082P02LogP2 q11EdgeS000G032082P02LogP1_exact hBridge19
theorem q11EdgeS000G032082P02LogP3_exact : (q11EdgeS000G032082P02LogY ^ 2) ^ (3 : Nat) = q11EdgeS000G032082P02LogP3 := by
  have hBridge1 : q11EdgeS000G032082P02LogP3 = N3.frac (16859094754235433329943546614040807224892024808367319343029213769) (1331497033521236804135717489759344164067016775301474360773795531924363849) := rfl
  have hBridge2 : q11EdgeS000G032082P02LogP2 = N3.frac (6574905286127925530154642257570503611060721) (1210301213692087527864818805248561879118407471601) := rfl
  have hBridge3 : q11EdgeS000G032082P02LogY = N3.frac (-50637513883) (1048874113893) := rfl
  have hInt4 : (1048874113893 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1048874113893 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1100136906794825935615449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-50637513883 : Int) * (-50637513883 : Int) * (1100136906794825935615449 : Int) = (2564157812251017737689 : Int) * 1048874113893 * 1048874113893 := rfl
  have hBridge8 : (q11EdgeS000G032082P02LogY * q11EdgeS000G032082P02LogY) = N3.frac (2564157812251017737689) (1100136906794825935615449) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G032082P02LogY ^ 2) = (q11EdgeS000G032082P02LogY * q11EdgeS000G032082P02LogY) := pow_two q11EdgeS000G032082P02LogY
  have hBridge10 : (q11EdgeS000G032082P02LogY ^ 2) = N3.frac (2564157812251017737689) (1100136906794825935615449) := hBridge9.trans hBridge8
  have hInt11 : (1210301213692087527864818805248561879118407471601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1100136906794825935615449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1331497033521236804135717489759344164067016775301474360773795531924363849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (6574905286127925530154642257570503611060721 : Int) * (2564157812251017737689 : Int) * (1331497033521236804135717489759344164067016775301474360773795531924363849 : Int) = (16859094754235433329943546614040807224892024808367319343029213769 : Int) * 1210301213692087527864818805248561879118407471601 * 1100136906794825935615449 := rfl
  have hBridge15 : (q11EdgeS000G032082P02LogP2 * (q11EdgeS000G032082P02LogY ^ 2)) = N3.frac (16859094754235433329943546614040807224892024808367319343029213769) (1331497033521236804135717489759344164067016775301474360773795531924363849) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1331497033521236804135717489759344164067016775301474360773795531924363849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1331497033521236804135717489759344164067016775301474360773795531924363849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (16859094754235433329943546614040807224892024808367319343029213769 : Int) * 1331497033521236804135717489759344164067016775301474360773795531924363849 = (16859094754235433329943546614040807224892024808367319343029213769 : Int) * 1331497033521236804135717489759344164067016775301474360773795531924363849 := rfl
  have hBridge19 : (q11EdgeS000G032082P02LogP2 * (q11EdgeS000G032082P02LogY ^ 2)) = q11EdgeS000G032082P02LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G032082P02LogY ^ 2) 2 q11EdgeS000G032082P02LogP2 q11EdgeS000G032082P02LogP3 q11EdgeS000G032082P02LogP2_exact hBridge19
theorem q11EdgeS000G032082P02LogP4_exact : (q11EdgeS000G032082P02LogY ^ 2) ^ (4 : Nat) = q11EdgeS000G032082P02LogP4 := by
  have hBridge1 : q11EdgeS000G032082P02LogP4 = N3.frac (43229379521552938284872584494743901705634565741192627173621894489207916420530749039841) (1464829027864540118432908146261126763808191055376519838020571855390970321881587725888941621503201) := rfl
  have hBridge2 : q11EdgeS000G032082P02LogP3 = N3.frac (16859094754235433329943546614040807224892024808367319343029213769) (1331497033521236804135717489759344164067016775301474360773795531924363849) := rfl
  have hBridge3 : q11EdgeS000G032082P02LogY = N3.frac (-50637513883) (1048874113893) := rfl
  have hInt4 : (1048874113893 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1048874113893 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1100136906794825935615449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-50637513883 : Int) * (-50637513883 : Int) * (1100136906794825935615449 : Int) = (2564157812251017737689 : Int) * 1048874113893 * 1048874113893 := rfl
  have hBridge8 : (q11EdgeS000G032082P02LogY * q11EdgeS000G032082P02LogY) = N3.frac (2564157812251017737689) (1100136906794825935615449) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G032082P02LogY ^ 2) = (q11EdgeS000G032082P02LogY * q11EdgeS000G032082P02LogY) := pow_two q11EdgeS000G032082P02LogY
  have hBridge10 : (q11EdgeS000G032082P02LogY ^ 2) = N3.frac (2564157812251017737689) (1100136906794825935615449) := hBridge9.trans hBridge8
  have hInt11 : (1331497033521236804135717489759344164067016775301474360773795531924363849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1100136906794825935615449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1464829027864540118432908146261126763808191055376519838020571855390970321881587725888941621503201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (16859094754235433329943546614040807224892024808367319343029213769 : Int) * (2564157812251017737689 : Int) * (1464829027864540118432908146261126763808191055376519838020571855390970321881587725888941621503201 : Int) = (43229379521552938284872584494743901705634565741192627173621894489207916420530749039841 : Int) * 1331497033521236804135717489759344164067016775301474360773795531924363849 * 1100136906794825935615449 := rfl
  have hBridge15 : (q11EdgeS000G032082P02LogP3 * (q11EdgeS000G032082P02LogY ^ 2)) = N3.frac (43229379521552938284872584494743901705634565741192627173621894489207916420530749039841) (1464829027864540118432908146261126763808191055376519838020571855390970321881587725888941621503201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1464829027864540118432908146261126763808191055376519838020571855390970321881587725888941621503201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1464829027864540118432908146261126763808191055376519838020571855390970321881587725888941621503201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (43229379521552938284872584494743901705634565741192627173621894489207916420530749039841 : Int) * 1464829027864540118432908146261126763808191055376519838020571855390970321881587725888941621503201 = (43229379521552938284872584494743901705634565741192627173621894489207916420530749039841 : Int) * 1464829027864540118432908146261126763808191055376519838020571855390970321881587725888941621503201 := rfl
  have hBridge19 : (q11EdgeS000G032082P02LogP3 * (q11EdgeS000G032082P02LogY ^ 2)) = q11EdgeS000G032082P02LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G032082P02LogY ^ 2) 3 q11EdgeS000G032082P02LogP3 q11EdgeS000G032082P02LogP4 q11EdgeS000G032082P02LogP3_exact hBridge19
theorem q11EdgeS000G032082P02LogP5_exact : (q11EdgeS000G032082P02LogY ^ 2) ^ (5 : Nat) = q11EdgeS000G032082P02LogP5 := by
  have hBridge1 : q11EdgeS000G032082P02LogP5 = N3.frac (110846951218954130123909322741147000469352109480084022280560177838631222752906224742150822764533496748267449) (1611512475698167055594754849958561769480267805024433021554839619481674842238369723602337552241057632018427072330458552249) := rfl
  have hBridge2 : q11EdgeS000G032082P02LogP4 = N3.frac (43229379521552938284872584494743901705634565741192627173621894489207916420530749039841) (1464829027864540118432908146261126763808191055376519838020571855390970321881587725888941621503201) := rfl
  have hBridge3 : q11EdgeS000G032082P02LogY = N3.frac (-50637513883) (1048874113893) := rfl
  have hInt4 : (1048874113893 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1048874113893 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1100136906794825935615449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-50637513883 : Int) * (-50637513883 : Int) * (1100136906794825935615449 : Int) = (2564157812251017737689 : Int) * 1048874113893 * 1048874113893 := rfl
  have hBridge8 : (q11EdgeS000G032082P02LogY * q11EdgeS000G032082P02LogY) = N3.frac (2564157812251017737689) (1100136906794825935615449) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G032082P02LogY ^ 2) = (q11EdgeS000G032082P02LogY * q11EdgeS000G032082P02LogY) := pow_two q11EdgeS000G032082P02LogY
  have hBridge10 : (q11EdgeS000G032082P02LogY ^ 2) = N3.frac (2564157812251017737689) (1100136906794825935615449) := hBridge9.trans hBridge8
  have hInt11 : (1464829027864540118432908146261126763808191055376519838020571855390970321881587725888941621503201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1100136906794825935615449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1611512475698167055594754849958561769480267805024433021554839619481674842238369723602337552241057632018427072330458552249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (43229379521552938284872584494743901705634565741192627173621894489207916420530749039841 : Int) * (2564157812251017737689 : Int) * (1611512475698167055594754849958561769480267805024433021554839619481674842238369723602337552241057632018427072330458552249 : Int) = (110846951218954130123909322741147000469352109480084022280560177838631222752906224742150822764533496748267449 : Int) * 1464829027864540118432908146261126763808191055376519838020571855390970321881587725888941621503201 * 1100136906794825935615449 := rfl
  have hBridge15 : (q11EdgeS000G032082P02LogP4 * (q11EdgeS000G032082P02LogY ^ 2)) = N3.frac (110846951218954130123909322741147000469352109480084022280560177838631222752906224742150822764533496748267449) (1611512475698167055594754849958561769480267805024433021554839619481674842238369723602337552241057632018427072330458552249) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1611512475698167055594754849958561769480267805024433021554839619481674842238369723602337552241057632018427072330458552249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1611512475698167055594754849958561769480267805024433021554839619481674842238369723602337552241057632018427072330458552249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (110846951218954130123909322741147000469352109480084022280560177838631222752906224742150822764533496748267449 : Int) * 1611512475698167055594754849958561769480267805024433021554839619481674842238369723602337552241057632018427072330458552249 = (110846951218954130123909322741147000469352109480084022280560177838631222752906224742150822764533496748267449 : Int) * 1611512475698167055594754849958561769480267805024433021554839619481674842238369723602337552241057632018427072330458552249 := rfl
  have hBridge19 : (q11EdgeS000G032082P02LogP4 * (q11EdgeS000G032082P02LogY ^ 2)) = q11EdgeS000G032082P02LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G032082P02LogY ^ 2) 4 q11EdgeS000G032082P02LogP4 q11EdgeS000G032082P02LogP5 q11EdgeS000G032082P02LogP4_exact hBridge19
theorem q11EdgeS000G032082P02LogP6_exact : (q11EdgeS000G032082P02LogY ^ 2) ^ (6 : Nat) = q11EdgeS000G032082P02LogP6 := by
  have hBridge1 : q11EdgeS000G032082P02LogP6 = N3.frac (284229075932288706151591424526707978536915758312841691848330977015537211493653365119808061058646499113129775917872120978299185361) (1772884350275853605665907739867165594198741898405546203381376582839469917650629093026417817508772430623383916287407794794932472602766163338094801) := rfl
  have hBridge2 : q11EdgeS000G032082P02LogP5 = N3.frac (110846951218954130123909322741147000469352109480084022280560177838631222752906224742150822764533496748267449) (1611512475698167055594754849958561769480267805024433021554839619481674842238369723602337552241057632018427072330458552249) := rfl
  have hBridge3 : q11EdgeS000G032082P02LogY = N3.frac (-50637513883) (1048874113893) := rfl
  have hInt4 : (1048874113893 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1048874113893 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1100136906794825935615449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-50637513883 : Int) * (-50637513883 : Int) * (1100136906794825935615449 : Int) = (2564157812251017737689 : Int) * 1048874113893 * 1048874113893 := rfl
  have hBridge8 : (q11EdgeS000G032082P02LogY * q11EdgeS000G032082P02LogY) = N3.frac (2564157812251017737689) (1100136906794825935615449) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G032082P02LogY ^ 2) = (q11EdgeS000G032082P02LogY * q11EdgeS000G032082P02LogY) := pow_two q11EdgeS000G032082P02LogY
  have hBridge10 : (q11EdgeS000G032082P02LogY ^ 2) = N3.frac (2564157812251017737689) (1100136906794825935615449) := hBridge9.trans hBridge8
  have hInt11 : (1611512475698167055594754849958561769480267805024433021554839619481674842238369723602337552241057632018427072330458552249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1100136906794825935615449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1772884350275853605665907739867165594198741898405546203381376582839469917650629093026417817508772430623383916287407794794932472602766163338094801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (110846951218954130123909322741147000469352109480084022280560177838631222752906224742150822764533496748267449 : Int) * (2564157812251017737689 : Int) * (1772884350275853605665907739867165594198741898405546203381376582839469917650629093026417817508772430623383916287407794794932472602766163338094801 : Int) = (284229075932288706151591424526707978536915758312841691848330977015537211493653365119808061058646499113129775917872120978299185361 : Int) * 1611512475698167055594754849958561769480267805024433021554839619481674842238369723602337552241057632018427072330458552249 * 1100136906794825935615449 := rfl
  have hBridge15 : (q11EdgeS000G032082P02LogP5 * (q11EdgeS000G032082P02LogY ^ 2)) = N3.frac (284229075932288706151591424526707978536915758312841691848330977015537211493653365119808061058646499113129775917872120978299185361) (1772884350275853605665907739867165594198741898405546203381376582839469917650629093026417817508772430623383916287407794794932472602766163338094801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1772884350275853605665907739867165594198741898405546203381376582839469917650629093026417817508772430623383916287407794794932472602766163338094801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1772884350275853605665907739867165594198741898405546203381376582839469917650629093026417817508772430623383916287407794794932472602766163338094801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (284229075932288706151591424526707978536915758312841691848330977015537211493653365119808061058646499113129775917872120978299185361 : Int) * 1772884350275853605665907739867165594198741898405546203381376582839469917650629093026417817508772430623383916287407794794932472602766163338094801 = (284229075932288706151591424526707978536915758312841691848330977015537211493653365119808061058646499113129775917872120978299185361 : Int) * 1772884350275853605665907739867165594198741898405546203381376582839469917650629093026417817508772430623383916287407794794932472602766163338094801 := rfl
  have hBridge19 : (q11EdgeS000G032082P02LogP5 * (q11EdgeS000G032082P02LogY ^ 2)) = q11EdgeS000G032082P02LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G032082P02LogY ^ 2) 5 q11EdgeS000G032082P02LogP5 q11EdgeS000G032082P02LogP6 q11EdgeS000G032082P02LogP5_exact hBridge19
def q11EdgeS000G032082P02LogPositive : QI := ⟨((1417999792111 : Rat) / 1099511627776), ((1417999792113 : Rat) / 1099511627776)⟩
theorem q11EdgeS000G032082P02LogPositive_exact : logPos q11EdgeS000G032082P02LogArgument q11EdgeS000G032082P02LogK = q11EdgeS000G032082P02LogPositive := by
  refine q11LogPos082_exact q11EdgeS000G032082P02LogArgument q11EdgeS000G032082P02LogK q11EdgeS000G032082P02LogDown q11EdgeS000G032082P02LogUp q11EdgeS000G032082P02LogY q11EdgeS000G032082P02LogH0 q11EdgeS000G032082P02LogP6 q11EdgeS000G032082P02LogPositive
    q11EdgeS000G032082P02LogDown_exact q11EdgeS000G032082P02LogUp_exact q11EdgeS000G032082P02LogY_exact q11EdgeS000G032082P02LogH0_exact q11EdgeS000G032082P02LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G032082P02LogDown = N3.frac (499118300005) (549755813888) := rfl
  have hBridge5 : q11EdgeS000G032082P02LogUp = N3.frac (998236600011) (1099511627776) := rfl
  have hBridge6 : q11EdgeS000G032082P02LogY = N3.frac (-50637513883) (1048874113893) := rfl
  have hBridge7 : q11EdgeS000G032082P02LogH0 = N3.frac (18815606216286237490043944387333248287314259140776687065007876689766199168246761225761812478494684063156166306966342131756) (18800978883145282315272139916183220643936457725285051918139795560619539826114313442027271442812339040214982510522016442905) := rfl
  have hBridge8 : q11EdgeS000G032082P02LogP6 = N3.frac (284229075932288706151591424526707978536915758312841691848330977015537211493653365119808061058646499113129775917872120978299185361) (1772884350275853605665907739867165594198741898405546203381376582839469917650629093026417817508772430623383916287407794794932472602766163338094801) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (549755813888 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 549755813887 rfl
  have hInt11 : (0 : Int) * 549755813888 < (499118300005 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 499118300004 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS000G032082P02LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1048874113893 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1048874113892 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-50637513883 : Int) * 1 < (0 : Int) * 1048874113893 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 50637513882 rfl
  have hBridge16 : q11EdgeS000G032082P02LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS000G032082P02LogY) = N3.frac (50637513883) (1048874113893) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-50637513883) (1048874113893))
  have hInt18 : (1048874113893 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (18800978883145282315272139916183220643936457725285051918139795560619539826114313442027271442812339040214982510522016442905 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (19719860066380012781214389215736590843543756960005613251477378041544995001217073812830413160120375734692179872946272545419557701779165 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-50637513883 : Int) * (18815606216286237490043944387333248287314259140776687065007876689766199168246761225761812478494684063156166306966342131756 : Int) * (19719860066380012781214389215736590843543756960005613251477378041544995001217073812830413160120375734692179872946272545419557701779165 : Int) = (-952775520994255451603935308193667289496361770024939142657082879382387994406238424339299876631017203189769220166064989310522265168548 : Int) * 1048874113893 * 18800978883145282315272139916183220643936457725285051918139795560619539826114313442027271442812339040214982510522016442905 := rfl
  have hBridge22 : (q11EdgeS000G032082P02LogY * q11EdgeS000G032082P02LogH0) = N3.frac (-952775520994255451603935308193667289496361770024939142657082879382387994406238424339299876631017203189769220166064989310522265168548) (19719860066380012781214389215736590843543756960005613251477378041544995001217073812830413160120375734692179872946272545419557701779165) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (19719860066380012781214389215736590843543756960005613251477378041544995001217073812830413160120375734692179872946272545419557701779165 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (19719860066380012781214389215736590843543756960005613251477378041544995001217073812830413160120375734692179872946272545419557701779165 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-952775520994255451603935308193667289496361770024939142657082879382387994406238424339299876631017203189769220166064989310522265168548 : Int) * (19719860066380012781214389215736590843543756960005613251477378041544995001217073812830413160120375734692179872946272545419557701779165 : Int) = (-1905551041988510903207870616387334578992723540049878285314165758764775988812476848678599753262034406379538440332129978621044530337096 : Int) * 1 * 19719860066380012781214389215736590843543756960005613251477378041544995001217073812830413160120375734692179872946272545419557701779165 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS000G032082P02LogY * q11EdgeS000G032082P02LogH0)) = N3.frac (-1905551041988510903207870616387334578992723540049878285314165758764775988812476848678599753262034406379538440332129978621044530337096) (19719860066380012781214389215736590843543756960005613251477378041544995001217073812830413160120375734692179872946272545419557701779165) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (1048874113893 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1772884350275853605665907739867165594198741898405546203381376582839469917650629093026417817508772430623383916287407794794932472602766163338094801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1859532501930352980757018024852663662140702230025529903628311723664289319741633270302090253979500663924289622801102941079475974847997858951927487369705170293 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (50637513883 : Int) * (284229075932288706151591424526707978536915758312841691848330977015537211493653365119808061058646499113129775917872120978299185361 : Int) * (1859532501930352980757018024852663662140702230025529903628311723664289319741633270302090253979500663924289622801102941079475974847997858951927487369705170293 : Int) = (14392653778473530525715318262014921967449937739567993828151067779003219453712979442643948650152523776030456215621928593857280540445227866763 : Int) * 1048874113893 * 1772884350275853605665907739867165594198741898405546203381376582839469917650629093026417817508772430623383916287407794794932472602766163338094801 := rfl
  have hBridge32 : ((-q11EdgeS000G032082P02LogY) * q11EdgeS000G032082P02LogP6) = N3.frac (14392653778473530525715318262014921967449937739567993828151067779003219453712979442643948650152523776030456215621928593857280540445227866763) (1859532501930352980757018024852663662140702230025529903628311723664289319741633270302090253979500663924289622801102941079475974847997858951927487369705170293) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (1048874113893 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1048874113893 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (1100136906794825935615449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-50637513883 : Int) * (-50637513883 : Int) * (1100136906794825935615449 : Int) = (2564157812251017737689 : Int) * 1048874113893 * 1048874113893 := rfl
  have hBridge37 : (q11EdgeS000G032082P02LogY * q11EdgeS000G032082P02LogY) = N3.frac (2564157812251017737689) (1100136906794825935615449) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS000G032082P02LogY ^ 2) = (q11EdgeS000G032082P02LogY * q11EdgeS000G032082P02LogY) := pow_two q11EdgeS000G032082P02LogY
  have hBridge39 : (q11EdgeS000G032082P02LogY ^ 2) = N3.frac (2564157812251017737689) (1100136906794825935615449) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1100136906794825935615449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (1100136906794825935615449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 1100136906794825935615449 - (2564157812251017737689 : Int) * 1) * (1100136906794825935615449 : Int) = (1097572748982574917877760 : Int) * 1 * 1100136906794825935615449 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS000G032082P02LogY ^ 2)) = N3.frac (1097572748982574917877760) (1100136906794825935615449) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (1859532501930352980757018024852663662140702230025529903628311723664289319741633270302090253979500663924289622801102941079475974847997858951927487369705170293 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (1100136906794825935615449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (1855198373366435393643159417384339644399723786125748913559191149675349451996934264065708306544717165292824927160957846696493787720455152571308408901541560320 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (1097572748982574917877760 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (14392653778473530525715318262014921967449937739567993828151067779003219453712979442643948650152523776030456215621928593857280540445227866763 : Int) * 1100136906794825935615449 * (1855198373366435393643159417384339644399723786125748913559191149675349451996934264065708306544717165292824927160957846696493787720455152571308408901541560320 : Int) = (14392653778473530525715318262014921967449937739567993828151067779003219453712979442643948650152523776030456215621928593857280540445227866763 : Int) * 1859532501930352980757018024852663662140702230025529903628311723664289319741633270302090253979500663924289622801102941079475974847997858951927487369705170293 * (1097572748982574917877760 : Int) := rfl
  have hBridge50 : (((-q11EdgeS000G032082P02LogY) * q11EdgeS000G032082P02LogP6) / ((1 : Rat) - (q11EdgeS000G032082P02LogY ^ 2))) = N3.frac (14392653778473530525715318262014921967449937739567993828151067779003219453712979442643948650152523776030456215621928593857280540445227866763) (1855198373366435393643159417384339644399723786125748913559191149675349451996934264065708306544717165292824927160957846696493787720455152571308408901541560320) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (1855198373366435393643159417384339644399723786125748913559191149675349451996934264065708306544717165292824927160957846696493787720455152571308408901541560320 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (927599186683217696821579708692169822199861893062874456779595574837674725998467132032854153272358582646412463580478923348246893860227576285654204450770780160 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (14392653778473530525715318262014921967449937739567993828151067779003219453712979442643948650152523776030456215621928593857280540445227866763 : Int) * (927599186683217696821579708692169822199861893062874456779595574837674725998467132032854153272358582646412463580478923348246893860227576285654204450770780160 : Int) = (14392653778473530525715318262014921967449937739567993828151067779003219453712979442643948650152523776030456215621928593857280540445227866763 : Int) * 1 * 1855198373366435393643159417384339644399723786125748913559191149675349451996934264065708306544717165292824927160957846696493787720455152571308408901541560320 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS000G032082P02LogY) * q11EdgeS000G032082P02LogP6) / ((1 : Rat) - (q11EdgeS000G032082P02LogY ^ 2)))) = N3.frac (14392653778473530525715318262014921967449937739567993828151067779003219453712979442643948650152523776030456215621928593857280540445227866763) (927599186683217696821579708692169822199861893062874456779595574837674725998467132032854153272358582646412463580478923348246893860227576285654204450770780160) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge61 : (q11EdgeS000G032082P02LogK : Rat) = (2 : Rat) := by simp only [q11EdgeS000G032082P02LogK, Int.cast_ofNat]
  have hBridge62 : (q11EdgeS000G032082P02LogK : Rat) = N3.frac (2) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (2 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS000G032082P02LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((998236600011 : Int) * 549755813888 - (499118300005 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := rfl
  have hBridge71 : (q11EdgeS000G032082P02LogUp - q11EdgeS000G032082P02LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (998236600010 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (499118300005 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 549755813888 * (998236600010 : Int) = (1 : Int) * 1099511627776 * (499118300005 : Int) := rfl
  have hBridge77 : ((q11EdgeS000G032082P02LogUp - q11EdgeS000G032082P02LogDown) / q11EdgeS000G032082P02LogDown) = N3.frac (1) (998236600010) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (19719860066380012781214389215736590843543756960005613251477378041544995001217073812830413160120375734692179872946272545419557701779165 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (927599186683217696821579708692169822199861893062874456779595574837674725998467132032854153272358582646412463580478923348246893860227576285654204450770780160 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (6493194306782523877751057960845188755399033251440121197457169023863723081989269924229979072906510078524887245063352463437728257021593033999579431155395461120 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-1905551041988510903207870616387334578992723540049878285314165758764775988812476848678599753262034406379538440332129978621044530337096 : Int) * 927599186683217696821579708692169822199861893062874456779595574837674725998467132032854153272358582646412463580478923348246893860227576285654204450770780160 - (14392653778473530525715318262014921967449937739567993828151067779003219453712979442643948650152523776030456215621928593857280540445227866763 : Int) * 19719860066380012781214389215736590843543756960005613251477378041544995001217073812830413160120375734692179872946272545419557701779165) * (6493194306782523877751057960845188755399033251440121197457169023863723081989269924229979072906510078524887245063352463437728257021593033999579431155395461120 : Int) = (-627444268644582087265246149098395024398347216275049284960435767498499848269043872313016088013286936031939668802598184427084556360051408084011422467511482829 : Int) * 19719860066380012781214389215736590843543756960005613251477378041544995001217073812830413160120375734692179872946272545419557701779165 * 927599186683217696821579708692169822199861893062874456779595574837674725998467132032854153272358582646412463580478923348246893860227576285654204450770780160 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS000G032082P02LogY * q11EdgeS000G032082P02LogH0)) - ((2 : Rat) * (((-q11EdgeS000G032082P02LogY) * q11EdgeS000G032082P02LogP6) / ((1 : Rat) - (q11EdgeS000G032082P02LogY ^ 2))))) = N3.frac (-627444268644582087265246149098395024398347216275049284960435767498499848269043872313016088013286936031939668802598184427084556360051408084011422467511482829) (6493194306782523877751057960845188755399033251440121197457169023863723081989269924229979072906510078524887245063352463437728257021593033999579431155395461120) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (2 : Int) * (693147180559945309417 : Int) * (500000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS000G032082P02LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (6493194306782523877751057960845188755399033251440121197457169023863723081989269924229979072906510078524887245063352463437728257021593033999579431155395461120 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (619239264181377780699830814442175746478942227500927085633961584459659870337416641638753802576685912945259785181365248054287744238051703834493582835712000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-627444268644582087265246149098395024398347216275049284960435767498499848269043872313016088013286936031939668802598184427084556360051408084011422467511482829 : Int) * 500000000000000000000 + (693147180559945309417 : Int) * 6493194306782523877751057960845188755399033251440121197457169023863723081989269924229979072906510078524887245063352463437728257021593033999579431155395461120) * (619239264181377780699830814442175746478942227500927085633961584459659870337416641638753802576685912945259785181365248054287744238051703834493582835712000000000000000000000 : Int) = (798610151720410146852346543785610641891085882816716596160078472267795085357568660749130674254304156112900716164699467570573381364397933000939732919837392782555466248671683 : Int) * 6493194306782523877751057960845188755399033251440121197457169023863723081989269924229979072906510078524887245063352463437728257021593033999579431155395461120 * 500000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS000G032082P02LogY * q11EdgeS000G032082P02LogH0)) - ((2 : Rat) * (((-q11EdgeS000G032082P02LogY) * q11EdgeS000G032082P02LogP6) / ((1 : Rat) - (q11EdgeS000G032082P02LogY ^ 2))))) + ((q11EdgeS000G032082P02LogK : Rat) * L2.lo)) = N3.frac (798610151720410146852346543785610641891085882816716596160078472267795085357568660749130674254304156112900716164699467570573381364397933000939732919837392782555466248671683) (619239264181377780699830814442175746478942227500927085633961584459659870337416641638753802576685912945259785181365248054287744238051703834493582835712000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (19719860066380012781214389215736590843543756960005613251477378041544995001217073812830413160120375734692179872946272545419557701779165 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (927599186683217696821579708692169822199861893062874456779595574837674725998467132032854153272358582646412463580478923348246893860227576285654204450770780160 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (6493194306782523877751057960845188755399033251440121197457169023863723081989269924229979072906510078524887245063352463437728257021593033999579431155395461120 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-1905551041988510903207870616387334578992723540049878285314165758764775988812476848678599753262034406379538440332129978621044530337096 : Int) * 927599186683217696821579708692169822199861893062874456779595574837674725998467132032854153272358582646412463580478923348246893860227576285654204450770780160 + (14392653778473530525715318262014921967449937739567993828151067779003219453712979442643948650152523776030456215621928593857280540445227866763 : Int) * 19719860066380012781214389215736590843543756960005613251477378041544995001217073812830413160120375734692179872946272545419557701779165) * (6493194306782523877751057960845188755399033251440121197457169023863723081989269924229979072906510078524887245063352463437728257021593033999579431155395461120 : Int) = (-627444268644581885768093250468967664383891548066141740661307413546586254154094966267943736031574739016658566667265320000697537653051094082083856234321348147 : Int) * 19719860066380012781214389215736590843543756960005613251477378041544995001217073812830413160120375734692179872946272545419557701779165 * 927599186683217696821579708692169822199861893062874456779595574837674725998467132032854153272358582646412463580478923348246893860227576285654204450770780160 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS000G032082P02LogY * q11EdgeS000G032082P02LogH0)) + ((2 : Rat) * (((-q11EdgeS000G032082P02LogY) * q11EdgeS000G032082P02LogP6) / ((1 : Rat) - (q11EdgeS000G032082P02LogY ^ 2))))) = N3.frac (-627444268644581885768093250468967664383891548066141740661307413546586254154094966267943736031574739016658566667265320000697537653051094082083856234321348147) (6493194306782523877751057960845188755399033251440121197457169023863723081989269924229979072906510078524887245063352463437728257021593033999579431155395461120) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (6493194306782523877751057960845188755399033251440121197457169023863723081989269924229979072906510078524887245063352463437728257021593033999579431155395461120 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (998236600010 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (1298638861356504775550211592169037751079806650288024239491433804772744616397853984845995814581302015704977449012670492687545651404318606799915886231079092224 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-627444268644581885768093250468967664383891548066141740661307413546586254154094966267943736031574739016658566667265320000697537653051094082083856234321348147 : Int) * 998236600010 + (1 : Int) * 6493194306782523877751057960845188755399033251440121197457169023863723081989269924229979072906510078524887245063352463437728257021593033999579431155395461120) * (1298638861356504775550211592169037751079806650288024239491433804772744616397853984845995814581302015704977449012670492687545651404318606799915886231079092224 : Int) = (-125488853727615444227152624457901649794340620071234566542938784639943510352781013869124709130570825183680359346323696163755451071125859009523821210038344407 : Int) * 6493194306782523877751057960845188755399033251440121197457169023863723081989269924229979072906510078524887245063352463437728257021593033999579431155395461120 * 998236600010 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS000G032082P02LogY * q11EdgeS000G032082P02LogH0)) + ((2 : Rat) * (((-q11EdgeS000G032082P02LogY) * q11EdgeS000G032082P02LogP6) / ((1 : Rat) - (q11EdgeS000G032082P02LogY ^ 2))))) + ((q11EdgeS000G032082P02LogUp - q11EdgeS000G032082P02LogDown) / q11EdgeS000G032082P02LogDown)) = N3.frac (-125488853727615444227152624457901649794340620071234566542938784639943510352781013869124709130570825183680359346323696163755451071125859009523821210038344407) (1298638861356504775550211592169037751079806650288024239491433804772744616397853984845995814581302015704977449012670492687545651404318606799915886231079092224) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (2 : Int) * (693147180559945309418 : Int) * (250000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS000G032082P02LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (250000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (1298638861356504775550211592169037751079806650288024239491433804772744616397853984845995814581302015704977449012670492687545651404318606799915886231079092224 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (619239264181377780699830814442175746478942227500927085633961584459659870337416641638753802576685912945259785181365248054287744238051703834493582835712000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-125488853727615444227152624457901649794340620071234566542938784639943510352781013869124709130570825183680359346323696163755451071125859009523821210038344407 : Int) * 250000000000000000000 + (346573590279972654709 : Int) * 1298638861356504775550211592169037751079806650288024239491433804772744616397853984845995814581302015704977449012670492687545651404318606799915886231079092224) * (619239264181377780699830814442175746478942227500927085633961584459659870337416641638753802576685912945259785181365248054287744238051703834493582835712000000000000000000000 : Int) = (798610151721030499229519911803041121244241613239744286070637164322702172578719358554069943179437989994469417929454022678200971114167984762878569297111233387528225386999357 : Int) * 1298638861356504775550211592169037751079806650288024239491433804772744616397853984845995814581302015704977449012670492687545651404318606799915886231079092224 * 250000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS000G032082P02LogY * q11EdgeS000G032082P02LogH0)) + ((2 : Rat) * (((-q11EdgeS000G032082P02LogY) * q11EdgeS000G032082P02LogP6) / ((1 : Rat) - (q11EdgeS000G032082P02LogY ^ 2))))) + ((q11EdgeS000G032082P02LogUp - q11EdgeS000G032082P02LogDown) / q11EdgeS000G032082P02LogDown)) + ((q11EdgeS000G032082P02LogK : Rat) * L2.hi)) = N3.frac (798610151721030499229519911803041121244241613239744286070637164322702172578719358554069943179437989994469417929454022678200971114167984762878569297111233387528225386999357) (619239264181377780699830814442175746478942227500927085633961584459659870337416641638753802576685912945259785181365248054287744238051703834493582835712000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (619239264181377780699830814442175746478942227500927085633961584459659870337416641638753802576685912945259785181365248054287744238051703834493582835712000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (1417999792111 : Int) * 619239264181377780699830814442175746478942227500927085633961584459659870337416641638753802576685912945259785181365248054287744238051703834493582835712000000000000000000000 ≤ (798610151720410146852346543785610641891085882816716596160078472267795085357568660749130674254304156112900716164699467570573381364397933000939732919837392782555466248671683 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 384185778056108111087389094149735084528178018915290705900784079687167913416308811431016970176868153260427126221694129893140995091792268361931192911402712083630573127467008 rfl
  have hInt115 : (798610151720410146852346543785610641891085882816716596160078472267795085357568660749130674254304156112900716164699467570573381364397933000939732919837392782555466248671683 : Int) * 1099511627776 < ((1417999792111 : Int)+1) * 619239264181377780699830814442175746478942227500927085633961584459659870337416641638753802576685912945259785181365248054287744238051703834493582835712000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 235053486125269669612441720292440661950764208585636379733177504772491956921107830207736832399817759684832658959671118161146749146259435472562389924309287916369426872532991 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS000G032082P02LogY * q11EdgeS000G032082P02LogH0)) - ((2 : Rat) * (((-q11EdgeS000G032082P02LogY) * q11EdgeS000G032082P02LogP6) / ((1 : Rat) - (q11EdgeS000G032082P02LogY ^ 2))))) + ((q11EdgeS000G032082P02LogK : Rat) * L2.lo))) = N3.frac (1417999792111) 1099511627776 := root129_rdn_cert (1417999792111 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (619239264181377780699830814442175746478942227500927085633961584459659870337416641638753802576685912945259785181365248054287744238051703834493582835712000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((1417999792113 : Int)-1) * 619239264181377780699830814442175746478942227500927085633961584459659870337416641638753802576685912945259785181365248054287744238051703834493582835712000000000000000000000 < (798610151721030499229519911803041121244241613239744286070637164322702172578719358554069943179437989994469417929454022678200971114167984762878569297111233387528225386999357 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 447031165895331304988842574211776057894656199293722971143232334193720282385937878489578737375365922055532052538634961216055385318887391455120946952453712404270563335340031 rfl
  have hInt119 : (798610151721030499229519911803041121244241613239744286070637164322702172578719358554069943179437989994469417929454022678200971114167984762878569297111233387528225386999357 : Int) * 1099511627776 ≤ (1417999792113 : Int) * 619239264181377780699830814442175746478942227500927085633961584459659870337416641638753802576685912945259785181365248054287744238051703834493582835712000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 172208098286046475710988240230399688584286028207204114490729250265939587951478763149175065201319990889727732642730286838232358919164312379372635883258287595729436664659968 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS000G032082P02LogY * q11EdgeS000G032082P02LogH0)) + ((2 : Rat) * (((-q11EdgeS000G032082P02LogY) * q11EdgeS000G032082P02LogP6) / ((1 : Rat) - (q11EdgeS000G032082P02LogY ^ 2))))) + ((q11EdgeS000G032082P02LogUp - q11EdgeS000G032082P02LogDown) / q11EdgeS000G032082P02LogDown)) + ((q11EdgeS000G032082P02LogK : Rat) * L2.hi))) = N3.frac (1417999792113) 1099511627776 := root129_rup_cert (1417999792113 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS000G032082P02LogPositive.lo = N3.frac (1417999792111) (1099511627776) := rfl
  have hBridge122 : q11EdgeS000G032082P02LogPositive.hi = N3.frac (1417999792113) (1099511627776) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (1417999792111 : Int) * 1099511627776 = (1417999792111 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS000G032082P02LogY * q11EdgeS000G032082P02LogH0)) - ((2 : Rat) * (((-q11EdgeS000G032082P02LogY) * q11EdgeS000G032082P02LogP6) / ((1 : Rat) - (q11EdgeS000G032082P02LogY ^ 2))))) + ((q11EdgeS000G032082P02LogK : Rat) * L2.lo))) = q11EdgeS000G032082P02LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (1417999792113 : Int) * 1099511627776 = (1417999792113 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS000G032082P02LogY * q11EdgeS000G032082P02LogH0)) + ((2 : Rat) * (((-q11EdgeS000G032082P02LogY) * q11EdgeS000G032082P02LogP6) / ((1 : Rat) - (q11EdgeS000G032082P02LogY ^ 2))))) + ((q11EdgeS000G032082P02LogUp - q11EdgeS000G032082P02LogDown) / q11EdgeS000G032082P02LogDown)) + ((q11EdgeS000G032082P02LogK : Rat) * L2.hi))) = q11EdgeS000G032082P02LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS000G032082P02LogValue : QI := ⟨((1417999792111 : Rat) / 1099511627776), ((1417999792113 : Rat) / 1099511627776)⟩
theorem q11EdgeS000G032082P02LogValue_exact : logI q11EdgeS000G032082P02LogArgument = q11EdgeS000G032082P02LogValue := by
  refine q11LogI082_exact q11EdgeS000G032082P02LogArgument q11EdgeS000G032082P02LogK q11EdgeS000G032082P02LogPositive q11EdgeS000G032082P02LogValue q11EdgeS000G032082P02LogK_exact q11EdgeS000G032082P02LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G032082P02LogArgument = N3.frac (82674885550633924303957734805441) (22765644434153587466271376562500) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (22765644434153587466271376562500 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 22765644434153587466271376562499 rfl
  have hInt7 : (0 : Int) * 22765644434153587466271376562500 < (82674885550633924303957734805441 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 82674885550633924303957734805440 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS000G032082P02LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS000G032082P02LogPositive.lo = N3.frac (1417999792111) (1099511627776) := rfl
  have hBridge10 : q11EdgeS000G032082P02LogPositive.hi = N3.frac (1417999792113) (1099511627776) := rfl
  have hBridge11 : q11EdgeS000G032082P02LogValue.lo = N3.frac (1417999792111) (1099511627776) := rfl
  have hBridge12 : q11EdgeS000G032082P02LogValue.hi = N3.frac (1417999792113) (1099511627776) := rfl
  have hInt13 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1417999792111 : Int) * 1099511627776 = (1417999792111 : Int) * 1099511627776 := rfl
  have hBridge16 : q11EdgeS000G032082P02LogPositive.lo = q11EdgeS000G032082P02LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1417999792113 : Int) * 1099511627776 = (1417999792113 : Int) * 1099511627776 := rfl
  have hBridge20 : q11EdgeS000G032082P02LogPositive.hi = q11EdgeS000G032082P02LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS000G032082P02AtanMagnitude : Rat := ((9088496309571271 : Rat) / 272250585937500)
def q11EdgeS000G032082P02AtanReduced : Rat := ((272250585937500 : Rat) / 9088496309571271)
def q11EdgeS000G032082P02AtanRatio : Rat := ((272250585937500 : Rat) / 9088496309571271)
def q11EdgeS000G032082P02AtanDown : Rat := ((16468218433 : Rat) / 549755813888)
def q11EdgeS000G032082P02AtanUp : Rat := ((32936436867 : Rat) / 1099511627776)
def q11EdgeS000G032082P02AtanIndex : Nat := 0
theorem q11EdgeS000G032082P02AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS000G032082P02AtanArgument = q11EdgeS000G032082P02AtanMagnitude := by
  have hBridge1 : q11EdgeS000G032082P02AtanArgument = N3.frac (9088496309571271) (272250585937500) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (272250585937500 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 272250585937499 rfl
  have hInt5 : (0 : Int) * 272250585937500 ≤ (9088496309571271 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 9088496309571271 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS000G032082P02AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS000G032082P02AtanMagnitude = N3.frac (9088496309571271) (272250585937500) := rfl
  have hInt8 : (272250585937500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (272250585937500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (9088496309571271 : Int) * 272250585937500 = (9088496309571271 : Int) * 272250585937500 := rfl
  have hBridge11 : q11EdgeS000G032082P02AtanArgument = q11EdgeS000G032082P02AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS000G032082P02AtanReduced_exact : q11AtanPArg082 q11EdgeS000G032082P02AtanMagnitude = q11EdgeS000G032082P02AtanReduced := by
  have hBridge1 : q11EdgeS000G032082P02AtanMagnitude = N3.frac (9088496309571271) (272250585937500) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (272250585937500 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 272250585937499 rfl
  have hInt5 : (1 : Int) * 272250585937500 < (9088496309571271 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 8816245723633770 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS000G032082P02AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (272250585937500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (9088496309571271 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (9088496309571271 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 272250585937500 * (9088496309571271 : Int) = (272250585937500 : Int) * 1 * (9088496309571271 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS000G032082P02AtanMagnitude) = N3.frac (272250585937500) (9088496309571271) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS000G032082P02AtanReduced = N3.frac (272250585937500) (9088496309571271) := rfl
  have hInt14 : (9088496309571271 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9088496309571271 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (272250585937500 : Int) * 9088496309571271 = (272250585937500 : Int) * 9088496309571271 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS000G032082P02AtanMagnitude) = q11EdgeS000G032082P02AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS000G032082P02AtanIndex_exact : atIdx q11EdgeS000G032082P02AtanReduced = q11EdgeS000G032082P02AtanIndex := by
  have hBridge1 : q11EdgeS000G032082P02AtanReduced = N3.frac (272250585937500) (9088496309571271) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (9088496309571271 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 9088496309571270 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (272250585937500 : Int) * 8 < (1 : Int) * 9088496309571271 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6910491622071270 rfl
  have hBridge13 : q11EdgeS000G032082P02AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS000G032082P02AtanIndex]
theorem q11EdgeS000G032082P02AtanRatio_exact : (q11EdgeS000G032082P02AtanReduced - (q11EdgeS000G032082P02AtanIndex : Rat) / 4) / (1 + q11EdgeS000G032082P02AtanReduced * ((q11EdgeS000G032082P02AtanIndex : Rat) / 4)) = q11EdgeS000G032082P02AtanRatio := by
  have hBridge1 : q11EdgeS000G032082P02AtanReduced = N3.frac (272250585937500) (9088496309571271) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS000G032082P02AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS000G032082P02AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS000G032082P02AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS000G032082P02AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (9088496309571271 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9088496309571271 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((272250585937500 : Int) * 1 - (0 : Int) * 9088496309571271) * (9088496309571271 : Int) = (272250585937500 : Int) * 9088496309571271 * 1 := rfl
  have hBridge16 : (q11EdgeS000G032082P02AtanReduced - ((q11EdgeS000G032082P02AtanIndex : Rat) / (4 : Rat))) = N3.frac (272250585937500) (9088496309571271) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (9088496309571271 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (272250585937500 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 9088496309571271 * 1 := rfl
  have hBridge22 : (q11EdgeS000G032082P02AtanReduced * ((q11EdgeS000G032082P02AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS000G032082P02AtanReduced * ((q11EdgeS000G032082P02AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (9088496309571271 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (9088496309571271 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (272250585937500 : Int) * 1 * (9088496309571271 : Int) = (272250585937500 : Int) * 9088496309571271 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS000G032082P02AtanReduced - ((q11EdgeS000G032082P02AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS000G032082P02AtanReduced * ((q11EdgeS000G032082P02AtanIndex : Rat) / (4 : Rat))))) = N3.frac (272250585937500) (9088496309571271) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS000G032082P02AtanRatio = N3.frac (272250585937500) (9088496309571271) := rfl
  have hInt35 : (9088496309571271 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (9088496309571271 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (272250585937500 : Int) * 9088496309571271 = (272250585937500 : Int) * 9088496309571271 := rfl
  have hBridge38 : ((q11EdgeS000G032082P02AtanReduced - ((q11EdgeS000G032082P02AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS000G032082P02AtanReduced * ((q11EdgeS000G032082P02AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS000G032082P02AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS000G032082P02AtanDown_exact : rdn q11EdgeS000G032082P02AtanRatio = q11EdgeS000G032082P02AtanDown := by
  have hBridge1 : q11EdgeS000G032082P02AtanRatio = N3.frac (272250585937500) (9088496309571271) := rfl
  have hInt2 : 0 < (9088496309571271 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (32936436866 : Int) * 9088496309571271 ≤ (272250585937500 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 42241181123314 rfl
  have hInt4 : (272250585937500 : Int) * 1099511627776 < ((32936436866 : Int)+1) * 9088496309571271 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 9046255128447956 rfl
  have hBridge5 : (rdn q11EdgeS000G032082P02AtanRatio) = N3.frac (32936436866) 1099511627776 := root129_rdn_cert (32936436866 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS000G032082P02AtanDown = N3.frac (16468218433) (549755813888) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (32936436866 : Int) * 549755813888 = (16468218433 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS000G032082P02AtanRatio) = q11EdgeS000G032082P02AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS000G032082P02AtanUp_exact : rup q11EdgeS000G032082P02AtanRatio = q11EdgeS000G032082P02AtanUp := by
  have hBridge1 : q11EdgeS000G032082P02AtanRatio = N3.frac (272250585937500) (9088496309571271) := rfl
  have hInt2 : 0 < (9088496309571271 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((32936436867 : Int)-1) * 9088496309571271 < (272250585937500 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 42241181123313 rfl
  have hInt4 : (272250585937500 : Int) * 1099511627776 ≤ (32936436867 : Int) * 9088496309571271 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 9046255128447957 rfl
  have hBridge5 : (rup q11EdgeS000G032082P02AtanRatio) = N3.frac (32936436867) 1099511627776 := root129_rup_cert (32936436867 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS000G032082P02AtanUp = N3.frac (32936436867) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (32936436867 : Int) * 1099511627776 = (32936436867 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS000G032082P02AtanRatio) = q11EdgeS000G032082P02AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS000G032082P02AtanH0 : Rat := ((8735176731964966667223058266350093264962581713221362183161123337490961237754640259144372238379556319206052618000569237317 : Rat) / (3465 * 2 ^ 390))
def q11EdgeS000G032082P02AtanH1 : Rat := ((9631787539563873864094164991855500748360177090292518126584750980985898162296927482955285975721787 : Rat) / (3465 * 2 ^ 312))
def q11EdgeS000G032082P02AtanH2 : Rat := ((19119386960891418357461379906692693297443417763089130242836650624339604037 : Rat) / (3465 * 2 ^ 234))
def q11EdgeS000G032082P02AtanH3 : Rat := ((9036734644916396583756085256620363709407202613055 : Rat) / (693 * 2 ^ 156))
def q11EdgeS000G032082P02AtanH4 : Rat := ((3322105183975017221662583 : Rat) / (99 * 2 ^ 78))
def q11EdgeS000G032082P02AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS000G032082P02AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS000G032082P02AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS000G032082P02AtanP1 : Rat := ((271202218357000975489 : Rat) / (1 * 2 ^ 78))
def q11EdgeS000G032082P02AtanP2 : Rat := ((73550643241758436889010565704097578789121 : Rat) / (1 * 2 ^ 156))
def q11EdgeS000G032082P02AtanP3 : Rat := ((19947097608749249689663872473458609436429933222537232420855169 : Rat) / (1 * 2 ^ 234))
def q11EdgeS000G032082P02AtanP4 : Rat := ((5409697121276426026170435289677954003901546722014931714162352583432454320587952641 : Rat) / (1 * 2 ^ 312))
def q11EdgeS000G032082P02AtanP5 : Rat := ((1467121859929648878806067324748526872946859996691604401674612966304594453731681272709489566858333816449 : Rat) / (1 * 2 ^ 390))
def q11EdgeS000G032082P02AtanP6 : Rat := ((397886703012970035049539320976147952762825272495995558591132034847688293579798445512625730801160232281066941423489274018561 : Rat) / (1 * 2 ^ 468))
theorem q11EdgeS000G032082P02AtanH6_exact : hsum (-q11EdgeS000G032082P02AtanDown ^ 2) 6 0 = q11EdgeS000G032082P02AtanH6 := by
  have hBridge1 : q11EdgeS000G032082P02AtanDown = N3.frac (16468218433) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (16468218433 : Int) * (16468218433 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (271202218357000975489 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS000G032082P02AtanDown * q11EdgeS000G032082P02AtanDown) = N3.frac (271202218357000975489) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G032082P02AtanDown ^ 2) = (q11EdgeS000G032082P02AtanDown * q11EdgeS000G032082P02AtanDown) := pow_two q11EdgeS000G032082P02AtanDown
  have hBridge8 : (q11EdgeS000G032082P02AtanDown ^ 2) = N3.frac (271202218357000975489) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G032082P02AtanDown ^ 2)) = N3.frac (-271202218357000975489) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (271202218357000975489) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G032082P02AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS000G032082P02AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS000G032082P02AtanH5_exact : hsum (-q11EdgeS000G032082P02AtanDown ^ 2) 5 1 = q11EdgeS000G032082P02AtanH5 := by
  have hBridge1 : q11EdgeS000G032082P02AtanDown = N3.frac (16468218433) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (16468218433 : Int) * (16468218433 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (271202218357000975489 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS000G032082P02AtanDown * q11EdgeS000G032082P02AtanDown) = N3.frac (271202218357000975489) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G032082P02AtanDown ^ 2) = (q11EdgeS000G032082P02AtanDown * q11EdgeS000G032082P02AtanDown) := pow_two q11EdgeS000G032082P02AtanDown
  have hBridge8 : (q11EdgeS000G032082P02AtanDown ^ 2) = N3.frac (271202218357000975489) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G032082P02AtanDown ^ 2)) = N3.frac (-271202218357000975489) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (271202218357000975489) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G032082P02AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G032082P02AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-271202218357000975489 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS000G032082P02AtanDown ^ 2)) * q11EdgeS000G032082P02AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS000G032082P02AtanDown ^ 2)) * q11EdgeS000G032082P02AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS000G032082P02AtanDown ^ 2)) * q11EdgeS000G032082P02AtanH6)) = q11EdgeS000G032082P02AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G032082P02AtanDown ^ 2) 5 0 q11EdgeS000G032082P02AtanH6 q11EdgeS000G032082P02AtanH5 q11EdgeS000G032082P02AtanH6_exact hBridge33
private theorem root158SharedFracBridge_02d192b8e43aba66 : q11EdgeS000G032082P02AtanH4 = N3.frac (3322105183975017221662583) (((99 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS000G032082P02AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G032082P02AtanH4_exact : hsum (-q11EdgeS000G032082P02AtanDown ^ 2) 4 2 = q11EdgeS000G032082P02AtanH4 := by
  have hBridge1 : q11EdgeS000G032082P02AtanDown = N3.frac (16468218433) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (16468218433 : Int) * (16468218433 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (271202218357000975489 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS000G032082P02AtanDown * q11EdgeS000G032082P02AtanDown) = N3.frac (271202218357000975489) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G032082P02AtanDown ^ 2) = (q11EdgeS000G032082P02AtanDown * q11EdgeS000G032082P02AtanDown) := pow_two q11EdgeS000G032082P02AtanDown
  have hBridge8 : (q11EdgeS000G032082P02AtanDown ^ 2) = N3.frac (271202218357000975489) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G032082P02AtanDown ^ 2)) = N3.frac (-271202218357000975489) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (271202218357000975489) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G032082P02AtanH4 = N3.frac (3322105183975017221662583) (((99 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_02d192b8e43aba66
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G032082P02AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-271202218357000975489 : Int) * (1 : Int) * (((11 * 2 ^ 78 : Nat) : Int) : Int) = (-271202218357000975489 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS000G032082P02AtanDown ^ 2)) * q11EdgeS000G032082P02AtanH5) = N3.frac (-271202218357000975489) (((11 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 78 : Nat) : Int) + (-271202218357000975489 : Int) * 9) * (((99 * 2 ^ 78 : Nat) : Int) : Int) = (3322105183975017221662583 : Int) * 9 * ((11 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS000G032082P02AtanDown ^ 2)) * q11EdgeS000G032082P02AtanH5)) = N3.frac (3322105183975017221662583) (((99 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (3322105183975017221662583 : Int) * ((99 * 2 ^ 78 : Nat) : Int) = (3322105183975017221662583 : Int) * ((99 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS000G032082P02AtanDown ^ 2)) * q11EdgeS000G032082P02AtanH5)) = q11EdgeS000G032082P02AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G032082P02AtanDown ^ 2) 4 1 q11EdgeS000G032082P02AtanH5 q11EdgeS000G032082P02AtanH4 q11EdgeS000G032082P02AtanH5_exact hBridge33
private theorem root158SharedFracBridge_1dab7a34289f4b8b : q11EdgeS000G032082P02AtanH3 = N3.frac (9036734644916396583756085256620363709407202613055) (((693 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS000G032082P02AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G032082P02AtanH3_exact : hsum (-q11EdgeS000G032082P02AtanDown ^ 2) 3 3 = q11EdgeS000G032082P02AtanH3 := by
  have hBridge1 : q11EdgeS000G032082P02AtanDown = N3.frac (16468218433) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (16468218433 : Int) * (16468218433 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (271202218357000975489 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS000G032082P02AtanDown * q11EdgeS000G032082P02AtanDown) = N3.frac (271202218357000975489) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G032082P02AtanDown ^ 2) = (q11EdgeS000G032082P02AtanDown * q11EdgeS000G032082P02AtanDown) := pow_two q11EdgeS000G032082P02AtanDown
  have hBridge8 : (q11EdgeS000G032082P02AtanDown ^ 2) = N3.frac (271202218357000975489) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G032082P02AtanDown ^ 2)) = N3.frac (-271202218357000975489) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (271202218357000975489) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G032082P02AtanH3 = N3.frac (9036734644916396583756085256620363709407202613055) (((693 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_1dab7a34289f4b8b
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G032082P02AtanH4 = N3.frac (3322105183975017221662583) (((99 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_02d192b8e43aba66
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-271202218357000975489 : Int) * (3322105183975017221662583 : Int) * (((99 * 2 ^ 156 : Nat) : Int) : Int) = (-900962295509317518459235115948210673411428087 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((99 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G032082P02AtanDown ^ 2)) * q11EdgeS000G032082P02AtanH4) = N3.frac (-900962295509317518459235115948210673411428087) (((99 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 156 : Nat) : Int) + (-900962295509317518459235115948210673411428087 : Int) * 7) * (((693 * 2 ^ 156 : Nat) : Int) : Int) = (9036734644916396583756085256620363709407202613055 : Int) * 7 * ((99 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS000G032082P02AtanDown ^ 2)) * q11EdgeS000G032082P02AtanH4)) = N3.frac (9036734644916396583756085256620363709407202613055) (((693 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (9036734644916396583756085256620363709407202613055 : Int) * ((693 * 2 ^ 156 : Nat) : Int) = (9036734644916396583756085256620363709407202613055 : Int) * ((693 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS000G032082P02AtanDown ^ 2)) * q11EdgeS000G032082P02AtanH4)) = q11EdgeS000G032082P02AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G032082P02AtanDown ^ 2) 3 2 q11EdgeS000G032082P02AtanH4 q11EdgeS000G032082P02AtanH3 q11EdgeS000G032082P02AtanH4_exact hBridge33
private theorem root158SharedFracBridge_5f99c53607583a8c : q11EdgeS000G032082P02AtanH2 = N3.frac (19119386960891418357461379906692693297443417763089130242836650624339604037) (((3465 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS000G032082P02AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G032082P02AtanH2_exact : hsum (-q11EdgeS000G032082P02AtanDown ^ 2) 2 4 = q11EdgeS000G032082P02AtanH2 := by
  have hBridge1 : q11EdgeS000G032082P02AtanDown = N3.frac (16468218433) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (16468218433 : Int) * (16468218433 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (271202218357000975489 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS000G032082P02AtanDown * q11EdgeS000G032082P02AtanDown) = N3.frac (271202218357000975489) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G032082P02AtanDown ^ 2) = (q11EdgeS000G032082P02AtanDown * q11EdgeS000G032082P02AtanDown) := pow_two q11EdgeS000G032082P02AtanDown
  have hBridge8 : (q11EdgeS000G032082P02AtanDown ^ 2) = N3.frac (271202218357000975489) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G032082P02AtanDown ^ 2)) = N3.frac (-271202218357000975489) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (271202218357000975489) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G032082P02AtanH2 = N3.frac (19119386960891418357461379906692693297443417763089130242836650624339604037) (((3465 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_5f99c53607583a8c
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G032082P02AtanH3 = N3.frac (9036734644916396583756085256620363709407202613055) (((693 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_1dab7a34289f4b8b
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-271202218357000975489 : Int) * (9036734644916396583756085256620363709407202613055 : Int) * (((693 * 2 ^ 234 : Nat) : Int) : Int) = (-2450782482404892261552668707844251350211261553436257614773304806408895 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((693 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G032082P02AtanDown ^ 2)) * q11EdgeS000G032082P02AtanH3) = N3.frac (-2450782482404892261552668707844251350211261553436257614773304806408895) (((693 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 234 : Nat) : Int) + (-2450782482404892261552668707844251350211261553436257614773304806408895 : Int) * 5) * (((3465 * 2 ^ 234 : Nat) : Int) : Int) = (19119386960891418357461379906692693297443417763089130242836650624339604037 : Int) * 5 * ((693 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS000G032082P02AtanDown ^ 2)) * q11EdgeS000G032082P02AtanH3)) = N3.frac (19119386960891418357461379906692693297443417763089130242836650624339604037) (((3465 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (19119386960891418357461379906692693297443417763089130242836650624339604037 : Int) * ((3465 * 2 ^ 234 : Nat) : Int) = (19119386960891418357461379906692693297443417763089130242836650624339604037 : Int) * ((3465 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS000G032082P02AtanDown ^ 2)) * q11EdgeS000G032082P02AtanH3)) = q11EdgeS000G032082P02AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G032082P02AtanDown ^ 2) 2 3 q11EdgeS000G032082P02AtanH3 q11EdgeS000G032082P02AtanH2 q11EdgeS000G032082P02AtanH3_exact hBridge33
private theorem root158SharedFracBridge_0ef8d764ecdb15c8 : q11EdgeS000G032082P02AtanH1 = N3.frac (9631787539563873864094164991855500748360177090292518126584750980985898162296927482955285975721787) (((3465 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS000G032082P02AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G032082P02AtanH1_exact : hsum (-q11EdgeS000G032082P02AtanDown ^ 2) 1 5 = q11EdgeS000G032082P02AtanH1 := by
  have hBridge1 : q11EdgeS000G032082P02AtanDown = N3.frac (16468218433) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (16468218433 : Int) * (16468218433 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (271202218357000975489 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS000G032082P02AtanDown * q11EdgeS000G032082P02AtanDown) = N3.frac (271202218357000975489) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G032082P02AtanDown ^ 2) = (q11EdgeS000G032082P02AtanDown * q11EdgeS000G032082P02AtanDown) := pow_two q11EdgeS000G032082P02AtanDown
  have hBridge8 : (q11EdgeS000G032082P02AtanDown ^ 2) = N3.frac (271202218357000975489) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G032082P02AtanDown ^ 2)) = N3.frac (-271202218357000975489) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (271202218357000975489) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G032082P02AtanH1 = N3.frac (9631787539563873864094164991855500748360177090292518126584750980985898162296927482955285975721787) (((3465 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_0ef8d764ecdb15c8
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G032082P02AtanH2 = N3.frac (19119386960891418357461379906692693297443417763089130242836650624339604037) (((3465 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_5f99c53607583a8c
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-271202218357000975489 : Int) * (19119386960891418357461379906692693297443417763089130242836650624339604037 : Int) * (((3465 * 2 ^ 312 : Nat) : Int) : Int) = (-5185220157419671711499346526658206194993703933786362824753148055757241127446873593625002449093 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((3465 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G032082P02AtanDown ^ 2)) * q11EdgeS000G032082P02AtanH2) = N3.frac (-5185220157419671711499346526658206194993703933786362824753148055757241127446873593625002449093) (((3465 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 312 : Nat) : Int) + (-5185220157419671711499346526658206194993703933786362824753148055757241127446873593625002449093 : Int) * 3) * (((3465 * 2 ^ 312 : Nat) : Int) : Int) = (9631787539563873864094164991855500748360177090292518126584750980985898162296927482955285975721787 : Int) * 3 * ((3465 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS000G032082P02AtanDown ^ 2)) * q11EdgeS000G032082P02AtanH2)) = N3.frac (9631787539563873864094164991855500748360177090292518126584750980985898162296927482955285975721787) (((3465 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (9631787539563873864094164991855500748360177090292518126584750980985898162296927482955285975721787 : Int) * ((3465 * 2 ^ 312 : Nat) : Int) = (9631787539563873864094164991855500748360177090292518126584750980985898162296927482955285975721787 : Int) * ((3465 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS000G032082P02AtanDown ^ 2)) * q11EdgeS000G032082P02AtanH2)) = q11EdgeS000G032082P02AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G032082P02AtanDown ^ 2) 1 4 q11EdgeS000G032082P02AtanH2 q11EdgeS000G032082P02AtanH1 q11EdgeS000G032082P02AtanH2_exact hBridge33
private theorem root158SharedFracBridge_f0c41a9363a08e97 : q11EdgeS000G032082P02AtanH0 = N3.frac (8735176731964966667223058266350093264962581713221362183161123337490961237754640259144372238379556319206052618000569237317) (((3465 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS000G032082P02AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G032082P02AtanH0_exact : hsum (-q11EdgeS000G032082P02AtanDown ^ 2) 0 6 = q11EdgeS000G032082P02AtanH0 := by
  have hBridge1 : q11EdgeS000G032082P02AtanDown = N3.frac (16468218433) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (16468218433 : Int) * (16468218433 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (271202218357000975489 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS000G032082P02AtanDown * q11EdgeS000G032082P02AtanDown) = N3.frac (271202218357000975489) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G032082P02AtanDown ^ 2) = (q11EdgeS000G032082P02AtanDown * q11EdgeS000G032082P02AtanDown) := pow_two q11EdgeS000G032082P02AtanDown
  have hBridge8 : (q11EdgeS000G032082P02AtanDown ^ 2) = N3.frac (271202218357000975489) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G032082P02AtanDown ^ 2)) = N3.frac (-271202218357000975489) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (271202218357000975489) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G032082P02AtanH0 = N3.frac (8735176731964966667223058266350093264962581713221362183161123337490961237754640259144372238379556319206052618000569237317) (((3465 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_f0c41a9363a08e97
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G032082P02AtanH1 = N3.frac (9631787539563873864094164991855500748360177090292518126584750980985898162296927482955285975721787) (((3465 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_0ef8d764ecdb15c8
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-271202218357000975489 : Int) * (9631787539563873864094164991855500748360177090292518126584750980985898162296927482955285975721787 : Int) * (((3465 * 2 ^ 390 : Nat) : Int) : Int) = (-2612162147473042891941666257754532451901267397055269923090207834570022292581166042855446303722573299225205129870278843 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((3465 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G032082P02AtanDown ^ 2)) * q11EdgeS000G032082P02AtanH1) = N3.frac (-2612162147473042891941666257754532451901267397055269923090207834570022292581166042855446303722573299225205129870278843) (((3465 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 390 : Nat) : Int) + (-2612162147473042891941666257754532451901267397055269923090207834570022292581166042855446303722573299225205129870278843 : Int) * 1) * (((3465 * 2 ^ 390 : Nat) : Int) : Int) = (8735176731964966667223058266350093264962581713221362183161123337490961237754640259144372238379556319206052618000569237317 : Int) * 1 * ((3465 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS000G032082P02AtanDown ^ 2)) * q11EdgeS000G032082P02AtanH1)) = N3.frac (8735176731964966667223058266350093264962581713221362183161123337490961237754640259144372238379556319206052618000569237317) (((3465 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (8735176731964966667223058266350093264962581713221362183161123337490961237754640259144372238379556319206052618000569237317 : Int) * ((3465 * 2 ^ 390 : Nat) : Int) = (8735176731964966667223058266350093264962581713221362183161123337490961237754640259144372238379556319206052618000569237317 : Int) * ((3465 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS000G032082P02AtanDown ^ 2)) * q11EdgeS000G032082P02AtanH1)) = q11EdgeS000G032082P02AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G032082P02AtanDown ^ 2) 0 5 q11EdgeS000G032082P02AtanH1 q11EdgeS000G032082P02AtanH0 q11EdgeS000G032082P02AtanH1_exact hBridge33
theorem q11EdgeS000G032082P02AtanP0_exact : (q11EdgeS000G032082P02AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS000G032082P02AtanP0 := by
  have hBridge1 : q11EdgeS000G032082P02AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS000G032082P02AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_1005004419d45db4 : q11EdgeS000G032082P02AtanP1 = N3.frac (271202218357000975489) (((1 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS000G032082P02AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G032082P02AtanP1_exact : (q11EdgeS000G032082P02AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS000G032082P02AtanP1 := by
  have hBridge1 : q11EdgeS000G032082P02AtanP1 = N3.frac (271202218357000975489) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_1005004419d45db4
  have hBridge2 : q11EdgeS000G032082P02AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS000G032082P02AtanDown = N3.frac (16468218433) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (16468218433 : Int) * (16468218433 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (271202218357000975489 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS000G032082P02AtanDown * q11EdgeS000G032082P02AtanDown) = N3.frac (271202218357000975489) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G032082P02AtanDown ^ 2) = (q11EdgeS000G032082P02AtanDown * q11EdgeS000G032082P02AtanDown) := pow_two q11EdgeS000G032082P02AtanDown
  have hBridge10 : (q11EdgeS000G032082P02AtanDown ^ 2) = N3.frac (271202218357000975489) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (271202218357000975489 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (271202218357000975489 : Int) * 1 * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G032082P02AtanP0 * (q11EdgeS000G032082P02AtanDown ^ 2)) = N3.frac (271202218357000975489) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (271202218357000975489 : Int) * ((1 * 2 ^ 78 : Nat) : Int) = (271202218357000975489 : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G032082P02AtanP0 * (q11EdgeS000G032082P02AtanDown ^ 2)) = q11EdgeS000G032082P02AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G032082P02AtanDown ^ 2) 0 q11EdgeS000G032082P02AtanP0 q11EdgeS000G032082P02AtanP1 q11EdgeS000G032082P02AtanP0_exact hBridge19
private theorem root158SharedFracBridge_bcb2eaf8be6074b0 : q11EdgeS000G032082P02AtanP2 = N3.frac (73550643241758436889010565704097578789121) (((1 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS000G032082P02AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G032082P02AtanP2_exact : (q11EdgeS000G032082P02AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS000G032082P02AtanP2 := by
  have hBridge1 : q11EdgeS000G032082P02AtanP2 = N3.frac (73550643241758436889010565704097578789121) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_bcb2eaf8be6074b0
  have hBridge2 : q11EdgeS000G032082P02AtanP1 = N3.frac (271202218357000975489) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_1005004419d45db4
  have hBridge3 : q11EdgeS000G032082P02AtanDown = N3.frac (16468218433) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (16468218433 : Int) * (16468218433 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (271202218357000975489 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS000G032082P02AtanDown * q11EdgeS000G032082P02AtanDown) = N3.frac (271202218357000975489) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G032082P02AtanDown ^ 2) = (q11EdgeS000G032082P02AtanDown * q11EdgeS000G032082P02AtanDown) := pow_two q11EdgeS000G032082P02AtanDown
  have hBridge10 : (q11EdgeS000G032082P02AtanDown ^ 2) = N3.frac (271202218357000975489) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (271202218357000975489 : Int) * (271202218357000975489 : Int) * (((1 * 2 ^ 156 : Nat) : Int) : Int) = (73550643241758436889010565704097578789121 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G032082P02AtanP1 * (q11EdgeS000G032082P02AtanDown ^ 2)) = N3.frac (73550643241758436889010565704097578789121) (((1 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (73550643241758436889010565704097578789121 : Int) * ((1 * 2 ^ 156 : Nat) : Int) = (73550643241758436889010565704097578789121 : Int) * ((1 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G032082P02AtanP1 * (q11EdgeS000G032082P02AtanDown ^ 2)) = q11EdgeS000G032082P02AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G032082P02AtanDown ^ 2) 1 q11EdgeS000G032082P02AtanP1 q11EdgeS000G032082P02AtanP2 q11EdgeS000G032082P02AtanP1_exact hBridge19
private theorem root158SharedFracBridge_e1e352bbccbcd328 : q11EdgeS000G032082P02AtanP3 = N3.frac (19947097608749249689663872473458609436429933222537232420855169) (((1 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS000G032082P02AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G032082P02AtanP3_exact : (q11EdgeS000G032082P02AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS000G032082P02AtanP3 := by
  have hBridge1 : q11EdgeS000G032082P02AtanP3 = N3.frac (19947097608749249689663872473458609436429933222537232420855169) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_e1e352bbccbcd328
  have hBridge2 : q11EdgeS000G032082P02AtanP2 = N3.frac (73550643241758436889010565704097578789121) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_bcb2eaf8be6074b0
  have hBridge3 : q11EdgeS000G032082P02AtanDown = N3.frac (16468218433) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (16468218433 : Int) * (16468218433 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (271202218357000975489 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS000G032082P02AtanDown * q11EdgeS000G032082P02AtanDown) = N3.frac (271202218357000975489) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G032082P02AtanDown ^ 2) = (q11EdgeS000G032082P02AtanDown * q11EdgeS000G032082P02AtanDown) := pow_two q11EdgeS000G032082P02AtanDown
  have hBridge10 : (q11EdgeS000G032082P02AtanDown ^ 2) = N3.frac (271202218357000975489) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (73550643241758436889010565704097578789121 : Int) * (271202218357000975489 : Int) * (((1 * 2 ^ 234 : Nat) : Int) : Int) = (19947097608749249689663872473458609436429933222537232420855169 : Int) * ((1 * 2 ^ 156 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G032082P02AtanP2 * (q11EdgeS000G032082P02AtanDown ^ 2)) = N3.frac (19947097608749249689663872473458609436429933222537232420855169) (((1 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (19947097608749249689663872473458609436429933222537232420855169 : Int) * ((1 * 2 ^ 234 : Nat) : Int) = (19947097608749249689663872473458609436429933222537232420855169 : Int) * ((1 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G032082P02AtanP2 * (q11EdgeS000G032082P02AtanDown ^ 2)) = q11EdgeS000G032082P02AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G032082P02AtanDown ^ 2) 2 q11EdgeS000G032082P02AtanP2 q11EdgeS000G032082P02AtanP3 q11EdgeS000G032082P02AtanP2_exact hBridge19
private theorem root158SharedFracBridge_cf31005aee8556e8 : q11EdgeS000G032082P02AtanP4 = N3.frac (5409697121276426026170435289677954003901546722014931714162352583432454320587952641) (((1 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS000G032082P02AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G032082P02AtanP4_exact : (q11EdgeS000G032082P02AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS000G032082P02AtanP4 := by
  have hBridge1 : q11EdgeS000G032082P02AtanP4 = N3.frac (5409697121276426026170435289677954003901546722014931714162352583432454320587952641) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_cf31005aee8556e8
  have hBridge2 : q11EdgeS000G032082P02AtanP3 = N3.frac (19947097608749249689663872473458609436429933222537232420855169) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_e1e352bbccbcd328
  have hBridge3 : q11EdgeS000G032082P02AtanDown = N3.frac (16468218433) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (16468218433 : Int) * (16468218433 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (271202218357000975489 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS000G032082P02AtanDown * q11EdgeS000G032082P02AtanDown) = N3.frac (271202218357000975489) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G032082P02AtanDown ^ 2) = (q11EdgeS000G032082P02AtanDown * q11EdgeS000G032082P02AtanDown) := pow_two q11EdgeS000G032082P02AtanDown
  have hBridge10 : (q11EdgeS000G032082P02AtanDown ^ 2) = N3.frac (271202218357000975489) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (19947097608749249689663872473458609436429933222537232420855169 : Int) * (271202218357000975489 : Int) * (((1 * 2 ^ 312 : Nat) : Int) : Int) = (5409697121276426026170435289677954003901546722014931714162352583432454320587952641 : Int) * ((1 * 2 ^ 234 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G032082P02AtanP3 * (q11EdgeS000G032082P02AtanDown ^ 2)) = N3.frac (5409697121276426026170435289677954003901546722014931714162352583432454320587952641) (((1 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (5409697121276426026170435289677954003901546722014931714162352583432454320587952641 : Int) * ((1 * 2 ^ 312 : Nat) : Int) = (5409697121276426026170435289677954003901546722014931714162352583432454320587952641 : Int) * ((1 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G032082P02AtanP3 * (q11EdgeS000G032082P02AtanDown ^ 2)) = q11EdgeS000G032082P02AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G032082P02AtanDown ^ 2) 3 q11EdgeS000G032082P02AtanP3 q11EdgeS000G032082P02AtanP4 q11EdgeS000G032082P02AtanP3_exact hBridge19
private theorem root158SharedFracBridge_907265d2845545b6 : q11EdgeS000G032082P02AtanP5 = N3.frac (1467121859929648878806067324748526872946859996691604401674612966304594453731681272709489566858333816449) (((1 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS000G032082P02AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G032082P02AtanP5_exact : (q11EdgeS000G032082P02AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS000G032082P02AtanP5 := by
  have hBridge1 : q11EdgeS000G032082P02AtanP5 = N3.frac (1467121859929648878806067324748526872946859996691604401674612966304594453731681272709489566858333816449) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_907265d2845545b6
  have hBridge2 : q11EdgeS000G032082P02AtanP4 = N3.frac (5409697121276426026170435289677954003901546722014931714162352583432454320587952641) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_cf31005aee8556e8
  have hBridge3 : q11EdgeS000G032082P02AtanDown = N3.frac (16468218433) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (16468218433 : Int) * (16468218433 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (271202218357000975489 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS000G032082P02AtanDown * q11EdgeS000G032082P02AtanDown) = N3.frac (271202218357000975489) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G032082P02AtanDown ^ 2) = (q11EdgeS000G032082P02AtanDown * q11EdgeS000G032082P02AtanDown) := pow_two q11EdgeS000G032082P02AtanDown
  have hBridge10 : (q11EdgeS000G032082P02AtanDown ^ 2) = N3.frac (271202218357000975489) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (5409697121276426026170435289677954003901546722014931714162352583432454320587952641 : Int) * (271202218357000975489 : Int) * (((1 * 2 ^ 390 : Nat) : Int) : Int) = (1467121859929648878806067324748526872946859996691604401674612966304594453731681272709489566858333816449 : Int) * ((1 * 2 ^ 312 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G032082P02AtanP4 * (q11EdgeS000G032082P02AtanDown ^ 2)) = N3.frac (1467121859929648878806067324748526872946859996691604401674612966304594453731681272709489566858333816449) (((1 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1467121859929648878806067324748526872946859996691604401674612966304594453731681272709489566858333816449 : Int) * ((1 * 2 ^ 390 : Nat) : Int) = (1467121859929648878806067324748526872946859996691604401674612966304594453731681272709489566858333816449 : Int) * ((1 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G032082P02AtanP4 * (q11EdgeS000G032082P02AtanDown ^ 2)) = q11EdgeS000G032082P02AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G032082P02AtanDown ^ 2) 4 q11EdgeS000G032082P02AtanP4 q11EdgeS000G032082P02AtanP5 q11EdgeS000G032082P02AtanP4_exact hBridge19
private theorem root158SharedFracBridge_3fcdfa5bea65c61f : q11EdgeS000G032082P02AtanP6 = N3.frac (397886703012970035049539320976147952762825272495995558591132034847688293579798445512625730801160232281066941423489274018561) (((1 * 2 ^ 468 : Nat) : Int)) := by simp only [q11EdgeS000G032082P02AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G032082P02AtanP6_exact : (q11EdgeS000G032082P02AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS000G032082P02AtanP6 := by
  have hBridge1 : q11EdgeS000G032082P02AtanP6 = N3.frac (397886703012970035049539320976147952762825272495995558591132034847688293579798445512625730801160232281066941423489274018561) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_3fcdfa5bea65c61f
  have hBridge2 : q11EdgeS000G032082P02AtanP5 = N3.frac (1467121859929648878806067324748526872946859996691604401674612966304594453731681272709489566858333816449) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_907265d2845545b6
  have hBridge3 : q11EdgeS000G032082P02AtanDown = N3.frac (16468218433) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (16468218433 : Int) * (16468218433 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (271202218357000975489 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS000G032082P02AtanDown * q11EdgeS000G032082P02AtanDown) = N3.frac (271202218357000975489) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G032082P02AtanDown ^ 2) = (q11EdgeS000G032082P02AtanDown * q11EdgeS000G032082P02AtanDown) := pow_two q11EdgeS000G032082P02AtanDown
  have hBridge10 : (q11EdgeS000G032082P02AtanDown ^ 2) = N3.frac (271202218357000975489) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1467121859929648878806067324748526872946859996691604401674612966304594453731681272709489566858333816449 : Int) * (271202218357000975489 : Int) * (((1 * 2 ^ 468 : Nat) : Int) : Int) = (397886703012970035049539320976147952762825272495995558591132034847688293579798445512625730801160232281066941423489274018561 : Int) * ((1 * 2 ^ 390 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G032082P02AtanP5 * (q11EdgeS000G032082P02AtanDown ^ 2)) = N3.frac (397886703012970035049539320976147952762825272495995558591132034847688293579798445512625730801160232281066941423489274018561) (((1 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (397886703012970035049539320976147952762825272495995558591132034847688293579798445512625730801160232281066941423489274018561 : Int) * ((1 * 2 ^ 468 : Nat) : Int) = (397886703012970035049539320976147952762825272495995558591132034847688293579798445512625730801160232281066941423489274018561 : Int) * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G032082P02AtanP5 * (q11EdgeS000G032082P02AtanDown ^ 2)) = q11EdgeS000G032082P02AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G032082P02AtanDown ^ 2) 5 q11EdgeS000G032082P02AtanP5 q11EdgeS000G032082P02AtanP6 q11EdgeS000G032082P02AtanP5_exact hBridge19
def q11EdgeS000G032082P02AtanSeries : QI := ⟨((565198927467388930432455173437797436320060448942271196151557861877555340208627933184453618817241222190973748295764735109546074305235435641250594278806248247 : Rat) / (45045 * 2 ^ 507)), ((565198927484554355703569934261846728622343166807587990369412499786217863703667371299085785376148458050766671858622571468654367478944193559087136466903377097 : Rat) / (45045 * 2 ^ 507))⟩
def q11EdgeS000G032082P02AtanShifted : QI := ⟨((565198927467388930432455173437797436320060448942271196151557861877555340208627933184453618817241222190973748295764735109546074305235435641250594278806248247 : Rat) / (45045 * 2 ^ 507)), ((565198927484554355703569934261846728622343166807587990369412499786217863703667371299085785376148458050766671858622571468654367478944193559087136466903377097 : Rat) / (45045 * 2 ^ 507))⟩
def q11EdgeS000G032082P02AtanPositive : QI := ⟨((554682893465898165028797720134846940922686211300378379892863252226919786332182898407744022897333285367053597744343364512947826925459153910865892251314616230138029046194971 : Rat) / (859165191650390625 * 2 ^ 507)), ((554682893466225569534822704189049317994915958328676191108402760438544481722847864005034099888389695539851978412993092565559745855762448315714888692843072911756830114618597 : Rat) / (859165191650390625 * 2 ^ 507))⟩
def q11EdgeS000G032082P02AtanValue : QI := ⟨((423545558915 : Rat) / 274877906944), ((847091117831 : Rat) / 549755813888)⟩
private theorem root158SharedFracBridge_96c7d58f6f768376 : q11EdgeS000G032082P02AtanSeries.lo = N3.frac (565198927467388930432455173437797436320060448942271196151557861877555340208627933184453618817241222190973748295764735109546074305235435641250594278806248247) (((45045 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS000G032082P02AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_128b98006c1ef3c5 : q11EdgeS000G032082P02AtanSeries.hi = N3.frac (565198927484554355703569934261846728622343166807587990369412499786217863703667371299085785376148458050766671858622571468654367478944193559087136466903377097) (((45045 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS000G032082P02AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G032082P02AtanSeries_exact : atser q11EdgeS000G032082P02AtanRatio = q11EdgeS000G032082P02AtanSeries := by
  refine q11Atser082_exact q11EdgeS000G032082P02AtanRatio q11EdgeS000G032082P02AtanDown q11EdgeS000G032082P02AtanUp q11EdgeS000G032082P02AtanH0 q11EdgeS000G032082P02AtanP6 q11EdgeS000G032082P02AtanSeries
    q11EdgeS000G032082P02AtanDown_exact q11EdgeS000G032082P02AtanUp_exact q11EdgeS000G032082P02AtanH0_exact q11EdgeS000G032082P02AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G032082P02AtanDown = N3.frac (16468218433) (549755813888) := rfl
  have hBridge5 : q11EdgeS000G032082P02AtanUp = N3.frac (32936436867) (1099511627776) := rfl
  have hBridge6 : q11EdgeS000G032082P02AtanH0 = N3.frac (8735176731964966667223058266350093264962581713221362183161123337490961237754640259144372238379556319206052618000569237317) (((3465 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_f0c41a9363a08e97
  have hBridge7 : q11EdgeS000G032082P02AtanP6 = N3.frac (397886703012970035049539320976147952762825272495995558591132034847688293579798445512625730801160232281066941423489274018561) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_3fcdfa5bea65c61f
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (549755813888 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 549755813887 rfl
  have hInt10 : (0 : Int) * 549755813888 ≤ (16468218433 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 16468218433 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS000G032082P02AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt14 : (((3465 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt15 : (16468218433 : Int) * (8735176731964966667223058266350093264962581713221362183161123337490961237754640259144372238379556319206052618000569237317 : Int) * (((3465 * 2 ^ 429 : Nat) : Int) : Int) = (143852798472858164379393345064539629537325941224940756514103133555455127826479462246925247704295679426310747648924881918476570864261 : Int) * 549755813888 * ((3465 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS000G032082P02AtanDown * q11EdgeS000G032082P02AtanH0) = N3.frac (143852798472858164379393345064539629537325941224940756514103133555455127826479462246925247704295679426310747648924881918476570864261) (((3465 * 2 ^ 429 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (16468218433 : Int) * (397886703012970035049539320976147952762825272495995558591132034847688293579798445512625730801160232281066941423489274018561 : Int) * (((1 * 2 ^ 507 : Nat) : Int) : Int) = (6552485136803789769279479513857703269023972429676801976676612086615498703769152316815769194209762795037628241657237321570254244334913 : Int) * 549755813888 * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS000G032082P02AtanDown * q11EdgeS000G032082P02AtanP6) = N3.frac (6552485136803789769279479513857703269023972429676801976676612086615498703769152316815769194209762795037628241657237321570254244334913) (((1 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (6552485136803789769279479513857703269023972429676801976676612086615498703769152316815769194209762795037628241657237321570254244334913 : Int) * 1 * (((13 * 2 ^ 507 : Nat) : Int) : Int) = (6552485136803789769279479513857703269023972429676801976676612086615498703769152316815769194209762795037628241657237321570254244334913 : Int) * ((1 * 2 ^ 507 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS000G032082P02AtanDown * q11EdgeS000G032082P02AtanP6) / (13 : Rat)) = N3.frac (6552485136803789769279479513857703269023972429676801976676612086615498703769152316815769194209762795037628241657237321570254244334913) (((13 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((3465 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt30 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : ((143852798472858164379393345064539629537325941224940756514103133555455127826479462246925247704295679426310747648924881918476570864261 : Int) * ((13 * 2 ^ 507 : Nat) : Int) - (6552485136803789769279479513857703269023972429676801976676612086615498703769152316815769194209762795037628241657237321570254244334913 : Int) * ((3465 * 2 ^ 429 : Nat) : Int)) * (((45045 * 2 ^ 507 : Nat) : Int) : Int) = (565198927467388930432455173437797436320060448942271196151557861877555340208627933184453618817241222190973748295764735109546074305235435641250594278806248247 : Int) * ((3465 * 2 ^ 429 : Nat) : Int) * ((13 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS000G032082P02AtanDown * q11EdgeS000G032082P02AtanH0) - ((q11EdgeS000G032082P02AtanDown * q11EdgeS000G032082P02AtanP6) / (13 : Rat))) = N3.frac (565198927467388930432455173437797436320060448942271196151557861877555340208627933184453618817241222190973748295764735109546074305235435641250594278806248247) (((45045 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((3465 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt35 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt37 : ((143852798472858164379393345064539629537325941224940756514103133555455127826479462246925247704295679426310747648924881918476570864261 : Int) * ((13 * 2 ^ 507 : Nat) : Int) + (6552485136803789769279479513857703269023972429676801976676612086615498703769152316815769194209762795037628241657237321570254244334913 : Int) * ((3465 * 2 ^ 429 : Nat) : Int)) * (((45045 * 2 ^ 507 : Nat) : Int) : Int) = (565198927467388930477863895435847699421167241973305079805893990815215577906996854944699024834361447746507028811638391279156838019920090279732456192047195337 : Int) * ((3465 * 2 ^ 429 : Nat) : Int) * ((13 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS000G032082P02AtanDown * q11EdgeS000G032082P02AtanH0) + ((q11EdgeS000G032082P02AtanDown * q11EdgeS000G032082P02AtanP6) / (13 : Rat))) = N3.frac (565198927467388930477863895435847699421167241973305079805893990815215577906996854944699024834361447746507028811638391279156838019920090279732456192047195337) (((45045 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((32936436867 : Int) * 549755813888 - (16468218433 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := rfl
  have hBridge43 : (q11EdgeS000G032082P02AtanUp - q11EdgeS000G032082P02AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt47 : ((565198927467388930477863895435847699421167241973305079805893990815215577906996854944699024834361447746507028811638391279156838019920090279732456192047195337 : Int) * 1099511627776 + (1 : Int) * ((45045 * 2 ^ 507 : Nat) : Int)) * (((45045 * 2 ^ 507 : Nat) : Int) : Int) = (565198927484554355703569934261846728622343166807587990369412499786217863703667371299085785376148458050766671858622571468654367478944193559087136466903377097 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS000G032082P02AtanDown * q11EdgeS000G032082P02AtanH0) + ((q11EdgeS000G032082P02AtanDown * q11EdgeS000G032082P02AtanP6) / (13 : Rat))) + (q11EdgeS000G032082P02AtanUp - q11EdgeS000G032082P02AtanDown)) = N3.frac (565198927484554355703569934261846728622343166807587990369412499786217863703667371299085785376148458050766671858622571468654367478944193559087136466903377097) (((45045 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS000G032082P02AtanSeries.lo = N3.frac (565198927467388930432455173437797436320060448942271196151557861877555340208627933184453618817241222190973748295764735109546074305235435641250594278806248247) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_96c7d58f6f768376
  have hBridge52 : q11EdgeS000G032082P02AtanSeries.hi = N3.frac (565198927484554355703569934261846728622343166807587990369412499786217863703667371299085785376148458050766671858622571468654367478944193559087136466903377097) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_128b98006c1ef3c5
  have hInt53 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt54 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt55 : (565198927467388930432455173437797436320060448942271196151557861877555340208627933184453618817241222190973748295764735109546074305235435641250594278806248247 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) = (565198927467388930432455173437797436320060448942271196151557861877555340208627933184453618817241222190973748295764735109546074305235435641250594278806248247 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS000G032082P02AtanDown * q11EdgeS000G032082P02AtanH0) - ((q11EdgeS000G032082P02AtanDown * q11EdgeS000G032082P02AtanP6) / (13 : Rat))) = q11EdgeS000G032082P02AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt58 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt59 : (565198927484554355703569934261846728622343166807587990369412499786217863703667371299085785376148458050766671858622571468654367478944193559087136466903377097 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) = (565198927484554355703569934261846728622343166807587990369412499786217863703667371299085785376148458050766671858622571468654367478944193559087136466903377097 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS000G032082P02AtanDown * q11EdgeS000G032082P02AtanH0) + ((q11EdgeS000G032082P02AtanDown * q11EdgeS000G032082P02AtanP6) / (13 : Rat))) + (q11EdgeS000G032082P02AtanUp - q11EdgeS000G032082P02AtanDown)) = q11EdgeS000G032082P02AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_ea13e898b0a6481b : q11EdgeS000G032082P02AtanShifted.lo = N3.frac (565198927467388930432455173437797436320060448942271196151557861877555340208627933184453618817241222190973748295764735109546074305235435641250594278806248247) (((45045 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS000G032082P02AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_c20b56384c19708c : q11EdgeS000G032082P02AtanShifted.hi = N3.frac (565198927484554355703569934261846728622343166807587990369412499786217863703667371299085785376148458050766671858622571468654367478944193559087136466903377097) (((45045 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS000G032082P02AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G032082P02AtanShifted_exact : atanS q11EdgeS000G032082P02AtanReduced = q11EdgeS000G032082P02AtanShifted := by
  refine q11AtanS082_exact q11EdgeS000G032082P02AtanReduced q11EdgeS000G032082P02AtanRatio q11EdgeS000G032082P02AtanIndex q11EdgeS000G032082P02AtanSeries q11EdgeS000G032082P02AtanShifted
    q11EdgeS000G032082P02AtanIndex_exact q11EdgeS000G032082P02AtanRatio_exact q11EdgeS000G032082P02AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G032082P02AtanSeries.lo = N3.frac (565198927467388930432455173437797436320060448942271196151557861877555340208627933184453618817241222190973748295764735109546074305235435641250594278806248247) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_96c7d58f6f768376
  have hBridge5 : q11EdgeS000G032082P02AtanSeries.hi = N3.frac (565198927484554355703569934261846728622343166807587990369412499786217863703667371299085785376148458050766671858622571468654367478944193559087136466903377097) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_128b98006c1ef3c5
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt8 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt9 : ((0 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) + (565198927467388930432455173437797436320060448942271196151557861877555340208627933184453618817241222190973748295764735109546074305235435641250594278806248247 : Int) * 1) * (((45045 * 2 ^ 507 : Nat) : Int) : Int) = (565198927467388930432455173437797436320060448942271196151557861877555340208627933184453618817241222190973748295764735109546074305235435641250594278806248247 : Int) * 1 * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS000G032082P02AtanSeries.lo) = N3.frac (565198927467388930432455173437797436320060448942271196151557861877555340208627933184453618817241222190973748295764735109546074305235435641250594278806248247) (((45045 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt13 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt14 : ((0 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) + (565198927484554355703569934261846728622343166807587990369412499786217863703667371299085785376148458050766671858622571468654367478944193559087136466903377097 : Int) * 1) * (((45045 * 2 ^ 507 : Nat) : Int) : Int) = (565198927484554355703569934261846728622343166807587990369412499786217863703667371299085785376148458050766671858622571468654367478944193559087136466903377097 : Int) * 1 * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS000G032082P02AtanSeries.hi) = N3.frac (565198927484554355703569934261846728622343166807587990369412499786217863703667371299085785376148458050766671858622571468654367478944193559087136466903377097) (((45045 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS000G032082P02AtanShifted.lo = N3.frac (565198927467388930432455173437797436320060448942271196151557861877555340208627933184453618817241222190973748295764735109546074305235435641250594278806248247) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_ea13e898b0a6481b
  have hBridge17 : q11EdgeS000G032082P02AtanShifted.hi = N3.frac (565198927484554355703569934261846728622343166807587990369412499786217863703667371299085785376148458050766671858622571468654367478944193559087136466903377097) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_c20b56384c19708c
  have hInt18 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt19 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt20 : (565198927467388930432455173437797436320060448942271196151557861877555340208627933184453618817241222190973748295764735109546074305235435641250594278806248247 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) = (565198927467388930432455173437797436320060448942271196151557861877555340208627933184453618817241222190973748295764735109546074305235435641250594278806248247 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS000G032082P02AtanSeries.lo) = q11EdgeS000G032082P02AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt23 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt24 : (565198927484554355703569934261846728622343166807587990369412499786217863703667371299085785376148458050766671858622571468654367478944193559087136466903377097 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) = (565198927484554355703569934261846728622343166807587990369412499786217863703667371299085785376148458050766671858622571468654367478944193559087136466903377097 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS000G032082P02AtanSeries.hi) = q11EdgeS000G032082P02AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS000G032082P02AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_32111e60c69eafe9 : q11EdgeS000G032082P02AtanPositive.lo = N3.frac (554682893465898165028797720134846940922686211300378379892863252226919786332182898407744022897333285367053597744343364512947826925459153910865892251314616230138029046194971) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS000G032082P02AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_d9fa447e2372e30c : q11EdgeS000G032082P02AtanPositive.hi = N3.frac (554682893466225569534822704189049317994915958328676191108402760438544481722847864005034099888389695539851978412993092565559745855762448315714888692843072911756830114618597) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS000G032082P02AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G032082P02AtanPositive_exact : atanP q11EdgeS000G032082P02AtanMagnitude = q11EdgeS000G032082P02AtanPositive := by
  refine q11AtanP082_exact q11EdgeS000G032082P02AtanMagnitude q11EdgeS000G032082P02AtanReduced q11EdgeS000G032082P02AtanShifted q11EdgeS000G032082P02AtanPositive
    q11EdgeS000G032082P02AtanReduced_exact q11EdgeS000G032082P02AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G032082P02AtanMagnitude = N3.frac (9088496309571271) (272250585937500) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (272250585937500 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 272250585937499 rfl
  have hInt7 : (1 : Int) * 272250585937500 < (9088496309571271 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 8816245723633770 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS000G032082P02AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS000G032082P02AtanShifted.lo = N3.frac (565198927467388930432455173437797436320060448942271196151557861877555340208627933184453618817241222190973748295764735109546074305235435641250594278806248247) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_ea13e898b0a6481b
  have hBridge24 : q11EdgeS000G032082P02AtanShifted.hi = N3.frac (565198927484554355703569934261846728622343166807587990369412499786217863703667371299085785376148458050766671858622571468654367478944193559087136466903377097) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_c20b56384c19708c
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt33 : ((157079632679489661923 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) - (565198927484554355703569934261846728622343166807587990369412499786217863703667371299085785376148458050766671858622571468654367478944193559087136466903377097 : Int) * 100000000000000000000) * (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) = (554682893465898165028797720134846940922686211300378379892863252226919786332182898407744022897333285367053597744343364512947826925459153910865892251314616230138029046194971 : Int) * 100000000000000000000 * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS000G032082P02AtanShifted.hi) = N3.frac (554682893465898165028797720134846940922686211300378379892863252226919786332182898407744022897333285367053597744343364512947826925459153910865892251314616230138029046194971) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt42 : (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt43 : ((314159265358979323847 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) - (565198927467388930432455173437797436320060448942271196151557861877555340208627933184453618817241222190973748295764735109546074305235435641250594278806248247 : Int) * 200000000000000000000) * (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) = (554682893466225569534822704189049317994915958328676191108402760438544481722847864005034099888389695539851978412993092565559745855762448315714888692843072911756830114618597 : Int) * 200000000000000000000 * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS000G032082P02AtanShifted.lo) = N3.frac (554682893466225569534822704189049317994915958328676191108402760438544481722847864005034099888389695539851978412993092565559745855762448315714888692843072911756830114618597) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS000G032082P02AtanPositive.lo = N3.frac (554682893465898165028797720134846940922686211300378379892863252226919786332182898407744022897333285367053597744343364512947826925459153910865892251314616230138029046194971) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_32111e60c69eafe9
  have hBridge46 : q11EdgeS000G032082P02AtanPositive.hi = N3.frac (554682893466225569534822704189049317994915958328676191108402760438544481722847864005034099888389695539851978412993092565559745855762448315714888692843072911756830114618597) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_d9fa447e2372e30c
  have hInt47 : (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt48 : (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt49 : (554682893465898165028797720134846940922686211300378379892863252226919786332182898407744022897333285367053597744343364512947826925459153910865892251314616230138029046194971 : Int) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) = (554682893465898165028797720134846940922686211300378379892863252226919786332182898407744022897333285367053597744343364512947826925459153910865892251314616230138029046194971 : Int) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS000G032082P02AtanShifted.hi) = q11EdgeS000G032082P02AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt52 : (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt53 : (554682893466225569534822704189049317994915958328676191108402760438544481722847864005034099888389695539851978412993092565559745855762448315714888692843072911756830114618597 : Int) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) = (554682893466225569534822704189049317994915958328676191108402760438544481722847864005034099888389695539851978412993092565559745855762448315714888692843072911756830114618597 : Int) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS000G032082P02AtanShifted.lo) = q11EdgeS000G032082P02AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS000G032082P02AtanValue_exact : atanI q11EdgeS000G032082P02AtanArgument = q11EdgeS000G032082P02AtanValue := by
  refine q11AtanI082_exact q11EdgeS000G032082P02AtanArgument q11EdgeS000G032082P02AtanMagnitude q11EdgeS000G032082P02AtanPositive q11EdgeS000G032082P02AtanValue
    q11EdgeS000G032082P02AtanMagnitude_exact q11EdgeS000G032082P02AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G032082P02AtanArgument = N3.frac (9088496309571271) (272250585937500) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (272250585937500 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 272250585937499 rfl
  have hInt7 : (0 : Int) * 272250585937500 ≤ (9088496309571271 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 9088496309571271 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS000G032082P02AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS000G032082P02AtanPositive.lo = N3.frac (554682893465898165028797720134846940922686211300378379892863252226919786332182898407744022897333285367053597744343364512947826925459153910865892251314616230138029046194971) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_32111e60c69eafe9
  have hBridge10 : q11EdgeS000G032082P02AtanPositive.hi = N3.frac (554682893466225569534822704189049317994915958328676191108402760438544481722847864005034099888389695539851978412993092565559745855762448315714888692843072911756830114618597) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_d9fa447e2372e30c
  have hInt11 : 0 < ((859165191650390625 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt12 : (1694182235660 : Int) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) ≤ (554682893465898165028797720134846940922686211300378379892863252226919786332182898407744022897333285367053597744343364512947826925459153910865892251314616230138029046194971 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 76855471621440995181431295234160010810570350411754323442925819054174682221429052914238192855481871466180975059761840325407820672535469230342847734180945742201263275114496 rfl
  have hInt13 : (554682893465898165028797720134846940922686211300378379892863252226919786332182898407744022897333285367053597744343364512947826925459153910865892251314616230138029046194971 : Int) * 1099511627776 < ((1694182235660 : Int)+1) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 283129586807957712178783865638884920370090394129285357812628037576416984914919983523058929480505317886508699467889388675105341732516795247409065169294254257798736724885503 rfl
  have hBridge14 : (rdn q11EdgeS000G032082P02AtanPositive.lo) = N3.frac (1694182235660) 1099511627776 := root129_rdn_cert (1694182235660 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((859165191650390625 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt16 : ((1694182235662 : Int)-1) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) < (554682893466225569534822704189049317994915958328676191108402760438544481722847864005034099888389695539851978412993092565559745855762448315714888692843072911756830114618597 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 76855474552769704581715562376985360562334749966508501989359477013783574016532663365738813452167648157445083639172162801618582718356429657575946262497087210190240871350271 rfl
  have hInt17 : (554682893466225569534822704189049317994915958328676191108402760438544481722847864005034099888389695539851978412993092565559745855762448315714888692843072911756830114618597 : Int) * 1099511627776 ≤ (1694182235662 : Int) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 283129583876629002778499598496059570618325994574531179266194379616808093119816373071558308883819541195244590888479066198894579686695834820175966640978112789809759128649728 rfl
  have hBridge18 : (rup q11EdgeS000G032082P02AtanPositive.hi) = N3.frac (1694182235662) 1099511627776 := root129_rup_cert (1694182235662 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS000G032082P02AtanValue.lo = N3.frac (423545558915) (274877906944) := rfl
  have hBridge20 : q11EdgeS000G032082P02AtanValue.hi = N3.frac (847091117831) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1694182235660 : Int) * 274877906944 = (423545558915 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS000G032082P02AtanPositive.lo) = q11EdgeS000G032082P02AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1694182235662 : Int) * 549755813888 = (847091117831 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS000G032082P02AtanPositive.hi) = q11EdgeS000G032082P02AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS000G032082P02 : EV := ⟨⟨((-40448871599 : Rat) / 68719476736), ((-161795486395 : Rat) / 274877906944)⟩, ⟨((1417999792111 : Rat) / 2199023255552), ((1417999792113 : Rat) / 2199023255552)⟩, ⟨((423545558915 : Rat) / 274877906944), ((847091117831 : Rat) / 549755813888)⟩⟩
theorem q11EdgeS000G032082P02AtU_exact : edge q11EdgeS000G032082P02U q11EdgeS000G032082Y = q11EdgeS000G032082P02 := by
  refine q11Edge082_exact q11EdgeS000G032082P02U q11EdgeS000G032082Y q11EdgeS000G032082P02LogArgument q11EdgeS000G032082P02AtanArgument q11EdgeS000G032082P02LogValue q11EdgeS000G032082P02AtanValue q11EdgeS000G032082P02
    q11EdgeS000G032082P02LogArgument_exact q11EdgeS000G032082P02AtanArgument_exact q11EdgeS000G032082P02LogValue_exact q11EdgeS000G032082P02AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G032082P02U = N3.frac (9088496309571271) (4771335707551250) := rfl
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
  have hInt18 : (0 : Int) * 4771335707551250 ≤ (9088496309571271 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 9088496309571271 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS000G032082P02U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (3817068566041 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3817068566040 rfl
  have hInt22 : (0 : Int) * 3817068566041 ≤ (217800468750 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 217800468750 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS000G032082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS000G032082P02LogValue.lo = N3.frac (1417999792111) (1099511627776) := rfl
  have hBridge25 : q11EdgeS000G032082P02LogValue.hi = N3.frac (1417999792113) (1099511627776) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (1417999792111 : Int) * (2199023255552 : Int) = (1417999792111 : Int) * 2 * 1099511627776 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G032082P02LogValue.lo) = N3.frac (1417999792111) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (1417999792113 : Int) * (2199023255552 : Int) = (1417999792113 : Int) * 2 * 1099511627776 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G032082P02LogValue.hi) = N3.frac (1417999792113) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS000G032082P02AtanValue.lo = N3.frac (423545558915) (274877906944) := rfl
  have hBridge37 : q11EdgeS000G032082P02AtanValue.hi = N3.frac (847091117831) (549755813888) := rfl
  have hInt38 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((1417999792111 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-781023463441 : Int) * 2199023255552 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G032082P02LogValue.lo) - (1 : Rat)) = N3.frac (-781023463441) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (4771335707551250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (10492278180950855164887040000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (9088496309571271 : Int) * (-781023463441 : Int) * (10492278180950855164887040000 : Int) = (-7098328865172100994252403511 : Int) * 4771335707551250 * 2199023255552 := rfl
  have hBridge47 : (q11EdgeS000G032082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G032082P02LogValue.lo) - (1 : Rat))) = N3.frac (-7098328865172100994252403511) (10492278180950855164887040000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (3817068566041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (524613909047542758244352 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (217800468750 : Int) * (423545558915 : Int) * (524613909047542758244352 : Int) = (46124210634333870703125 : Int) * 3817068566041 * 274877906944 := rfl
  have hBridge52 : (q11EdgeS000G032082Y * q11EdgeS000G032082P02AtanValue.lo) = N3.frac (46124210634333870703125) (524613909047542758244352) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (10492278180950855164887040000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (524613909047542758244352 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (10492278180950855164887040000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-7098328865172100994252403511 : Int) * 524613909047542758244352 + (46124210634333870703125 : Int) * 10492278180950855164887040000) * (10492278180950855164887040000 : Int) = (-6175844652485423580189903511 : Int) * 10492278180950855164887040000 * 524613909047542758244352 := rfl
  have hBridge57 : ((q11EdgeS000G032082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G032082P02LogValue.lo) - (1 : Rat))) + (q11EdgeS000G032082Y * q11EdgeS000G032082P02AtanValue.lo)) = N3.frac (-6175844652485423580189903511) (10492278180950855164887040000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((1417999792113 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-781023463439 : Int) * 2199023255552 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G032082P02LogValue.hi) - (1 : Rat)) = N3.frac (-781023463439) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (4771335707551250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (10492278180950855164887040000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (9088496309571271 : Int) * (-781023463439 : Int) * (10492278180950855164887040000 : Int) = (-7098328865153924001633260969 : Int) * 4771335707551250 * 2199023255552 := rfl
  have hBridge67 : (q11EdgeS000G032082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G032082P02LogValue.hi) - (1 : Rat))) = N3.frac (-7098328865153924001633260969) (10492278180950855164887040000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (3817068566041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (1049227818095085516488704 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (217800468750 : Int) * (847091117831 : Int) * (1049227818095085516488704 : Int) = (92248421268776641640625 : Int) * 3817068566041 * 549755813888 := rfl
  have hBridge72 : (q11EdgeS000G032082Y * q11EdgeS000G032082P02AtanValue.hi) = N3.frac (92248421268776641640625) (1049227818095085516488704) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (10492278180950855164887040000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (1049227818095085516488704 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (10492278180950855164887040000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-7098328865153924001633260969 : Int) * 1049227818095085516488704 + (92248421268776641640625 : Int) * 10492278180950855164887040000) * (10492278180950855164887040000 : Int) = (-6175844652466157585227010969 : Int) * 10492278180950855164887040000 * 1049227818095085516488704 := rfl
  have hBridge77 : ((q11EdgeS000G032082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G032082P02LogValue.hi) - (1 : Rat))) + (q11EdgeS000G032082Y * q11EdgeS000G032082P02AtanValue.hi)) = N3.frac (-6175844652466157585227010969) (10492278180950855164887040000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (10492278180950855164887040000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-647181945584 : Int) * 10492278180950855164887040000 ≤ (-6175844652485423580189903511 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 10373727932735192206843838464 rfl
  have hInt80 : (-6175844652485423580189903511 : Int) * 1099511627776 < ((-647181945584 : Int)+1) * 10492278180950855164887040000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 118550248215662958043201535 rfl
  have hBridge81 : (rdn ((q11EdgeS000G032082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G032082P02LogValue.lo) - (1 : Rat))) + (q11EdgeS000G032082Y * q11EdgeS000G032082P02AtanValue.lo))) = N3.frac (-647181945584) 1099511627776 := root129_rdn_cert (-647181945584 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (10492278180950855164887040000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-647181945580 : Int)-1) * 10492278180950855164887040000 < (-6175844652466157585227010969 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 80078872256822283973165055 rfl
  have hInt84 : (-6175844652466157585227010969 : Int) * 1099511627776 ≤ (-647181945580 : Int) * 10492278180950855164887040000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 10412199308694032880913874944 rfl
  have hBridge85 : (rup ((q11EdgeS000G032082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G032082P02LogValue.hi) - (1 : Rat))) + (q11EdgeS000G032082Y * q11EdgeS000G032082P02AtanValue.hi))) = N3.frac (-647181945580) 1099511627776 := root129_rup_cert (-647181945580 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS000G032082P02.g.lo = N3.frac (-40448871599) (68719476736) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-647181945584 : Int) * 68719476736 = (-40448871599 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS000G032082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G032082P02LogValue.lo) - (1 : Rat))) + (q11EdgeS000G032082Y * q11EdgeS000G032082P02AtanValue.lo))) = q11EdgeS000G032082P02.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS000G032082P02.g.hi = N3.frac (-161795486395) (274877906944) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-647181945580 : Int) * 274877906944 = (-161795486395 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS000G032082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G032082P02LogValue.hi) - (1 : Rat))) + (q11EdgeS000G032082Y * q11EdgeS000G032082P02AtanValue.hi))) = q11EdgeS000G032082P02.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS000G032082P02.l.lo = N3.frac (1417999792111) (2199023255552) := rfl
  have hInt97 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (1417999792111 : Int) * 2199023255552 = (1417999792111 : Int) * 2199023255552 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G032082P02LogValue.lo) = q11EdgeS000G032082P02.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS000G032082P02.l.hi = N3.frac (1417999792113) (2199023255552) := rfl
  have hInt102 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1417999792113 : Int) * 2199023255552 = (1417999792113 : Int) * 2199023255552 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G032082P02LogValue.hi) = q11EdgeS000G032082P02.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS000G032082P02.a.lo = N3.frac (423545558915) (274877906944) := rfl
  have hInt107 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (423545558915 : Int) * 274877906944 = (423545558915 : Int) * 274877906944 := rfl
  have hBridge110 : q11EdgeS000G032082P02AtanValue.lo = q11EdgeS000G032082P02.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS000G032082P02.a.hi = N3.frac (847091117831) (549755813888) := rfl
  have hInt112 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (847091117831 : Int) * 549755813888 = (847091117831 : Int) * 549755813888 := rfl
  have hBridge115 : q11EdgeS000G032082P02AtanValue.hi = q11EdgeS000G032082P02.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS000G032082P02_exact : edge (q11EdgeS000G032082X - pinnedEdge 2) q11EdgeS000G032082Y = q11EdgeS000G032082P02 := by
  rw [q11EdgeS000G032082P02U_exact]
  exact q11EdgeS000G032082P02AtU_exact

end Li2Lean.P0.Q11Data
end
