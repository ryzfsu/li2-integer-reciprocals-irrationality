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
def q11EdgeS000G032082F01U : Rat := ((18631167724673771 : Rat) / 4771335707551250)
def q11EdgeS000G032082F01LogArgument : Rat := ((347194531166468933266342281610441 : Rat) / 22765644434153587466271376562500)
def q11EdgeS000G032082F01AtanArgument : Rat := ((18631167724673771 : Rat) / 272250585937500)
theorem q11EdgeS000G032082F01U_exact : q11EdgeS000G032082X + frequencyEdge 1 = q11EdgeS000G032082F01U := by
  have hBridge1 : q11EdgeS000G032082X = N3.frac (5737082081673448) (2385667853775625) := rfl
  have hBridge2 : frequencyEdge 1 = N3.frac (3) (2) := by simp only [frequencyEdge, frequencyEdge2Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (2385667853775625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (4771335707551250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((5737082081673448 : Int) * 2 + (3 : Int) * 2385667853775625) * (4771335707551250 : Int) = (18631167724673771 : Int) * 2385667853775625 * 2 := rfl
  have hBridge7 : (q11EdgeS000G032082X + frequencyEdge 1) = N3.frac (18631167724673771) (4771335707551250) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge2).trans (N3.add hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS000G032082F01U = N3.frac (18631167724673771) (4771335707551250) := rfl
  have hInt9 : (4771335707551250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (4771335707551250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (18631167724673771 : Int) * 4771335707551250 = (18631167724673771 : Int) * 4771335707551250 := rfl
  have hBridge12 : (q11EdgeS000G032082X + frequencyEdge 1) = q11EdgeS000G032082F01U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS000G032082F01LogArgument_exact : q11EdgeS000G032082F01U ^ 2 + q11EdgeS000G032082Y ^ 2 = q11EdgeS000G032082F01LogArgument := by
  have hBridge1 : q11EdgeS000G032082F01U = N3.frac (18631167724673771) (4771335707551250) := rfl
  have hInt2 : (4771335707551250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (4771335707551250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (22765644434153587466271376562500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (18631167724673771 : Int) * (18631167724673771 : Int) * (22765644434153587466271376562500 : Int) = (347120410784925621193588375360441 : Int) * 4771335707551250 * 4771335707551250 := rfl
  have hBridge6 : (q11EdgeS000G032082F01U * q11EdgeS000G032082F01U) = N3.frac (347120410784925621193588375360441) (22765644434153587466271376562500) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G032082F01U ^ 2) = (q11EdgeS000G032082F01U * q11EdgeS000G032082F01U) := pow_two q11EdgeS000G032082F01U
  have hBridge8 : (q11EdgeS000G032082F01U ^ 2) = N3.frac (347120410784925621193588375360441) (22765644434153587466271376562500) := hBridge7.trans hBridge6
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
  have hInt20 : ((347120410784925621193588375360441 : Int) * 14570012437858295978413681 + (47437044187719726562500 : Int) * 22765644434153587466271376562500) * (22765644434153587466271376562500 : Int) = (347194531166468933266342281610441 : Int) * 22765644434153587466271376562500 * 14570012437858295978413681 := rfl
  have hBridge21 : ((q11EdgeS000G032082F01U ^ 2) + (q11EdgeS000G032082Y ^ 2)) = N3.frac (347194531166468933266342281610441) (22765644434153587466271376562500) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS000G032082F01LogArgument = N3.frac (347194531166468933266342281610441) (22765644434153587466271376562500) := rfl
  have hInt23 : (22765644434153587466271376562500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (22765644434153587466271376562500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (347194531166468933266342281610441 : Int) * 22765644434153587466271376562500 = (347194531166468933266342281610441 : Int) * 22765644434153587466271376562500 := rfl
  have hBridge26 : ((q11EdgeS000G032082F01U ^ 2) + (q11EdgeS000G032082Y ^ 2)) = q11EdgeS000G032082F01LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS000G032082F01AtanArgument_exact : q11EdgeS000G032082F01U / q11EdgeS000G032082Y = q11EdgeS000G032082F01AtanArgument := by
  have hBridge1 : q11EdgeS000G032082F01U = N3.frac (18631167724673771) (4771335707551250) := rfl
  have hBridge2 : q11EdgeS000G032082Y = N3.frac (217800468750) (3817068566041) := rfl
  have hInt3 : (4771335707551250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3817068566041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (272250585937500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (217800468750 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (18631167724673771 : Int) * 3817068566041 * (272250585937500 : Int) = (18631167724673771 : Int) * 4771335707551250 * (217800468750 : Int) := rfl
  have hBridge8 : (q11EdgeS000G032082F01U / q11EdgeS000G032082Y) = N3.frac (18631167724673771) (272250585937500) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS000G032082F01AtanArgument = N3.frac (18631167724673771) (272250585937500) := rfl
  have hInt10 : (272250585937500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (272250585937500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (18631167724673771 : Int) * 272250585937500 = (18631167724673771 : Int) * 272250585937500 := rfl
  have hBridge13 : (q11EdgeS000G032082F01U / q11EdgeS000G032082Y) = q11EdgeS000G032082F01AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS000G032082F01LogK : Int := 4
def q11EdgeS000G032082F01LogDown : Rat := ((1048027723369 : Rat) / 1099511627776)
def q11EdgeS000G032082F01LogUp : Rat := ((524013861685 : Rat) / 549755813888)
def q11EdgeS000G032082F01LogY : Rat := ((-51483904407 : Rat) / 2147539351145)
theorem q11EdgeS000G032082F01LogK_exact : logRed q11EdgeS000G032082F01LogArgument = q11EdgeS000G032082F01LogK := by
  have hBridge1 : q11EdgeS000G032082F01LogArgument = N3.frac (347194531166468933266342281610441) (22765644434153587466271376562500) := rfl
  have hInt2 : (22765644434153587466271376562500 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (-3595901660857607145821429803339 : Int) * 347194531166468933266342281610441 + (54840415120829479787247898411817 : Int) * 22765644434153587466271376562500 = 1 := rfl
  have hBridge4 : q11EdgeS000G032082F01LogArgument.num = (347194531166468933266342281610441 : Int) ∧ q11EdgeS000G032082F01LogArgument.den = (22765644434153587466271376562500 : Nat) := N3.canonical hInt2 (-3595901660857607145821429803339) (54840415120829479787247898411817) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 108 ≤ 347194531166468933266342281610441 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (347194531166468933266342281610441 : Nat) < 2 ^ (108 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 347194531166468933266342281610441 = 108 := N3.log2 hInt5 hInt6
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
  have hInt21 : (347194531166468933266342281610441 : Int) * 1 * (364250310946457399460342025000000 : Int) = (347194531166468933266342281610441 : Int) * 22765644434153587466271376562500 * (16 : Int) := rfl
  have hBridge22 : (q11EdgeS000G032082F01LogArgument / pow2z (4 : Int)) = N3.frac (347194531166468933266342281610441) (364250310946457399460342025000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (364250310946457399460342025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 364250310946457399460342024999999 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (347194531166468933266342281610441 : Int) * 3 ≤ (4 : Int) * 364250310946457399460342025000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 415417650286422798042341255168677 rfl
  have hBridge42 : (q11EdgeS000G032082F01LogArgument / pow2z (4 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (364250310946457399460342025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 364250310946457399460342024999999 rfl
  have hInt45 : (2 : Int) * 364250310946457399460342025000000 ≤ (347194531166468933266342281610441 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 313082971606492000878342794831323 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS000G032082F01LogArgument / pow2z (4 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (108 : Int) - 104 = 4 := rfl
  have he : (Nat.log2 q11EdgeS000G032082F01LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS000G032082F01LogArgument.den : Int) = 4 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 347194531166468933266342281610441 : Int) - (Nat.log2 22765644434153587466271376562500 : Int)) = 4
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS000G032082F01LogArgument (4) he hBridge42 hBridge46
theorem q11EdgeS000G032082F01LogDown_exact : rdn (q11EdgeS000G032082F01LogArgument / pow2z q11EdgeS000G032082F01LogK) = q11EdgeS000G032082F01LogDown := by
  have hBridge1 : (16 : Rat) = N3.frac (16) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (16 : Int)
  have hInt2 : 0 ≤ (4 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4 rfl
  have hInt3 : ((2 : Int) ^ 4) = 16 := rfl
  have hBridge4 : pow2z (4 : Int) = (16 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (4 : Int) = (16 : Rat) := hBridge4
  have hBridge6 : pow2z (4 : Int) = N3.frac (16) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS000G032082F01LogK = pow2z (4 : Int) := by simp only [q11EdgeS000G032082F01LogK]
  have hBridge8 : pow2z q11EdgeS000G032082F01LogK = N3.frac (16) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G032082F01LogArgument = N3.frac (347194531166468933266342281610441) (22765644434153587466271376562500) := rfl
  have hInt10 : (22765644434153587466271376562500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (364250310946457399460342025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (16 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (347194531166468933266342281610441 : Int) * 1 * (364250310946457399460342025000000 : Int) = (347194531166468933266342281610441 : Int) * 22765644434153587466271376562500 * (16 : Int) := rfl
  have hBridge15 : (q11EdgeS000G032082F01LogArgument / pow2z q11EdgeS000G032082F01LogK) = N3.frac (347194531166468933266342281610441) (364250310946457399460342025000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (364250310946457399460342025000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (1048027723369 : Int) * 364250310946457399460342025000000 ≤ (347194531166468933266342281610441 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 103332833643856944244492402209216 rfl
  have hInt18 : (347194531166468933266342281610441 : Int) * 1099511627776 < ((1048027723369 : Int)+1) * 364250310946457399460342025000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 260917477302600455215849622790783 rfl
  have hBridge19 : (rdn (q11EdgeS000G032082F01LogArgument / pow2z q11EdgeS000G032082F01LogK)) = N3.frac (1048027723369) 1099511627776 := root129_rdn_cert (1048027723369 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS000G032082F01LogDown = N3.frac (1048027723369) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1048027723369 : Int) * 1099511627776 = (1048027723369 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS000G032082F01LogArgument / pow2z q11EdgeS000G032082F01LogK)) = q11EdgeS000G032082F01LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS000G032082F01LogUp_exact : rup (q11EdgeS000G032082F01LogArgument / pow2z q11EdgeS000G032082F01LogK) = q11EdgeS000G032082F01LogUp := by
  have hBridge1 : (16 : Rat) = N3.frac (16) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (16 : Int)
  have hInt2 : 0 ≤ (4 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4 rfl
  have hInt3 : ((2 : Int) ^ 4) = 16 := rfl
  have hBridge4 : pow2z (4 : Int) = (16 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (4 : Int) = (16 : Rat) := hBridge4
  have hBridge6 : pow2z (4 : Int) = N3.frac (16) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS000G032082F01LogK = pow2z (4 : Int) := by simp only [q11EdgeS000G032082F01LogK]
  have hBridge8 : pow2z q11EdgeS000G032082F01LogK = N3.frac (16) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G032082F01LogArgument = N3.frac (347194531166468933266342281610441) (22765644434153587466271376562500) := rfl
  have hInt10 : (22765644434153587466271376562500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (364250310946457399460342025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (16 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (347194531166468933266342281610441 : Int) * 1 * (364250310946457399460342025000000 : Int) = (347194531166468933266342281610441 : Int) * 22765644434153587466271376562500 * (16 : Int) := rfl
  have hBridge15 : (q11EdgeS000G032082F01LogArgument / pow2z q11EdgeS000G032082F01LogK) = N3.frac (347194531166468933266342281610441) (364250310946457399460342025000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (364250310946457399460342025000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((1048027723370 : Int)-1) * 364250310946457399460342025000000 < (347194531166468933266342281610441 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 103332833643856944244492402209215 rfl
  have hInt18 : (347194531166468933266342281610441 : Int) * 1099511627776 ≤ (1048027723370 : Int) * 364250310946457399460342025000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 260917477302600455215849622790784 rfl
  have hBridge19 : (rup (q11EdgeS000G032082F01LogArgument / pow2z q11EdgeS000G032082F01LogK)) = N3.frac (1048027723370) 1099511627776 := root129_rup_cert (1048027723370 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS000G032082F01LogUp = N3.frac (524013861685) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1048027723370 : Int) * 549755813888 = (524013861685 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS000G032082F01LogArgument / pow2z q11EdgeS000G032082F01LogK)) = q11EdgeS000G032082F01LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS000G032082F01LogY_exact : logCoordinate q11EdgeS000G032082F01LogDown = q11EdgeS000G032082F01LogY := by
  have hBridge1 : q11EdgeS000G032082F01LogDown = N3.frac (1048027723369) (1099511627776) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((1048027723369 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-51483904407 : Int) * 1099511627776 * 1 := rfl
  have hBridge7 : (q11EdgeS000G032082F01LogDown - (1 : Rat)) = N3.frac (-51483904407) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((1048027723369 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (2147539351145 : Int) * 1099511627776 * 1 := rfl
  have hBridge13 : (q11EdgeS000G032082F01LogDown + (1 : Rat)) = N3.frac (2147539351145) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (2147539351145 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2147539351145 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-51483904407 : Int) * 1099511627776 * (2147539351145 : Int) = (-51483904407 : Int) * 1099511627776 * (2147539351145 : Int) := rfl
  have hBridge19 : ((q11EdgeS000G032082F01LogDown - (1 : Rat)) / (q11EdgeS000G032082F01LogDown + (1 : Rat))) = N3.frac (-51483904407) (2147539351145) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS000G032082F01LogDown = ((q11EdgeS000G032082F01LogDown - (1 : Rat)) / (q11EdgeS000G032082F01LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS000G032082F01LogDown = N3.frac (-51483904407) (2147539351145) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS000G032082F01LogY = N3.frac (-51483904407) (2147539351145) := rfl
  have hInt23 : (2147539351145 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (2147539351145 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-51483904407 : Int) * 2147539351145 = (-51483904407 : Int) * 2147539351145 := rfl
  have hBridge26 : logCoordinate q11EdgeS000G032082F01LogDown = q11EdgeS000G032082F01LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS000G032082F01LogH0 : Rat := ((160688668134164382595381248474661522085914443735416830803435046806749779622156520205777697896954579513989546340754112458847068 : Rat) / 160657879440619404161049200485564251306419435799385425565576519322678567182001755518847902640910688640337331523394936298828125)
def q11EdgeS000G032082F01LogH1 : Rat := ((34847334574074573239905896049194462852592717901142695079039502913732039995425260125571420192712267821 : Rat) / 104505951561968306413189247611094809088622233221575247397859938615125253075666764585009707875152734375)
def q11EdgeS000G032082F01LogH2 : Rat := ((1511283124596819568376990429648642344809934702060262476288805024064517343968 : Rat) / 7553313461913988191624057997471823122111109275274272149802532322325364328125)
def q11EdgeS000G032082F01LogH3 : Rat := ((234073036269751884400423472836464673096978715453207 : Rat) / 1637778807844286767054772335014804198659081839398125)
def q11EdgeS000G032082F01LogH4 : Rat := ((50755033243596065767116116 : Rat) / 456580601206912473668291475)
def q11EdgeS000G032082F01LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS000G032082F01LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS000G032082F01LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS000G032082F01LogP1 : Rat := ((2650592412989114021649 : Rat) / 4611925264716287612811025)
def q11EdgeS000G032082F01LogP2 : Rat := ((7025640139795453985749632802598658440679201 : Rat) / 21269854647328399572139900454737716865702361550625)
def q11EdgeS000G032082F01LogP3 : Rat := ((18622108450933608740054856898446843581647412285175135800178022449 : Rat) / 98094980024856989501611142824309391196248172406159378568864056134095640625)
def q11EdgeS000G032082F01LogP4 : Rat := ((49359619373905086223653055488341373522563481699414110297144962386098856422674193998401 : Rat) / 452406716718477516940213193121622550167195814812014057999393673658550879115440539329046354437890625)
def q11EdgeS000G032082F01LogP5 : Rat := ((130832232620503303978607679078706179106724762978267156626954606167685359264272758328688736150220032585383249 : Rat) / 2086465966761290963130509097215120146836616049342667864488006744450371002363659162582440294037801151173212097706427744140625)
def q11EdgeS000G032082F01LogP6 : Rat := ((346782923158332928915210433503722332834930622938572474954191527852934465011259481291874393743406886127480768138078840392347957601 : Rat) / 9622625106077091776659379973338753056952594639070902398625866995514448978392599575114013794184606283786358177219429338858578553693390834629150390625)
theorem q11EdgeS000G032082F01LogH6_exact : hsum (q11EdgeS000G032082F01LogY ^ 2) 6 0 = q11EdgeS000G032082F01LogH6 := by
  have hBridge1 : q11EdgeS000G032082F01LogY = N3.frac (-51483904407) (2147539351145) := rfl
  have hInt2 : (2147539351145 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2147539351145 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4611925264716287612811025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-51483904407 : Int) * (-51483904407 : Int) * (4611925264716287612811025 : Int) = (2650592412989114021649 : Int) * 2147539351145 * 2147539351145 := rfl
  have hBridge6 : (q11EdgeS000G032082F01LogY * q11EdgeS000G032082F01LogY) = N3.frac (2650592412989114021649) (4611925264716287612811025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G032082F01LogY ^ 2) = (q11EdgeS000G032082F01LogY * q11EdgeS000G032082F01LogY) := pow_two q11EdgeS000G032082F01LogY
  have hBridge8 : (q11EdgeS000G032082F01LogY ^ 2) = N3.frac (2650592412989114021649) (4611925264716287612811025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G032082F01LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS000G032082F01LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS000G032082F01LogH5_exact : hsum (q11EdgeS000G032082F01LogY ^ 2) 5 1 = q11EdgeS000G032082F01LogH5 := by
  have hBridge1 : q11EdgeS000G032082F01LogY = N3.frac (-51483904407) (2147539351145) := rfl
  have hInt2 : (2147539351145 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2147539351145 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4611925264716287612811025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-51483904407 : Int) * (-51483904407 : Int) * (4611925264716287612811025 : Int) = (2650592412989114021649 : Int) * 2147539351145 * 2147539351145 := rfl
  have hBridge6 : (q11EdgeS000G032082F01LogY * q11EdgeS000G032082F01LogY) = N3.frac (2650592412989114021649) (4611925264716287612811025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G032082F01LogY ^ 2) = (q11EdgeS000G032082F01LogY * q11EdgeS000G032082F01LogY) := pow_two q11EdgeS000G032082F01LogY
  have hBridge8 : (q11EdgeS000G032082F01LogY ^ 2) = N3.frac (2650592412989114021649) (4611925264716287612811025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G032082F01LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G032082F01LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (4611925264716287612811025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (2650592412989114021649 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 4611925264716287612811025 * 1 := rfl
  have hBridge23 : ((q11EdgeS000G032082F01LogY ^ 2) * q11EdgeS000G032082F01LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS000G032082F01LogY ^ 2) * q11EdgeS000G032082F01LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS000G032082F01LogY ^ 2) * q11EdgeS000G032082F01LogH6)) = q11EdgeS000G032082F01LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G032082F01LogY ^ 2) 5 0 q11EdgeS000G032082F01LogH6 q11EdgeS000G032082F01LogH5 q11EdgeS000G032082F01LogH6_exact hBridge32
theorem q11EdgeS000G032082F01LogH4_exact : hsum (q11EdgeS000G032082F01LogY ^ 2) 4 2 = q11EdgeS000G032082F01LogH4 := by
  have hBridge1 : q11EdgeS000G032082F01LogY = N3.frac (-51483904407) (2147539351145) := rfl
  have hInt2 : (2147539351145 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2147539351145 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4611925264716287612811025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-51483904407 : Int) * (-51483904407 : Int) * (4611925264716287612811025 : Int) = (2650592412989114021649 : Int) * 2147539351145 * 2147539351145 := rfl
  have hBridge6 : (q11EdgeS000G032082F01LogY * q11EdgeS000G032082F01LogY) = N3.frac (2650592412989114021649) (4611925264716287612811025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G032082F01LogY ^ 2) = (q11EdgeS000G032082F01LogY * q11EdgeS000G032082F01LogY) := pow_two q11EdgeS000G032082F01LogY
  have hBridge8 : (q11EdgeS000G032082F01LogY ^ 2) = N3.frac (2650592412989114021649) (4611925264716287612811025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G032082F01LogH4 = N3.frac (50755033243596065767116116) (456580601206912473668291475) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G032082F01LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (4611925264716287612811025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (50731177911879163740921275 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (2650592412989114021649 : Int) * (1 : Int) * (50731177911879163740921275 : Int) = (2650592412989114021649 : Int) * 4611925264716287612811025 * 11 := rfl
  have hBridge23 : ((q11EdgeS000G032082F01LogY ^ 2) * q11EdgeS000G032082F01LogH5) = N3.frac (2650592412989114021649) (50731177911879163740921275) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (50731177911879163740921275 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (456580601206912473668291475 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 50731177911879163740921275 + (2650592412989114021649 : Int) * 9) * (456580601206912473668291475 : Int) = (50755033243596065767116116 : Int) * 9 * 50731177911879163740921275 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS000G032082F01LogY ^ 2) * q11EdgeS000G032082F01LogH5)) = N3.frac (50755033243596065767116116) (456580601206912473668291475) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (456580601206912473668291475 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (456580601206912473668291475 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (50755033243596065767116116 : Int) * 456580601206912473668291475 = (50755033243596065767116116 : Int) * 456580601206912473668291475 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS000G032082F01LogY ^ 2) * q11EdgeS000G032082F01LogH5)) = q11EdgeS000G032082F01LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G032082F01LogY ^ 2) 4 1 q11EdgeS000G032082F01LogH5 q11EdgeS000G032082F01LogH4 q11EdgeS000G032082F01LogH5_exact hBridge32
theorem q11EdgeS000G032082F01LogH3_exact : hsum (q11EdgeS000G032082F01LogY ^ 2) 3 3 = q11EdgeS000G032082F01LogH3 := by
  have hBridge1 : q11EdgeS000G032082F01LogY = N3.frac (-51483904407) (2147539351145) := rfl
  have hInt2 : (2147539351145 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2147539351145 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4611925264716287612811025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-51483904407 : Int) * (-51483904407 : Int) * (4611925264716287612811025 : Int) = (2650592412989114021649 : Int) * 2147539351145 * 2147539351145 := rfl
  have hBridge6 : (q11EdgeS000G032082F01LogY * q11EdgeS000G032082F01LogY) = N3.frac (2650592412989114021649) (4611925264716287612811025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G032082F01LogY ^ 2) = (q11EdgeS000G032082F01LogY * q11EdgeS000G032082F01LogY) := pow_two q11EdgeS000G032082F01LogY
  have hBridge8 : (q11EdgeS000G032082F01LogY ^ 2) = N3.frac (2650592412989114021649) (4611925264716287612811025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G032082F01LogH3 = N3.frac (234073036269751884400423472836464673096978715453207) (1637778807844286767054772335014804198659081839398125) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G032082F01LogH4 = N3.frac (50755033243596065767116116) (456580601206912473668291475) := rfl
  have hInt19 : (4611925264716287612811025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (456580601206912473668291475 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (233968401120612395293538905002114885522725977056875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (2650592412989114021649 : Int) * (50755033243596065767116116 : Int) * (233968401120612395293538905002114885522725977056875 : Int) = (14947878448498443840652547764255367750391199476 : Int) * 4611925264716287612811025 * 456580601206912473668291475 := rfl
  have hBridge23 : ((q11EdgeS000G032082F01LogY ^ 2) * q11EdgeS000G032082F01LogH4) = N3.frac (14947878448498443840652547764255367750391199476) (233968401120612395293538905002114885522725977056875) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (233968401120612395293538905002114885522725977056875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1637778807844286767054772335014804198659081839398125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 233968401120612395293538905002114885522725977056875 + (14947878448498443840652547764255367750391199476 : Int) * 7) * (1637778807844286767054772335014804198659081839398125 : Int) = (234073036269751884400423472836464673096978715453207 : Int) * 7 * 233968401120612395293538905002114885522725977056875 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS000G032082F01LogY ^ 2) * q11EdgeS000G032082F01LogH4)) = N3.frac (234073036269751884400423472836464673096978715453207) (1637778807844286767054772335014804198659081839398125) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1637778807844286767054772335014804198659081839398125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1637778807844286767054772335014804198659081839398125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (234073036269751884400423472836464673096978715453207 : Int) * 1637778807844286767054772335014804198659081839398125 = (234073036269751884400423472836464673096978715453207 : Int) * 1637778807844286767054772335014804198659081839398125 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS000G032082F01LogY ^ 2) * q11EdgeS000G032082F01LogH4)) = q11EdgeS000G032082F01LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G032082F01LogY ^ 2) 3 2 q11EdgeS000G032082F01LogH4 q11EdgeS000G032082F01LogH3 q11EdgeS000G032082F01LogH4_exact hBridge32
theorem q11EdgeS000G032082F01LogH2_exact : hsum (q11EdgeS000G032082F01LogY ^ 2) 2 4 = q11EdgeS000G032082F01LogH2 := by
  have hBridge1 : q11EdgeS000G032082F01LogY = N3.frac (-51483904407) (2147539351145) := rfl
  have hInt2 : (2147539351145 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2147539351145 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4611925264716287612811025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-51483904407 : Int) * (-51483904407 : Int) * (4611925264716287612811025 : Int) = (2650592412989114021649 : Int) * 2147539351145 * 2147539351145 := rfl
  have hBridge6 : (q11EdgeS000G032082F01LogY * q11EdgeS000G032082F01LogY) = N3.frac (2650592412989114021649) (4611925264716287612811025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G032082F01LogY ^ 2) = (q11EdgeS000G032082F01LogY * q11EdgeS000G032082F01LogY) := pow_two q11EdgeS000G032082F01LogY
  have hBridge8 : (q11EdgeS000G032082F01LogY ^ 2) = N3.frac (2650592412989114021649) (4611925264716287612811025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G032082F01LogH2 = N3.frac (1511283124596819568376990429648642344809934702060262476288805024064517343968) (7553313461913988191624057997471823122111109275274272149802532322325364328125) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G032082F01LogH3 = N3.frac (234073036269751884400423472836464673096978715453207) (1637778807844286767054772335014804198659081839398125) := rfl
  have hInt19 : (4611925264716287612811025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1637778807844286767054772335014804198659081839398125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (7553313461913988191624057997471823122111109275274272149802532322325364328125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (2650592412989114021649 : Int) * (234073036269751884400423472836464673096978715453207 : Int) * (7553313461913988191624057997471823122111109275274272149802532322325364328125 : Int) = (620432214021930052178830154277720387712847005408046328298559599444478343 : Int) * 4611925264716287612811025 * 1637778807844286767054772335014804198659081839398125 := rfl
  have hBridge23 : ((q11EdgeS000G032082F01LogY ^ 2) * q11EdgeS000G032082F01LogH3) = N3.frac (620432214021930052178830154277720387712847005408046328298559599444478343) (7553313461913988191624057997471823122111109275274272149802532322325364328125) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (7553313461913988191624057997471823122111109275274272149802532322325364328125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (7553313461913988191624057997471823122111109275274272149802532322325364328125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 7553313461913988191624057997471823122111109275274272149802532322325364328125 + (620432214021930052178830154277720387712847005408046328298559599444478343 : Int) * 5) * (7553313461913988191624057997471823122111109275274272149802532322325364328125 : Int) = (1511283124596819568376990429648642344809934702060262476288805024064517343968 : Int) * 5 * 7553313461913988191624057997471823122111109275274272149802532322325364328125 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS000G032082F01LogY ^ 2) * q11EdgeS000G032082F01LogH3)) = N3.frac (1511283124596819568376990429648642344809934702060262476288805024064517343968) (7553313461913988191624057997471823122111109275274272149802532322325364328125) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (7553313461913988191624057997471823122111109275274272149802532322325364328125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (7553313461913988191624057997471823122111109275274272149802532322325364328125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1511283124596819568376990429648642344809934702060262476288805024064517343968 : Int) * 7553313461913988191624057997471823122111109275274272149802532322325364328125 = (1511283124596819568376990429648642344809934702060262476288805024064517343968 : Int) * 7553313461913988191624057997471823122111109275274272149802532322325364328125 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS000G032082F01LogY ^ 2) * q11EdgeS000G032082F01LogH3)) = q11EdgeS000G032082F01LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G032082F01LogY ^ 2) 2 3 q11EdgeS000G032082F01LogH3 q11EdgeS000G032082F01LogH2 q11EdgeS000G032082F01LogH3_exact hBridge32
theorem q11EdgeS000G032082F01LogH1_exact : hsum (q11EdgeS000G032082F01LogY ^ 2) 1 5 = q11EdgeS000G032082F01LogH1 := by
  have hBridge1 : q11EdgeS000G032082F01LogY = N3.frac (-51483904407) (2147539351145) := rfl
  have hInt2 : (2147539351145 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2147539351145 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4611925264716287612811025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-51483904407 : Int) * (-51483904407 : Int) * (4611925264716287612811025 : Int) = (2650592412989114021649 : Int) * 2147539351145 * 2147539351145 := rfl
  have hBridge6 : (q11EdgeS000G032082F01LogY * q11EdgeS000G032082F01LogY) = N3.frac (2650592412989114021649) (4611925264716287612811025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G032082F01LogY ^ 2) = (q11EdgeS000G032082F01LogY * q11EdgeS000G032082F01LogY) := pow_two q11EdgeS000G032082F01LogY
  have hBridge8 : (q11EdgeS000G032082F01LogY ^ 2) = N3.frac (2650592412989114021649) (4611925264716287612811025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G032082F01LogH1 = N3.frac (34847334574074573239905896049194462852592717901142695079039502913732039995425260125571420192712267821) (104505951561968306413189247611094809088622233221575247397859938615125253075666764585009707875152734375) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G032082F01LogH2 = N3.frac (1511283124596819568376990429648642344809934702060262476288805024064517343968) (7553313461913988191624057997471823122111109275274272149802532322325364328125) := rfl
  have hInt19 : (4611925264716287612811025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (7553313461913988191624057997471823122111109275274272149802532322325364328125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (34835317187322768804396415870364936362874077740525082465953312871708417691888921528336569291717578125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (2650592412989114021649 : Int) * (1511283124596819568376990429648642344809934702060262476288805024064517343968 : Int) * (34835317187322768804396415870364936362874077740525082465953312871708417691888921528336569291717578125 : Int) = (4005795583934811836493392943175496572880053539204204362063347341207434512112865744950300331563232 : Int) * 4611925264716287612811025 * 7553313461913988191624057997471823122111109275274272149802532322325364328125 := rfl
  have hBridge23 : ((q11EdgeS000G032082F01LogY ^ 2) * q11EdgeS000G032082F01LogH2) = N3.frac (4005795583934811836493392943175496572880053539204204362063347341207434512112865744950300331563232) (34835317187322768804396415870364936362874077740525082465953312871708417691888921528336569291717578125) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (34835317187322768804396415870364936362874077740525082465953312871708417691888921528336569291717578125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (104505951561968306413189247611094809088622233221575247397859938615125253075666764585009707875152734375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 34835317187322768804396415870364936362874077740525082465953312871708417691888921528336569291717578125 + (4005795583934811836493392943175496572880053539204204362063347341207434512112865744950300331563232 : Int) * 3) * (104505951561968306413189247611094809088622233221575247397859938615125253075666764585009707875152734375 : Int) = (34847334574074573239905896049194462852592717901142695079039502913732039995425260125571420192712267821 : Int) * 3 * 34835317187322768804396415870364936362874077740525082465953312871708417691888921528336569291717578125 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS000G032082F01LogY ^ 2) * q11EdgeS000G032082F01LogH2)) = N3.frac (34847334574074573239905896049194462852592717901142695079039502913732039995425260125571420192712267821) (104505951561968306413189247611094809088622233221575247397859938615125253075666764585009707875152734375) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (104505951561968306413189247611094809088622233221575247397859938615125253075666764585009707875152734375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (104505951561968306413189247611094809088622233221575247397859938615125253075666764585009707875152734375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (34847334574074573239905896049194462852592717901142695079039502913732039995425260125571420192712267821 : Int) * 104505951561968306413189247611094809088622233221575247397859938615125253075666764585009707875152734375 = (34847334574074573239905896049194462852592717901142695079039502913732039995425260125571420192712267821 : Int) * 104505951561968306413189247611094809088622233221575247397859938615125253075666764585009707875152734375 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS000G032082F01LogY ^ 2) * q11EdgeS000G032082F01LogH2)) = q11EdgeS000G032082F01LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G032082F01LogY ^ 2) 1 4 q11EdgeS000G032082F01LogH2 q11EdgeS000G032082F01LogH1 q11EdgeS000G032082F01LogH2_exact hBridge32
theorem q11EdgeS000G032082F01LogH0_exact : hsum (q11EdgeS000G032082F01LogY ^ 2) 0 6 = q11EdgeS000G032082F01LogH0 := by
  have hBridge1 : q11EdgeS000G032082F01LogY = N3.frac (-51483904407) (2147539351145) := rfl
  have hInt2 : (2147539351145 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2147539351145 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4611925264716287612811025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-51483904407 : Int) * (-51483904407 : Int) * (4611925264716287612811025 : Int) = (2650592412989114021649 : Int) * 2147539351145 * 2147539351145 := rfl
  have hBridge6 : (q11EdgeS000G032082F01LogY * q11EdgeS000G032082F01LogY) = N3.frac (2650592412989114021649) (4611925264716287612811025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G032082F01LogY ^ 2) = (q11EdgeS000G032082F01LogY * q11EdgeS000G032082F01LogY) := pow_two q11EdgeS000G032082F01LogY
  have hBridge8 : (q11EdgeS000G032082F01LogY ^ 2) = N3.frac (2650592412989114021649) (4611925264716287612811025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G032082F01LogH0 = N3.frac (160688668134164382595381248474661522085914443735416830803435046806749779622156520205777697896954579513989546340754112458847068) (160657879440619404161049200485564251306419435799385425565576519322678567182001755518847902640910688640337331523394936298828125) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G032082F01LogH1 = N3.frac (34847334574074573239905896049194462852592717901142695079039502913732039995425260125571420192712267821) (104505951561968306413189247611094809088622233221575247397859938615125253075666764585009707875152734375) := rfl
  have hInt19 : (4611925264716287612811025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (104505951561968306413189247611094809088622233221575247397859938615125253075666764585009707875152734375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (160657879440619404161049200485564251306419435799385425565576519322678567182001755518847902640910688640337331523394936298828125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (2650592412989114021649 : Int) * (34847334574074573239905896049194462852592717901142695079039502913732039995425260125571420192712267821 : Int) * (160657879440619404161049200485564251306419435799385425565576519322678567182001755518847902640910688640337331523394936298828125 : Int) = (30788693544978434332047989097270779495007936031405237858527484071212440154764686929795256043890873652214817359176160018943 : Int) * 4611925264716287612811025 * 104505951561968306413189247611094809088622233221575247397859938615125253075666764585009707875152734375 := rfl
  have hBridge23 : ((q11EdgeS000G032082F01LogY ^ 2) * q11EdgeS000G032082F01LogH1) = N3.frac (30788693544978434332047989097270779495007936031405237858527484071212440154764686929795256043890873652214817359176160018943) (160657879440619404161049200485564251306419435799385425565576519322678567182001755518847902640910688640337331523394936298828125) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (160657879440619404161049200485564251306419435799385425565576519322678567182001755518847902640910688640337331523394936298828125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (160657879440619404161049200485564251306419435799385425565576519322678567182001755518847902640910688640337331523394936298828125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 160657879440619404161049200485564251306419435799385425565576519322678567182001755518847902640910688640337331523394936298828125 + (30788693544978434332047989097270779495007936031405237858527484071212440154764686929795256043890873652214817359176160018943 : Int) * 1) * (160657879440619404161049200485564251306419435799385425565576519322678567182001755518847902640910688640337331523394936298828125 : Int) = (160688668134164382595381248474661522085914443735416830803435046806749779622156520205777697896954579513989546340754112458847068 : Int) * 1 * 160657879440619404161049200485564251306419435799385425565576519322678567182001755518847902640910688640337331523394936298828125 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS000G032082F01LogY ^ 2) * q11EdgeS000G032082F01LogH1)) = N3.frac (160688668134164382595381248474661522085914443735416830803435046806749779622156520205777697896954579513989546340754112458847068) (160657879440619404161049200485564251306419435799385425565576519322678567182001755518847902640910688640337331523394936298828125) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (160657879440619404161049200485564251306419435799385425565576519322678567182001755518847902640910688640337331523394936298828125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (160657879440619404161049200485564251306419435799385425565576519322678567182001755518847902640910688640337331523394936298828125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (160688668134164382595381248474661522085914443735416830803435046806749779622156520205777697896954579513989546340754112458847068 : Int) * 160657879440619404161049200485564251306419435799385425565576519322678567182001755518847902640910688640337331523394936298828125 = (160688668134164382595381248474661522085914443735416830803435046806749779622156520205777697896954579513989546340754112458847068 : Int) * 160657879440619404161049200485564251306419435799385425565576519322678567182001755518847902640910688640337331523394936298828125 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS000G032082F01LogY ^ 2) * q11EdgeS000G032082F01LogH1)) = q11EdgeS000G032082F01LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G032082F01LogY ^ 2) 0 5 q11EdgeS000G032082F01LogH1 q11EdgeS000G032082F01LogH0 q11EdgeS000G032082F01LogH1_exact hBridge32
theorem q11EdgeS000G032082F01LogP0_exact : (q11EdgeS000G032082F01LogY ^ 2) ^ (0 : Nat) = q11EdgeS000G032082F01LogP0 := by
  have hBridge1 : q11EdgeS000G032082F01LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS000G032082F01LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS000G032082F01LogP1_exact : (q11EdgeS000G032082F01LogY ^ 2) ^ (1 : Nat) = q11EdgeS000G032082F01LogP1 := by
  have hBridge1 : q11EdgeS000G032082F01LogP1 = N3.frac (2650592412989114021649) (4611925264716287612811025) := rfl
  have hBridge2 : q11EdgeS000G032082F01LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS000G032082F01LogY = N3.frac (-51483904407) (2147539351145) := rfl
  have hInt4 : (2147539351145 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2147539351145 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4611925264716287612811025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-51483904407 : Int) * (-51483904407 : Int) * (4611925264716287612811025 : Int) = (2650592412989114021649 : Int) * 2147539351145 * 2147539351145 := rfl
  have hBridge8 : (q11EdgeS000G032082F01LogY * q11EdgeS000G032082F01LogY) = N3.frac (2650592412989114021649) (4611925264716287612811025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G032082F01LogY ^ 2) = (q11EdgeS000G032082F01LogY * q11EdgeS000G032082F01LogY) := pow_two q11EdgeS000G032082F01LogY
  have hBridge10 : (q11EdgeS000G032082F01LogY ^ 2) = N3.frac (2650592412989114021649) (4611925264716287612811025) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4611925264716287612811025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4611925264716287612811025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (2650592412989114021649 : Int) * (4611925264716287612811025 : Int) = (2650592412989114021649 : Int) * 1 * 4611925264716287612811025 := rfl
  have hBridge15 : (q11EdgeS000G032082F01LogP0 * (q11EdgeS000G032082F01LogY ^ 2)) = N3.frac (2650592412989114021649) (4611925264716287612811025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (4611925264716287612811025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (4611925264716287612811025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (2650592412989114021649 : Int) * 4611925264716287612811025 = (2650592412989114021649 : Int) * 4611925264716287612811025 := rfl
  have hBridge19 : (q11EdgeS000G032082F01LogP0 * (q11EdgeS000G032082F01LogY ^ 2)) = q11EdgeS000G032082F01LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G032082F01LogY ^ 2) 0 q11EdgeS000G032082F01LogP0 q11EdgeS000G032082F01LogP1 q11EdgeS000G032082F01LogP0_exact hBridge19
theorem q11EdgeS000G032082F01LogP2_exact : (q11EdgeS000G032082F01LogY ^ 2) ^ (2 : Nat) = q11EdgeS000G032082F01LogP2 := by
  have hBridge1 : q11EdgeS000G032082F01LogP2 = N3.frac (7025640139795453985749632802598658440679201) (21269854647328399572139900454737716865702361550625) := rfl
  have hBridge2 : q11EdgeS000G032082F01LogP1 = N3.frac (2650592412989114021649) (4611925264716287612811025) := rfl
  have hBridge3 : q11EdgeS000G032082F01LogY = N3.frac (-51483904407) (2147539351145) := rfl
  have hInt4 : (2147539351145 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2147539351145 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4611925264716287612811025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-51483904407 : Int) * (-51483904407 : Int) * (4611925264716287612811025 : Int) = (2650592412989114021649 : Int) * 2147539351145 * 2147539351145 := rfl
  have hBridge8 : (q11EdgeS000G032082F01LogY * q11EdgeS000G032082F01LogY) = N3.frac (2650592412989114021649) (4611925264716287612811025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G032082F01LogY ^ 2) = (q11EdgeS000G032082F01LogY * q11EdgeS000G032082F01LogY) := pow_two q11EdgeS000G032082F01LogY
  have hBridge10 : (q11EdgeS000G032082F01LogY ^ 2) = N3.frac (2650592412989114021649) (4611925264716287612811025) := hBridge9.trans hBridge8
  have hInt11 : (4611925264716287612811025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4611925264716287612811025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (21269854647328399572139900454737716865702361550625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (2650592412989114021649 : Int) * (2650592412989114021649 : Int) * (21269854647328399572139900454737716865702361550625 : Int) = (7025640139795453985749632802598658440679201 : Int) * 4611925264716287612811025 * 4611925264716287612811025 := rfl
  have hBridge15 : (q11EdgeS000G032082F01LogP1 * (q11EdgeS000G032082F01LogY ^ 2)) = N3.frac (7025640139795453985749632802598658440679201) (21269854647328399572139900454737716865702361550625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (21269854647328399572139900454737716865702361550625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (21269854647328399572139900454737716865702361550625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (7025640139795453985749632802598658440679201 : Int) * 21269854647328399572139900454737716865702361550625 = (7025640139795453985749632802598658440679201 : Int) * 21269854647328399572139900454737716865702361550625 := rfl
  have hBridge19 : (q11EdgeS000G032082F01LogP1 * (q11EdgeS000G032082F01LogY ^ 2)) = q11EdgeS000G032082F01LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G032082F01LogY ^ 2) 1 q11EdgeS000G032082F01LogP1 q11EdgeS000G032082F01LogP2 q11EdgeS000G032082F01LogP1_exact hBridge19
theorem q11EdgeS000G032082F01LogP3_exact : (q11EdgeS000G032082F01LogY ^ 2) ^ (3 : Nat) = q11EdgeS000G032082F01LogP3 := by
  have hBridge1 : q11EdgeS000G032082F01LogP3 = N3.frac (18622108450933608740054856898446843581647412285175135800178022449) (98094980024856989501611142824309391196248172406159378568864056134095640625) := rfl
  have hBridge2 : q11EdgeS000G032082F01LogP2 = N3.frac (7025640139795453985749632802598658440679201) (21269854647328399572139900454737716865702361550625) := rfl
  have hBridge3 : q11EdgeS000G032082F01LogY = N3.frac (-51483904407) (2147539351145) := rfl
  have hInt4 : (2147539351145 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2147539351145 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4611925264716287612811025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-51483904407 : Int) * (-51483904407 : Int) * (4611925264716287612811025 : Int) = (2650592412989114021649 : Int) * 2147539351145 * 2147539351145 := rfl
  have hBridge8 : (q11EdgeS000G032082F01LogY * q11EdgeS000G032082F01LogY) = N3.frac (2650592412989114021649) (4611925264716287612811025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G032082F01LogY ^ 2) = (q11EdgeS000G032082F01LogY * q11EdgeS000G032082F01LogY) := pow_two q11EdgeS000G032082F01LogY
  have hBridge10 : (q11EdgeS000G032082F01LogY ^ 2) = N3.frac (2650592412989114021649) (4611925264716287612811025) := hBridge9.trans hBridge8
  have hInt11 : (21269854647328399572139900454737716865702361550625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4611925264716287612811025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (98094980024856989501611142824309391196248172406159378568864056134095640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7025640139795453985749632802598658440679201 : Int) * (2650592412989114021649 : Int) * (98094980024856989501611142824309391196248172406159378568864056134095640625 : Int) = (18622108450933608740054856898446843581647412285175135800178022449 : Int) * 21269854647328399572139900454737716865702361550625 * 4611925264716287612811025 := rfl
  have hBridge15 : (q11EdgeS000G032082F01LogP2 * (q11EdgeS000G032082F01LogY ^ 2)) = N3.frac (18622108450933608740054856898446843581647412285175135800178022449) (98094980024856989501611142824309391196248172406159378568864056134095640625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (98094980024856989501611142824309391196248172406159378568864056134095640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (98094980024856989501611142824309391196248172406159378568864056134095640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (18622108450933608740054856898446843581647412285175135800178022449 : Int) * 98094980024856989501611142824309391196248172406159378568864056134095640625 = (18622108450933608740054856898446843581647412285175135800178022449 : Int) * 98094980024856989501611142824309391196248172406159378568864056134095640625 := rfl
  have hBridge19 : (q11EdgeS000G032082F01LogP2 * (q11EdgeS000G032082F01LogY ^ 2)) = q11EdgeS000G032082F01LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G032082F01LogY ^ 2) 2 q11EdgeS000G032082F01LogP2 q11EdgeS000G032082F01LogP3 q11EdgeS000G032082F01LogP2_exact hBridge19
theorem q11EdgeS000G032082F01LogP4_exact : (q11EdgeS000G032082F01LogY ^ 2) ^ (4 : Nat) = q11EdgeS000G032082F01LogP4 := by
  have hBridge1 : q11EdgeS000G032082F01LogP4 = N3.frac (49359619373905086223653055488341373522563481699414110297144962386098856422674193998401) (452406716718477516940213193121622550167195814812014057999393673658550879115440539329046354437890625) := rfl
  have hBridge2 : q11EdgeS000G032082F01LogP3 = N3.frac (18622108450933608740054856898446843581647412285175135800178022449) (98094980024856989501611142824309391196248172406159378568864056134095640625) := rfl
  have hBridge3 : q11EdgeS000G032082F01LogY = N3.frac (-51483904407) (2147539351145) := rfl
  have hInt4 : (2147539351145 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2147539351145 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4611925264716287612811025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-51483904407 : Int) * (-51483904407 : Int) * (4611925264716287612811025 : Int) = (2650592412989114021649 : Int) * 2147539351145 * 2147539351145 := rfl
  have hBridge8 : (q11EdgeS000G032082F01LogY * q11EdgeS000G032082F01LogY) = N3.frac (2650592412989114021649) (4611925264716287612811025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G032082F01LogY ^ 2) = (q11EdgeS000G032082F01LogY * q11EdgeS000G032082F01LogY) := pow_two q11EdgeS000G032082F01LogY
  have hBridge10 : (q11EdgeS000G032082F01LogY ^ 2) = N3.frac (2650592412989114021649) (4611925264716287612811025) := hBridge9.trans hBridge8
  have hInt11 : (98094980024856989501611142824309391196248172406159378568864056134095640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4611925264716287612811025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (452406716718477516940213193121622550167195814812014057999393673658550879115440539329046354437890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (18622108450933608740054856898446843581647412285175135800178022449 : Int) * (2650592412989114021649 : Int) * (452406716718477516940213193121622550167195814812014057999393673658550879115440539329046354437890625 : Int) = (49359619373905086223653055488341373522563481699414110297144962386098856422674193998401 : Int) * 98094980024856989501611142824309391196248172406159378568864056134095640625 * 4611925264716287612811025 := rfl
  have hBridge15 : (q11EdgeS000G032082F01LogP3 * (q11EdgeS000G032082F01LogY ^ 2)) = N3.frac (49359619373905086223653055488341373522563481699414110297144962386098856422674193998401) (452406716718477516940213193121622550167195814812014057999393673658550879115440539329046354437890625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (452406716718477516940213193121622550167195814812014057999393673658550879115440539329046354437890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (452406716718477516940213193121622550167195814812014057999393673658550879115440539329046354437890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (49359619373905086223653055488341373522563481699414110297144962386098856422674193998401 : Int) * 452406716718477516940213193121622550167195814812014057999393673658550879115440539329046354437890625 = (49359619373905086223653055488341373522563481699414110297144962386098856422674193998401 : Int) * 452406716718477516940213193121622550167195814812014057999393673658550879115440539329046354437890625 := rfl
  have hBridge19 : (q11EdgeS000G032082F01LogP3 * (q11EdgeS000G032082F01LogY ^ 2)) = q11EdgeS000G032082F01LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G032082F01LogY ^ 2) 3 q11EdgeS000G032082F01LogP3 q11EdgeS000G032082F01LogP4 q11EdgeS000G032082F01LogP3_exact hBridge19
theorem q11EdgeS000G032082F01LogP5_exact : (q11EdgeS000G032082F01LogY ^ 2) ^ (5 : Nat) = q11EdgeS000G032082F01LogP5 := by
  have hBridge1 : q11EdgeS000G032082F01LogP5 = N3.frac (130832232620503303978607679078706179106724762978267156626954606167685359264272758328688736150220032585383249) (2086465966761290963130509097215120146836616049342667864488006744450371002363659162582440294037801151173212097706427744140625) := rfl
  have hBridge2 : q11EdgeS000G032082F01LogP4 = N3.frac (49359619373905086223653055488341373522563481699414110297144962386098856422674193998401) (452406716718477516940213193121622550167195814812014057999393673658550879115440539329046354437890625) := rfl
  have hBridge3 : q11EdgeS000G032082F01LogY = N3.frac (-51483904407) (2147539351145) := rfl
  have hInt4 : (2147539351145 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2147539351145 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4611925264716287612811025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-51483904407 : Int) * (-51483904407 : Int) * (4611925264716287612811025 : Int) = (2650592412989114021649 : Int) * 2147539351145 * 2147539351145 := rfl
  have hBridge8 : (q11EdgeS000G032082F01LogY * q11EdgeS000G032082F01LogY) = N3.frac (2650592412989114021649) (4611925264716287612811025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G032082F01LogY ^ 2) = (q11EdgeS000G032082F01LogY * q11EdgeS000G032082F01LogY) := pow_two q11EdgeS000G032082F01LogY
  have hBridge10 : (q11EdgeS000G032082F01LogY ^ 2) = N3.frac (2650592412989114021649) (4611925264716287612811025) := hBridge9.trans hBridge8
  have hInt11 : (452406716718477516940213193121622550167195814812014057999393673658550879115440539329046354437890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4611925264716287612811025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2086465966761290963130509097215120146836616049342667864488006744450371002363659162582440294037801151173212097706427744140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (49359619373905086223653055488341373522563481699414110297144962386098856422674193998401 : Int) * (2650592412989114021649 : Int) * (2086465966761290963130509097215120146836616049342667864488006744450371002363659162582440294037801151173212097706427744140625 : Int) = (130832232620503303978607679078706179106724762978267156626954606167685359264272758328688736150220032585383249 : Int) * 452406716718477516940213193121622550167195814812014057999393673658550879115440539329046354437890625 * 4611925264716287612811025 := rfl
  have hBridge15 : (q11EdgeS000G032082F01LogP4 * (q11EdgeS000G032082F01LogY ^ 2)) = N3.frac (130832232620503303978607679078706179106724762978267156626954606167685359264272758328688736150220032585383249) (2086465966761290963130509097215120146836616049342667864488006744450371002363659162582440294037801151173212097706427744140625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (2086465966761290963130509097215120146836616049342667864488006744450371002363659162582440294037801151173212097706427744140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2086465966761290963130509097215120146836616049342667864488006744450371002363659162582440294037801151173212097706427744140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (130832232620503303978607679078706179106724762978267156626954606167685359264272758328688736150220032585383249 : Int) * 2086465966761290963130509097215120146836616049342667864488006744450371002363659162582440294037801151173212097706427744140625 = (130832232620503303978607679078706179106724762978267156626954606167685359264272758328688736150220032585383249 : Int) * 2086465966761290963130509097215120146836616049342667864488006744450371002363659162582440294037801151173212097706427744140625 := rfl
  have hBridge19 : (q11EdgeS000G032082F01LogP4 * (q11EdgeS000G032082F01LogY ^ 2)) = q11EdgeS000G032082F01LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G032082F01LogY ^ 2) 4 q11EdgeS000G032082F01LogP4 q11EdgeS000G032082F01LogP5 q11EdgeS000G032082F01LogP4_exact hBridge19
theorem q11EdgeS000G032082F01LogP6_exact : (q11EdgeS000G032082F01LogY ^ 2) ^ (6 : Nat) = q11EdgeS000G032082F01LogP6 := by
  have hBridge1 : q11EdgeS000G032082F01LogP6 = N3.frac (346782923158332928915210433503722332834930622938572474954191527852934465011259481291874393743406886127480768138078840392347957601) (9622625106077091776659379973338753056952594639070902398625866995514448978392599575114013794184606283786358177219429338858578553693390834629150390625) := rfl
  have hBridge2 : q11EdgeS000G032082F01LogP5 = N3.frac (130832232620503303978607679078706179106724762978267156626954606167685359264272758328688736150220032585383249) (2086465966761290963130509097215120146836616049342667864488006744450371002363659162582440294037801151173212097706427744140625) := rfl
  have hBridge3 : q11EdgeS000G032082F01LogY = N3.frac (-51483904407) (2147539351145) := rfl
  have hInt4 : (2147539351145 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2147539351145 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4611925264716287612811025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-51483904407 : Int) * (-51483904407 : Int) * (4611925264716287612811025 : Int) = (2650592412989114021649 : Int) * 2147539351145 * 2147539351145 := rfl
  have hBridge8 : (q11EdgeS000G032082F01LogY * q11EdgeS000G032082F01LogY) = N3.frac (2650592412989114021649) (4611925264716287612811025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G032082F01LogY ^ 2) = (q11EdgeS000G032082F01LogY * q11EdgeS000G032082F01LogY) := pow_two q11EdgeS000G032082F01LogY
  have hBridge10 : (q11EdgeS000G032082F01LogY ^ 2) = N3.frac (2650592412989114021649) (4611925264716287612811025) := hBridge9.trans hBridge8
  have hInt11 : (2086465966761290963130509097215120146836616049342667864488006744450371002363659162582440294037801151173212097706427744140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4611925264716287612811025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (9622625106077091776659379973338753056952594639070902398625866995514448978392599575114013794184606283786358177219429338858578553693390834629150390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (130832232620503303978607679078706179106724762978267156626954606167685359264272758328688736150220032585383249 : Int) * (2650592412989114021649 : Int) * (9622625106077091776659379973338753056952594639070902398625866995514448978392599575114013794184606283786358177219429338858578553693390834629150390625 : Int) = (346782923158332928915210433503722332834930622938572474954191527852934465011259481291874393743406886127480768138078840392347957601 : Int) * 2086465966761290963130509097215120146836616049342667864488006744450371002363659162582440294037801151173212097706427744140625 * 4611925264716287612811025 := rfl
  have hBridge15 : (q11EdgeS000G032082F01LogP5 * (q11EdgeS000G032082F01LogY ^ 2)) = N3.frac (346782923158332928915210433503722332834930622938572474954191527852934465011259481291874393743406886127480768138078840392347957601) (9622625106077091776659379973338753056952594639070902398625866995514448978392599575114013794184606283786358177219429338858578553693390834629150390625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (9622625106077091776659379973338753056952594639070902398625866995514448978392599575114013794184606283786358177219429338858578553693390834629150390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (9622625106077091776659379973338753056952594639070902398625866995514448978392599575114013794184606283786358177219429338858578553693390834629150390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (346782923158332928915210433503722332834930622938572474954191527852934465011259481291874393743406886127480768138078840392347957601 : Int) * 9622625106077091776659379973338753056952594639070902398625866995514448978392599575114013794184606283786358177219429338858578553693390834629150390625 = (346782923158332928915210433503722332834930622938572474954191527852934465011259481291874393743406886127480768138078840392347957601 : Int) * 9622625106077091776659379973338753056952594639070902398625866995514448978392599575114013794184606283786358177219429338858578553693390834629150390625 := rfl
  have hBridge19 : (q11EdgeS000G032082F01LogP5 * (q11EdgeS000G032082F01LogY ^ 2)) = q11EdgeS000G032082F01LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G032082F01LogY ^ 2) 5 q11EdgeS000G032082F01LogP5 q11EdgeS000G032082F01LogP6 q11EdgeS000G032082F01LogP5_exact hBridge19
def q11EdgeS000G032082F01LogPositive : QI := ⟨((1497882642749 : Rat) / 549755813888), ((748941321375 : Rat) / 274877906944)⟩
theorem q11EdgeS000G032082F01LogPositive_exact : logPos q11EdgeS000G032082F01LogArgument q11EdgeS000G032082F01LogK = q11EdgeS000G032082F01LogPositive := by
  refine q11LogPos082_exact q11EdgeS000G032082F01LogArgument q11EdgeS000G032082F01LogK q11EdgeS000G032082F01LogDown q11EdgeS000G032082F01LogUp q11EdgeS000G032082F01LogY q11EdgeS000G032082F01LogH0 q11EdgeS000G032082F01LogP6 q11EdgeS000G032082F01LogPositive
    q11EdgeS000G032082F01LogDown_exact q11EdgeS000G032082F01LogUp_exact q11EdgeS000G032082F01LogY_exact q11EdgeS000G032082F01LogH0_exact q11EdgeS000G032082F01LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G032082F01LogDown = N3.frac (1048027723369) (1099511627776) := rfl
  have hBridge5 : q11EdgeS000G032082F01LogUp = N3.frac (524013861685) (549755813888) := rfl
  have hBridge6 : q11EdgeS000G032082F01LogY = N3.frac (-51483904407) (2147539351145) := rfl
  have hBridge7 : q11EdgeS000G032082F01LogH0 = N3.frac (160688668134164382595381248474661522085914443735416830803435046806749779622156520205777697896954579513989546340754112458847068) (160657879440619404161049200485564251306419435799385425565576519322678567182001755518847902640910688640337331523394936298828125) := rfl
  have hBridge8 : q11EdgeS000G032082F01LogP6 = N3.frac (346782923158332928915210433503722332834930622938572474954191527852934465011259481291874393743406886127480768138078840392347957601) (9622625106077091776659379973338753056952594639070902398625866995514448978392599575114013794184606283786358177219429338858578553693390834629150390625) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt11 : (0 : Int) * 1099511627776 < (1048027723369 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1048027723368 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS000G032082F01LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (2147539351145 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2147539351144 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-51483904407 : Int) * 1 < (0 : Int) * 2147539351145 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 51483904406 rfl
  have hBridge16 : q11EdgeS000G032082F01LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS000G032082F01LogY) = N3.frac (51483904407) (2147539351145) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-51483904407) (2147539351145))
  have hInt18 : (2147539351145 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (160657879440619404161049200485564251306419435799385425565576519322678567182001755518847902640910688640337331523394936298828125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (345019118170239430768916113093189671189795713729829161208867892954072685049434341169197547655405472214565155213672315886763959386376953125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-51483904407 : Int) * (160688668134164382595381248474661522085914443735416830803435046806749779622156520205777697896954579513989546340754112458847068 : Int) * (345019118170239430768916113093189671189795713729829161208867892954072685049434341169197547655405472214565155213672315886763959386376953125 : Int) = (-8272880029507466124364782756189788364752338462454780117382942957032276256435422865466022967619334508119118323004681374123410170344228676 : Int) * 2147539351145 * 160657879440619404161049200485564251306419435799385425565576519322678567182001755518847902640910688640337331523394936298828125 := rfl
  have hBridge22 : (q11EdgeS000G032082F01LogY * q11EdgeS000G032082F01LogH0) = N3.frac (-8272880029507466124364782756189788364752338462454780117382942957032276256435422865466022967619334508119118323004681374123410170344228676) (345019118170239430768916113093189671189795713729829161208867892954072685049434341169197547655405472214565155213672315886763959386376953125) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (345019118170239430768916113093189671189795713729829161208867892954072685049434341169197547655405472214565155213672315886763959386376953125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (345019118170239430768916113093189671189795713729829161208867892954072685049434341169197547655405472214565155213672315886763959386376953125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-8272880029507466124364782756189788364752338462454780117382942957032276256435422865466022967619334508119118323004681374123410170344228676 : Int) * (345019118170239430768916113093189671189795713729829161208867892954072685049434341169197547655405472214565155213672315886763959386376953125 : Int) = (-16545760059014932248729565512379576729504676924909560234765885914064552512870845730932045935238669016238236646009362748246820340688457352 : Int) * 1 * 345019118170239430768916113093189671189795713729829161208867892954072685049434341169197547655405472214565155213672315886763959386376953125 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS000G032082F01LogY * q11EdgeS000G032082F01LogH0)) = N3.frac (-16545760059014932248729565512379576729504676924909560234765885914064552512870845730932045935238669016238236646009362748246820340688457352) (345019118170239430768916113093189671189795713729829161208867892954072685049434341169197547655405472214565155213672315886763959386376953125) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (2147539351145 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (9622625106077091776659379973338753056952594639070902398625866995514448978392599575114013794184606283786358177219429338858578553693390834629150390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (20664966076616384470395700123621913139211360322214531202794618547160170384529451416610151872959788953029845373708378202659528122115717096274375626585435791015625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (51483904407 : Int) * (346782923158332928915210433503722332834930622938572474954191527852934465011259481291874393743406886127480768138078840392347957601 : Int) * (20664966076616384470395700123621913139211360322214531202794618547160170384529451416610151872959788953029845373708378202659528122115717096274375626585435791015625 : Int) = (17853738865863639037751020166794670662344605501846426733582998323949755951075369313503266153336639011892754282551782395389052623411573047607 : Int) * 2147539351145 * 9622625106077091776659379973338753056952594639070902398625866995514448978392599575114013794184606283786358177219429338858578553693390834629150390625 := rfl
  have hBridge32 : ((-q11EdgeS000G032082F01LogY) * q11EdgeS000G032082F01LogP6) = N3.frac (17853738865863639037751020166794670662344605501846426733582998323949755951075369313503266153336639011892754282551782395389052623411573047607) (20664966076616384470395700123621913139211360322214531202794618547160170384529451416610151872959788953029845373708378202659528122115717096274375626585435791015625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (2147539351145 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (2147539351145 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (4611925264716287612811025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-51483904407 : Int) * (-51483904407 : Int) * (4611925264716287612811025 : Int) = (2650592412989114021649 : Int) * 2147539351145 * 2147539351145 := rfl
  have hBridge37 : (q11EdgeS000G032082F01LogY * q11EdgeS000G032082F01LogY) = N3.frac (2650592412989114021649) (4611925264716287612811025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS000G032082F01LogY ^ 2) = (q11EdgeS000G032082F01LogY * q11EdgeS000G032082F01LogY) := pow_two q11EdgeS000G032082F01LogY
  have hBridge39 : (q11EdgeS000G032082F01LogY ^ 2) = N3.frac (2650592412989114021649) (4611925264716287612811025) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (4611925264716287612811025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (4611925264716287612811025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 4611925264716287612811025 - (2650592412989114021649 : Int) * 1) * (4611925264716287612811025 : Int) = (4609274672303298498789376 : Int) * 1 * 4611925264716287612811025 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS000G032082F01LogY ^ 2)) = N3.frac (4609274672303298498789376) (4611925264716287612811025) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (20664966076616384470395700123621913139211360322214531202794618547160170384529451416610151872959788953029845373708378202659528122115717096274375626585435791015625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (4611925264716287612811025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (20653089387564978870305590442213829742843376300507698784847415902593007878145416972792515509511595967957653300023639598165358499696737621707078814924800000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (4609274672303298498789376 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (17853738865863639037751020166794670662344605501846426733582998323949755951075369313503266153336639011892754282551782395389052623411573047607 : Int) * 4611925264716287612811025 * (20653089387564978870305590442213829742843376300507698784847415902593007878145416972792515509511595967957653300023639598165358499696737621707078814924800000000000 : Int) = (17853738865863639037751020166794670662344605501846426733582998323949755951075369313503266153336639011892754282551782395389052623411573047607 : Int) * 20664966076616384470395700123621913139211360322214531202794618547160170384529451416610151872959788953029845373708378202659528122115717096274375626585435791015625 * (4609274672303298498789376 : Int) := rfl
  have hBridge50 : (((-q11EdgeS000G032082F01LogY) * q11EdgeS000G032082F01LogP6) / ((1 : Rat) - (q11EdgeS000G032082F01LogY ^ 2))) = N3.frac (17853738865863639037751020166794670662344605501846426733582998323949755951075369313503266153336639011892754282551782395389052623411573047607) (20653089387564978870305590442213829742843376300507698784847415902593007878145416972792515509511595967957653300023639598165358499696737621707078814924800000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (20653089387564978870305590442213829742843376300507698784847415902593007878145416972792515509511595967957653300023639598165358499696737621707078814924800000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (10326544693782489435152795221106914871421688150253849392423707951296503939072708486396257754755797983978826650011819799082679249848368810853539407462400000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (17853738865863639037751020166794670662344605501846426733582998323949755951075369313503266153336639011892754282551782395389052623411573047607 : Int) * (10326544693782489435152795221106914871421688150253849392423707951296503939072708486396257754755797983978826650011819799082679249848368810853539407462400000000000 : Int) = (17853738865863639037751020166794670662344605501846426733582998323949755951075369313503266153336639011892754282551782395389052623411573047607 : Int) * 1 * 20653089387564978870305590442213829742843376300507698784847415902593007878145416972792515509511595967957653300023639598165358499696737621707078814924800000000000 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS000G032082F01LogY) * q11EdgeS000G032082F01LogP6) / ((1 : Rat) - (q11EdgeS000G032082F01LogY ^ 2)))) = N3.frac (17853738865863639037751020166794670662344605501846426733582998323949755951075369313503266153336639011892754282551782395389052623411573047607) (10326544693782489435152795221106914871421688150253849392423707951296503939072708486396257754755797983978826650011819799082679249848368810853539407462400000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hBridge61 : (q11EdgeS000G032082F01LogK : Rat) = (4 : Rat) := by simp only [q11EdgeS000G032082F01LogK, Int.cast_ofNat]
  have hBridge62 : (q11EdgeS000G032082F01LogK : Rat) = N3.frac (4) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (4 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS000G032082F01LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((524013861685 : Int) * 1099511627776 - (1048027723369 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := rfl
  have hBridge71 : (q11EdgeS000G032082F01LogUp - q11EdgeS000G032082F01LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (1048027723369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (1048027723369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 1099511627776 * (1048027723369 : Int) = (1 : Int) * 1099511627776 * (1048027723369 : Int) := rfl
  have hBridge77 : ((q11EdgeS000G032082F01LogUp - q11EdgeS000G032082F01LogDown) / q11EdgeS000G032082F01LogDown) = N3.frac (1) (1048027723369) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (345019118170239430768916113093189671189795713729829161208867892954072685049434341169197547655405472214565155213672315886763959386376953125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (10326544693782489435152795221106914871421688150253849392423707951296503939072708486396257754755797983978826650011819799082679249848368810853539407462400000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (14457162571295485209213913309549680819990363410355389149393191131815105514701791880954760856658117177570357310016547718715750949787716335194955170447360000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-16545760059014932248729565512379576729504676924909560234765885914064552512870845730932045935238669016238236646009362748246820340688457352 : Int) * 10326544693782489435152795221106914871421688150253849392423707951296503939072708486396257754755797983978826650011819799082679249848368810853539407462400000000000 - (17853738865863639037751020166794670662344605501846426733582998323949755951075369313503266153336639011892754282551782395389052623411573047607 : Int) * 345019118170239430768916113093189671189795713729829161208867892954072685049434341169197547655405472214565155213672315886763959386376953125) * (14457162571295485209213913309549680819990363410355389149393191131815105514701791880954760856658117177570357310016547718715750949787716335194955170447360000000000 : Int) = (-693308661582045969762210113473411787891551228136813842895415029981328088971045607165355837104391769434024292312056203422283066059485377050749473655048465963853 : Int) * 345019118170239430768916113093189671189795713729829161208867892954072685049434341169197547655405472214565155213672315886763959386376953125 * 10326544693782489435152795221106914871421688150253849392423707951296503939072708486396257754755797983978826650011819799082679249848368810853539407462400000000000 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS000G032082F01LogY * q11EdgeS000G032082F01LogH0)) - ((2 : Rat) * (((-q11EdgeS000G032082F01LogY) * q11EdgeS000G032082F01LogP6) / ((1 : Rat) - (q11EdgeS000G032082F01LogY ^ 2))))) = N3.frac (-693308661582045969762210113473411787891551228136813842895415029981328088971045607165355837104391769434024292312056203422283066059485377050749473655048465963853) (14457162571295485209213913309549680819990363410355389149393191131815105514701791880954760856658117177570357310016547718715750949787716335194955170447360000000000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (4 : Int) * (693147180559945309417 : Int) * (250000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS000G032082F01LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (250000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (14457162571295485209213913309549680819990363410355389149393191131815105514701791880954760856658117177570357310016547718715750949787716335194955170447360000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (705916141176537363731148110817855508788591963396259235810214410733159448960048431687244182454009627811052603028151744077917526845103336679441170432000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-693308661582045969762210113473411787891551228136813842895415029981328088971045607165355837104391769434024292312056203422283066059485377050749473655048465963853 : Int) * 250000000000000000000 + (693147180559945309417 : Int) * 14457162571295485209213913309549680819990363410355389149393191131815105514701791880954760856658117177570357310016547718715750949787716335194955170447360000000000) * (705916141176537363731148110817855508788591963396259235810214410733159448960048431687244182454009627811052603028151744077917526845103336679441170432000000000000000000000 : Int) = (1923362169881781913346426423226349033351705223771857743115304512873775682182121849942099049483674257938401514752269181631279068683445796790629885153283059743638226466951 : Int) * 14457162571295485209213913309549680819990363410355389149393191131815105514701791880954760856658117177570357310016547718715750949787716335194955170447360000000000 * 250000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS000G032082F01LogY * q11EdgeS000G032082F01LogH0)) - ((2 : Rat) * (((-q11EdgeS000G032082F01LogY) * q11EdgeS000G032082F01LogP6) / ((1 : Rat) - (q11EdgeS000G032082F01LogY ^ 2))))) + ((q11EdgeS000G032082F01LogK : Rat) * L2.lo)) = N3.frac (1923362169881781913346426423226349033351705223771857743115304512873775682182121849942099049483674257938401514752269181631279068683445796790629885153283059743638226466951) (705916141176537363731148110817855508788591963396259235810214410733159448960048431687244182454009627811052603028151744077917526845103336679441170432000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (345019118170239430768916113093189671189795713729829161208867892954072685049434341169197547655405472214565155213672315886763959386376953125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (10326544693782489435152795221106914871421688150253849392423707951296503939072708486396257754755797983978826650011819799082679249848368810853539407462400000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (72285812856477426046069566547748404099951817051776945746965955659075527573508959404773804283290585887851786550082738593578754748938581675974775852236800000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-16545760059014932248729565512379576729504676924909560234765885914064552512870845730932045935238669016238236646009362748246820340688457352 : Int) * 10326544693782489435152795221106914871421688150253849392423707951296503939072708486396257754755797983978826650011819799082679249848368810853539407462400000000000 + (17853738865863639037751020166794670662344605501846426733582998323949755951075369313503266153336639011892754282551782395389052623411573047607 : Int) * 345019118170239430768916113093189671189795713729829161208867892954072685049434341169197547655405472214565155213672315886763959386376953125) * (72285812856477426046069566547748404099951817051776945746965955659075527573508959404773804283290585887851786550082738593578754748938581675974775852236800000000000 : Int) = (-3466543307910229848561098223244967992929241858348943825204250672880790470585066059291482602206903676781075735413568070944916770341701931718300631547480307152767 : Int) * 345019118170239430768916113093189671189795713729829161208867892954072685049434341169197547655405472214565155213672315886763959386376953125 * 10326544693782489435152795221106914871421688150253849392423707951296503939072708486396257754755797983978826650011819799082679249848368810853539407462400000000000 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS000G032082F01LogY * q11EdgeS000G032082F01LogH0)) + ((2 : Rat) * (((-q11EdgeS000G032082F01LogY) * q11EdgeS000G032082F01LogP6) / ((1 : Rat) - (q11EdgeS000G032082F01LogY ^ 2))))) = N3.frac (-3466543307910229848561098223244967992929241858348943825204250672880790470585066059291482602206903676781075735413568070944916770341701931718300631547480307152767) (72285812856477426046069566547748404099951817051776945746965955659075527573508959404773804283290585887851786550082738593578754748938581675974775852236800000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (72285812856477426046069566547748404099951817051776945746965955659075527573508959404773804283290585887851786550082738593578754748938581675974775852236800000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (1048027723369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (72285812856477426046069566547748404099951817051776945746965955659075527573508959404773804283290585887851786550082738593578754748938581675974775852236800000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-3466543307910229848561098223244967992929241858348943825204250672880790470585066059291482602206903676781075735413568070944916770341701931718300631547480307152767 : Int) * 1048027723369 + (1 : Int) * 72285812856477426046069566547748404099951817051776945746965955659075527573508959404773804283290585887851786550082738593578754748938581675974775852236800000000000) * (72285812856477426046069566547748404099951817051776945746965955659075527573508959404773804283290585887851786550082738593578754748938581675974775852236800000000000 : Int) = (-3466543307841256660882334576844169699327371334394434280505343005003125915510870463082878505572907581025748062126307257609463144681461294285935890120280307152767 : Int) * 72285812856477426046069566547748404099951817051776945746965955659075527573508959404773804283290585887851786550082738593578754748938581675974775852236800000000000 * 1048027723369 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS000G032082F01LogY * q11EdgeS000G032082F01LogH0)) + ((2 : Rat) * (((-q11EdgeS000G032082F01LogY) * q11EdgeS000G032082F01LogP6) / ((1 : Rat) - (q11EdgeS000G032082F01LogY ^ 2))))) + ((q11EdgeS000G032082F01LogUp - q11EdgeS000G032082F01LogDown) / q11EdgeS000G032082F01LogDown)) = N3.frac (-3466543307841256660882334576844169699327371334394434280505343005003125915510870463082878505572907581025748062126307257609463144681461294285935890120280307152767) (72285812856477426046069566547748404099951817051776945746965955659075527573508959404773804283290585887851786550082738593578754748938581675974775852236800000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (125000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (4 : Int) * (693147180559945309418 : Int) * (125000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS000G032082F01LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (125000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (72285812856477426046069566547748404099951817051776945746965955659075527573508959404773804283290585887851786550082738593578754748938581675974775852236800000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (125000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (705916141176537363731148110817855508788591963396259235810214410733159448960048431687244182454009627811052603028151744077917526845103336679441170432000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-3466543307841256660882334576844169699327371334394434280505343005003125915510870463082878505572907581025748062126307257609463144681461294285935890120280307152767 : Int) * 125000000000000000000 + (346573590279972654709 : Int) * 72285812856477426046069566547748404099951817051776945746965955659075527573508959404773804283290585887851786550082738593578754748938581675974775852236800000000000) * (705916141176537363731148110817855508788591963396259235810214410733159448960048431687244182454009627811052603028151744077917526845103336679441170432000000000000000000000 : Int) = (1923362169882455479637616454886005273042278105339051381302526577454934103200991199506358842357141905436091637960932620137659530908214317741236589227020524092958510679929 : Int) * 72285812856477426046069566547748404099951817051776945746965955659075527573508959404773804283290585887851786550082738593578754748938581675974775852236800000000000 * 125000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS000G032082F01LogY * q11EdgeS000G032082F01LogH0)) + ((2 : Rat) * (((-q11EdgeS000G032082F01LogY) * q11EdgeS000G032082F01LogP6) / ((1 : Rat) - (q11EdgeS000G032082F01LogY ^ 2))))) + ((q11EdgeS000G032082F01LogUp - q11EdgeS000G032082F01LogDown) / q11EdgeS000G032082F01LogDown)) + ((q11EdgeS000G032082F01LogK : Rat) * L2.hi)) = N3.frac (1923362169882455479637616454886005273042278105339051381302526577454934103200991199506358842357141905436091637960932620137659530908214317741236589227020524092958510679929) (705916141176537363731148110817855508788591963396259235810214410733159448960048431687244182454009627811052603028151744077917526845103336679441170432000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (705916141176537363731148110817855508788591963396259235810214410733159448960048431687244182454009627811052603028151744077917526845103336679441170432000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (2995765285498 : Int) * 705916141176537363731148110817855508788591963396259235810214410733159448960048431687244182454009627811052603028151744077917526845103336679441170432000000000000000000000 ≤ (1923362169881781913346426423226349033351705223771857743115304512873775682182121849942099049483674257938401514752269181631279068683445796790629885153283059743638226466951 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 121543953857905274644268791889272345494722320011842693146595829793785765969519153841300768982017314204496356277817278633716663132288442922436294077523643135019477630976 rfl
  have hInt115 : (1923362169881781913346426423226349033351705223771857743115304512873775682182121849942099049483674257938401514752269181631279068683445796790629885153283059743638226466951 : Int) * 1099511627776 < ((2995765285498 : Int)+1) * 705916141176537363731148110817855508788591963396259235810214410733159448960048431687244182454009627811052603028151744077917526845103336679441170432000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 584372187318632089086879318928583163293869643384416542663618580939373682990529277845943413471992313606556246750334465444200863712814893757004876354476356864980522369023 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS000G032082F01LogY * q11EdgeS000G032082F01LogH0)) - ((2 : Rat) * (((-q11EdgeS000G032082F01LogY) * q11EdgeS000G032082F01LogP6) / ((1 : Rat) - (q11EdgeS000G032082F01LogY ^ 2))))) + ((q11EdgeS000G032082F01LogK : Rat) * L2.lo))) = N3.frac (2995765285498) 1099511627776 := root129_rdn_cert (2995765285498 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (705916141176537363731148110817855508788591963396259235810214410733159448960048431687244182454009627811052603028151744077917526845103336679441170432000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((2995765285500 : Int)-1) * 705916141176537363731148110817855508788591963396259235810214410733159448960048431687244182454009627811052603028151744077917526845103336679441170432000000000000000000000 < (1923362169882455479637616454886005273042278105339051381302526577454934103200991199506358842357141905436091637960932620137659530908214317741236589227020524092958510679929 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 156221781922762829166727611848424410614073400039709528549272573247597267483111897009074088386648255588977130737325717274313991492721197136404882441438017321415322107903 rfl
  have hInt119 : (1923362169882455479637616454886005273042278105339051381302526577454934103200991199506358842357141905436091637960932620137659530908214317741236589227020524092958510679929 : Int) * 1099511627776 ≤ (2995765285500 : Int) * 705916141176537363731148110817855508788591963396259235810214410733159448960048431687244182454009627811052603028151744077917526845103336679441170432000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 549694359253774534564420498969431098174518563356549707260941837485562181476936534678170094067361372222075472290826026803603535352382139543036287990561982678584677892096 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS000G032082F01LogY * q11EdgeS000G032082F01LogH0)) + ((2 : Rat) * (((-q11EdgeS000G032082F01LogY) * q11EdgeS000G032082F01LogP6) / ((1 : Rat) - (q11EdgeS000G032082F01LogY ^ 2))))) + ((q11EdgeS000G032082F01LogUp - q11EdgeS000G032082F01LogDown) / q11EdgeS000G032082F01LogDown)) + ((q11EdgeS000G032082F01LogK : Rat) * L2.hi))) = N3.frac (2995765285500) 1099511627776 := root129_rup_cert (2995765285500 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS000G032082F01LogPositive.lo = N3.frac (1497882642749) (549755813888) := rfl
  have hBridge122 : q11EdgeS000G032082F01LogPositive.hi = N3.frac (748941321375) (274877906944) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (2995765285498 : Int) * 549755813888 = (1497882642749 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS000G032082F01LogY * q11EdgeS000G032082F01LogH0)) - ((2 : Rat) * (((-q11EdgeS000G032082F01LogY) * q11EdgeS000G032082F01LogP6) / ((1 : Rat) - (q11EdgeS000G032082F01LogY ^ 2))))) + ((q11EdgeS000G032082F01LogK : Rat) * L2.lo))) = q11EdgeS000G032082F01LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (2995765285500 : Int) * 274877906944 = (748941321375 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS000G032082F01LogY * q11EdgeS000G032082F01LogH0)) + ((2 : Rat) * (((-q11EdgeS000G032082F01LogY) * q11EdgeS000G032082F01LogP6) / ((1 : Rat) - (q11EdgeS000G032082F01LogY ^ 2))))) + ((q11EdgeS000G032082F01LogUp - q11EdgeS000G032082F01LogDown) / q11EdgeS000G032082F01LogDown)) + ((q11EdgeS000G032082F01LogK : Rat) * L2.hi))) = q11EdgeS000G032082F01LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS000G032082F01LogValue : QI := ⟨((1497882642749 : Rat) / 549755813888), ((748941321375 : Rat) / 274877906944)⟩
theorem q11EdgeS000G032082F01LogValue_exact : logI q11EdgeS000G032082F01LogArgument = q11EdgeS000G032082F01LogValue := by
  refine q11LogI082_exact q11EdgeS000G032082F01LogArgument q11EdgeS000G032082F01LogK q11EdgeS000G032082F01LogPositive q11EdgeS000G032082F01LogValue q11EdgeS000G032082F01LogK_exact q11EdgeS000G032082F01LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G032082F01LogArgument = N3.frac (347194531166468933266342281610441) (22765644434153587466271376562500) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (22765644434153587466271376562500 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 22765644434153587466271376562499 rfl
  have hInt7 : (0 : Int) * 22765644434153587466271376562500 < (347194531166468933266342281610441 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 347194531166468933266342281610440 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS000G032082F01LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS000G032082F01LogPositive.lo = N3.frac (1497882642749) (549755813888) := rfl
  have hBridge10 : q11EdgeS000G032082F01LogPositive.hi = N3.frac (748941321375) (274877906944) := rfl
  have hBridge11 : q11EdgeS000G032082F01LogValue.lo = N3.frac (1497882642749) (549755813888) := rfl
  have hBridge12 : q11EdgeS000G032082F01LogValue.hi = N3.frac (748941321375) (274877906944) := rfl
  have hInt13 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1497882642749 : Int) * 549755813888 = (1497882642749 : Int) * 549755813888 := rfl
  have hBridge16 : q11EdgeS000G032082F01LogPositive.lo = q11EdgeS000G032082F01LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (748941321375 : Int) * 274877906944 = (748941321375 : Int) * 274877906944 := rfl
  have hBridge20 : q11EdgeS000G032082F01LogPositive.hi = q11EdgeS000G032082F01LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS000G032082F01AtanMagnitude : Rat := ((18631167724673771 : Rat) / 272250585937500)
def q11EdgeS000G032082F01AtanReduced : Rat := ((272250585937500 : Rat) / 18631167724673771)
def q11EdgeS000G032082F01AtanRatio : Rat := ((272250585937500 : Rat) / 18631167724673771)
def q11EdgeS000G032082F01AtanDown : Rat := ((16066769905 : Rat) / 1099511627776)
def q11EdgeS000G032082F01AtanUp : Rat := ((8033384953 : Rat) / 549755813888)
def q11EdgeS000G032082F01AtanIndex : Nat := 0
theorem q11EdgeS000G032082F01AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS000G032082F01AtanArgument = q11EdgeS000G032082F01AtanMagnitude := by
  have hBridge1 : q11EdgeS000G032082F01AtanArgument = N3.frac (18631167724673771) (272250585937500) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (272250585937500 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 272250585937499 rfl
  have hInt5 : (0 : Int) * 272250585937500 ≤ (18631167724673771 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 18631167724673771 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS000G032082F01AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS000G032082F01AtanMagnitude = N3.frac (18631167724673771) (272250585937500) := rfl
  have hInt8 : (272250585937500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (272250585937500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (18631167724673771 : Int) * 272250585937500 = (18631167724673771 : Int) * 272250585937500 := rfl
  have hBridge11 : q11EdgeS000G032082F01AtanArgument = q11EdgeS000G032082F01AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS000G032082F01AtanReduced_exact : q11AtanPArg082 q11EdgeS000G032082F01AtanMagnitude = q11EdgeS000G032082F01AtanReduced := by
  have hBridge1 : q11EdgeS000G032082F01AtanMagnitude = N3.frac (18631167724673771) (272250585937500) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (272250585937500 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 272250585937499 rfl
  have hInt5 : (1 : Int) * 272250585937500 < (18631167724673771 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 18358917138736270 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS000G032082F01AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (272250585937500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (18631167724673771 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (18631167724673771 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 272250585937500 * (18631167724673771 : Int) = (272250585937500 : Int) * 1 * (18631167724673771 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS000G032082F01AtanMagnitude) = N3.frac (272250585937500) (18631167724673771) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS000G032082F01AtanReduced = N3.frac (272250585937500) (18631167724673771) := rfl
  have hInt14 : (18631167724673771 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (18631167724673771 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (272250585937500 : Int) * 18631167724673771 = (272250585937500 : Int) * 18631167724673771 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS000G032082F01AtanMagnitude) = q11EdgeS000G032082F01AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS000G032082F01AtanIndex_exact : atIdx q11EdgeS000G032082F01AtanReduced = q11EdgeS000G032082F01AtanIndex := by
  have hBridge1 : q11EdgeS000G032082F01AtanReduced = N3.frac (272250585937500) (18631167724673771) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (18631167724673771 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 18631167724673770 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (272250585937500 : Int) * 8 < (1 : Int) * 18631167724673771 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 16453163037173770 rfl
  have hBridge13 : q11EdgeS000G032082F01AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS000G032082F01AtanIndex]
theorem q11EdgeS000G032082F01AtanRatio_exact : (q11EdgeS000G032082F01AtanReduced - (q11EdgeS000G032082F01AtanIndex : Rat) / 4) / (1 + q11EdgeS000G032082F01AtanReduced * ((q11EdgeS000G032082F01AtanIndex : Rat) / 4)) = q11EdgeS000G032082F01AtanRatio := by
  have hBridge1 : q11EdgeS000G032082F01AtanReduced = N3.frac (272250585937500) (18631167724673771) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS000G032082F01AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS000G032082F01AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS000G032082F01AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS000G032082F01AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (18631167724673771 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (18631167724673771 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((272250585937500 : Int) * 1 - (0 : Int) * 18631167724673771) * (18631167724673771 : Int) = (272250585937500 : Int) * 18631167724673771 * 1 := rfl
  have hBridge16 : (q11EdgeS000G032082F01AtanReduced - ((q11EdgeS000G032082F01AtanIndex : Rat) / (4 : Rat))) = N3.frac (272250585937500) (18631167724673771) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (18631167724673771 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (272250585937500 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 18631167724673771 * 1 := rfl
  have hBridge22 : (q11EdgeS000G032082F01AtanReduced * ((q11EdgeS000G032082F01AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS000G032082F01AtanReduced * ((q11EdgeS000G032082F01AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (18631167724673771 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (18631167724673771 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (272250585937500 : Int) * 1 * (18631167724673771 : Int) = (272250585937500 : Int) * 18631167724673771 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS000G032082F01AtanReduced - ((q11EdgeS000G032082F01AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS000G032082F01AtanReduced * ((q11EdgeS000G032082F01AtanIndex : Rat) / (4 : Rat))))) = N3.frac (272250585937500) (18631167724673771) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS000G032082F01AtanRatio = N3.frac (272250585937500) (18631167724673771) := rfl
  have hInt35 : (18631167724673771 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (18631167724673771 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (272250585937500 : Int) * 18631167724673771 = (272250585937500 : Int) * 18631167724673771 := rfl
  have hBridge38 : ((q11EdgeS000G032082F01AtanReduced - ((q11EdgeS000G032082F01AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS000G032082F01AtanReduced * ((q11EdgeS000G032082F01AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS000G032082F01AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS000G032082F01AtanDown_exact : rdn q11EdgeS000G032082F01AtanRatio = q11EdgeS000G032082F01AtanDown := by
  have hBridge1 : q11EdgeS000G032082F01AtanRatio = N3.frac (272250585937500) (18631167724673771) := rfl
  have hInt2 : 0 < (18631167724673771 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (16066769905 : Int) * 18631167724673771 ≤ (272250585937500 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 13314530154338245 rfl
  have hInt4 : (272250585937500 : Int) * 1099511627776 < ((16066769905 : Int)+1) * 18631167724673771 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5316637570335525 rfl
  have hBridge5 : (rdn q11EdgeS000G032082F01AtanRatio) = N3.frac (16066769905) 1099511627776 := root129_rdn_cert (16066769905 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS000G032082F01AtanDown = N3.frac (16066769905) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (16066769905 : Int) * 1099511627776 = (16066769905 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS000G032082F01AtanRatio) = q11EdgeS000G032082F01AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS000G032082F01AtanUp_exact : rup q11EdgeS000G032082F01AtanRatio = q11EdgeS000G032082F01AtanUp := by
  have hBridge1 : q11EdgeS000G032082F01AtanRatio = N3.frac (272250585937500) (18631167724673771) := rfl
  have hInt2 : 0 < (18631167724673771 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((16066769906 : Int)-1) * 18631167724673771 < (272250585937500 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 13314530154338244 rfl
  have hInt4 : (272250585937500 : Int) * 1099511627776 ≤ (16066769906 : Int) * 18631167724673771 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5316637570335526 rfl
  have hBridge5 : (rup q11EdgeS000G032082F01AtanRatio) = N3.frac (16066769906) 1099511627776 := root129_rup_cert (16066769906 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS000G032082F01AtanUp = N3.frac (8033384953) (549755813888) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (16066769906 : Int) * 549755813888 = (8033384953 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS000G032082F01AtanRatio) = q11EdgeS000G032082F01AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS000G032082F01AtanH0 : Rat := ((1789371811656534564867991608097370534926837910714720704167327865891750380655205598985946981073189301645488005937560109685793 : Rat) / (693 * 2 ^ 400))
def q11EdgeS000G032082F01AtanH1 : Rat := ((493349800054808655110721075590536704641295893617331092315181861109126406074440888542002454777472191 : Rat) / (693 * 2 ^ 320))
def q11EdgeS000G032082F01AtanH2 : Rat := ((1224238296452740655301306361278554704164481253361247780367710450479181649893 : Rat) / (3465 * 2 ^ 240))
def q11EdgeS000G032082F01AtanH3 : Rat := ((144664636639379209459946346579633756099173256387199 : Rat) / (693 * 2 ^ 160))
def q11EdgeS000G032082F01AtanH4 : Rat := ((13295860745904298998386711 : Rat) / (99 * 2 ^ 80))
def q11EdgeS000G032082F01AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS000G032082F01AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS000G032082F01AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS000G032082F01AtanP1 : Rat := ((258141095180213709025 : Rat) / (1 * 2 ^ 80))
def q11EdgeS000G032082F01AtanP2 : Rat := ((66636825020840153395926745670547366450625 : Rat) / (1 * 2 ^ 160))
def q11EdgeS000G032082F01AtanP3 : Rat := ((17201702990211944412248025632311514589417802544387980779390625 : Rat) / (1 * 2 ^ 240))
def q11EdgeS000G032082F01AtanP4 : Rat := ((4440466448858068310069364521701302094652915889676481675120089585118769810562890625 : Rat) / (1 * 2 ^ 320))
def q11EdgeS000G032082F01AtanP5 : Rat := ((1146266872219216181695888249540539321120034106353389767872890651986491350376174105009469517556650390625 : Rat) / (1 * 2 ^ 400))
def q11EdgeS000G032082F01AtanP6 : Rat := ((295898585763466549759806230715742403286097573809307355180949501168914211536870335825160611084111790874676556824746337890625 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS000G032082F01AtanH6_exact : hsum (-q11EdgeS000G032082F01AtanDown ^ 2) 6 0 = q11EdgeS000G032082F01AtanH6 := by
  have hBridge1 : q11EdgeS000G032082F01AtanDown = N3.frac (16066769905) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (16066769905 : Int) * (16066769905 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (258141095180213709025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G032082F01AtanDown * q11EdgeS000G032082F01AtanDown) = N3.frac (258141095180213709025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G032082F01AtanDown ^ 2) = (q11EdgeS000G032082F01AtanDown * q11EdgeS000G032082F01AtanDown) := pow_two q11EdgeS000G032082F01AtanDown
  have hBridge8 : (q11EdgeS000G032082F01AtanDown ^ 2) = N3.frac (258141095180213709025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G032082F01AtanDown ^ 2)) = N3.frac (-258141095180213709025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (258141095180213709025) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G032082F01AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS000G032082F01AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS000G032082F01AtanH5_exact : hsum (-q11EdgeS000G032082F01AtanDown ^ 2) 5 1 = q11EdgeS000G032082F01AtanH5 := by
  have hBridge1 : q11EdgeS000G032082F01AtanDown = N3.frac (16066769905) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (16066769905 : Int) * (16066769905 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (258141095180213709025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G032082F01AtanDown * q11EdgeS000G032082F01AtanDown) = N3.frac (258141095180213709025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G032082F01AtanDown ^ 2) = (q11EdgeS000G032082F01AtanDown * q11EdgeS000G032082F01AtanDown) := pow_two q11EdgeS000G032082F01AtanDown
  have hBridge8 : (q11EdgeS000G032082F01AtanDown ^ 2) = N3.frac (258141095180213709025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G032082F01AtanDown ^ 2)) = N3.frac (-258141095180213709025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (258141095180213709025) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G032082F01AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G032082F01AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-258141095180213709025 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS000G032082F01AtanDown ^ 2)) * q11EdgeS000G032082F01AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS000G032082F01AtanDown ^ 2)) * q11EdgeS000G032082F01AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS000G032082F01AtanDown ^ 2)) * q11EdgeS000G032082F01AtanH6)) = q11EdgeS000G032082F01AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G032082F01AtanDown ^ 2) 5 0 q11EdgeS000G032082F01AtanH6 q11EdgeS000G032082F01AtanH5 q11EdgeS000G032082F01AtanH6_exact hBridge33
private theorem root158SharedFracBridge_66071d4752e1e753 : q11EdgeS000G032082F01AtanH4 = N3.frac (13295860745904298998386711) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS000G032082F01AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G032082F01AtanH4_exact : hsum (-q11EdgeS000G032082F01AtanDown ^ 2) 4 2 = q11EdgeS000G032082F01AtanH4 := by
  have hBridge1 : q11EdgeS000G032082F01AtanDown = N3.frac (16066769905) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (16066769905 : Int) * (16066769905 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (258141095180213709025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G032082F01AtanDown * q11EdgeS000G032082F01AtanDown) = N3.frac (258141095180213709025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G032082F01AtanDown ^ 2) = (q11EdgeS000G032082F01AtanDown * q11EdgeS000G032082F01AtanDown) := pow_two q11EdgeS000G032082F01AtanDown
  have hBridge8 : (q11EdgeS000G032082F01AtanDown ^ 2) = N3.frac (258141095180213709025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G032082F01AtanDown ^ 2)) = N3.frac (-258141095180213709025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (258141095180213709025) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G032082F01AtanH4 = N3.frac (13295860745904298998386711) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_66071d4752e1e753
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G032082F01AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-258141095180213709025 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-258141095180213709025 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS000G032082F01AtanDown ^ 2)) * q11EdgeS000G032082F01AtanH5) = N3.frac (-258141095180213709025) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-258141095180213709025 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13295860745904298998386711 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS000G032082F01AtanDown ^ 2)) * q11EdgeS000G032082F01AtanH5)) = N3.frac (13295860745904298998386711) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (13295860745904298998386711 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13295860745904298998386711 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS000G032082F01AtanDown ^ 2)) * q11EdgeS000G032082F01AtanH5)) = q11EdgeS000G032082F01AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G032082F01AtanDown ^ 2) 4 1 q11EdgeS000G032082F01AtanH5 q11EdgeS000G032082F01AtanH4 q11EdgeS000G032082F01AtanH5_exact hBridge33
private theorem root158SharedFracBridge_37603fc79b777230 : q11EdgeS000G032082F01AtanH3 = N3.frac (144664636639379209459946346579633756099173256387199) (((693 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS000G032082F01AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G032082F01AtanH3_exact : hsum (-q11EdgeS000G032082F01AtanDown ^ 2) 3 3 = q11EdgeS000G032082F01AtanH3 := by
  have hBridge1 : q11EdgeS000G032082F01AtanDown = N3.frac (16066769905) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (16066769905 : Int) * (16066769905 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (258141095180213709025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G032082F01AtanDown * q11EdgeS000G032082F01AtanDown) = N3.frac (258141095180213709025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G032082F01AtanDown ^ 2) = (q11EdgeS000G032082F01AtanDown * q11EdgeS000G032082F01AtanDown) := pow_two q11EdgeS000G032082F01AtanDown
  have hBridge8 : (q11EdgeS000G032082F01AtanDown ^ 2) = N3.frac (258141095180213709025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G032082F01AtanDown ^ 2)) = N3.frac (-258141095180213709025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (258141095180213709025) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G032082F01AtanH3 = N3.frac (144664636639379209459946346579633756099173256387199) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_37603fc79b777230
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G032082F01AtanH4 = N3.frac (13295860745904298998386711) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_66071d4752e1e753
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-258141095180213709025 : Int) * (13295860745904298998386711 : Int) * (((99 * 2 ^ 160 : Nat) : Int) : Int) = (-3432208054311348888350265611180406680580766775 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G032082F01AtanDown ^ 2)) * q11EdgeS000G032082F01AtanH4) = N3.frac (-3432208054311348888350265611180406680580766775) (((99 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 160 : Nat) : Int) + (-3432208054311348888350265611180406680580766775 : Int) * 7) * (((693 * 2 ^ 160 : Nat) : Int) : Int) = (144664636639379209459946346579633756099173256387199 : Int) * 7 * ((99 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS000G032082F01AtanDown ^ 2)) * q11EdgeS000G032082F01AtanH4)) = N3.frac (144664636639379209459946346579633756099173256387199) (((693 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (144664636639379209459946346579633756099173256387199 : Int) * ((693 * 2 ^ 160 : Nat) : Int) = (144664636639379209459946346579633756099173256387199 : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS000G032082F01AtanDown ^ 2)) * q11EdgeS000G032082F01AtanH4)) = q11EdgeS000G032082F01AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G032082F01AtanDown ^ 2) 3 2 q11EdgeS000G032082F01AtanH4 q11EdgeS000G032082F01AtanH3 q11EdgeS000G032082F01AtanH4_exact hBridge33
private theorem root158SharedFracBridge_7c2c5de2cc423163 : q11EdgeS000G032082F01AtanH2 = N3.frac (1224238296452740655301306361278554704164481253361247780367710450479181649893) (((3465 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS000G032082F01AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G032082F01AtanH2_exact : hsum (-q11EdgeS000G032082F01AtanDown ^ 2) 2 4 = q11EdgeS000G032082F01AtanH2 := by
  have hBridge1 : q11EdgeS000G032082F01AtanDown = N3.frac (16066769905) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (16066769905 : Int) * (16066769905 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (258141095180213709025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G032082F01AtanDown * q11EdgeS000G032082F01AtanDown) = N3.frac (258141095180213709025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G032082F01AtanDown ^ 2) = (q11EdgeS000G032082F01AtanDown * q11EdgeS000G032082F01AtanDown) := pow_two q11EdgeS000G032082F01AtanDown
  have hBridge8 : (q11EdgeS000G032082F01AtanDown ^ 2) = N3.frac (258141095180213709025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G032082F01AtanDown ^ 2)) = N3.frac (-258141095180213709025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (258141095180213709025) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G032082F01AtanH2 = N3.frac (1224238296452740655301306361278554704164481253361247780367710450479181649893) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_7c2c5de2cc423163
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G032082F01AtanH3 = N3.frac (144664636639379209459946346579633756099173256387199) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_37603fc79b777230
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-258141095180213709025 : Int) * (144664636639379209459946346579633756099173256387199 : Int) * (((693 * 2 ^ 240 : Nat) : Int) : Int) = (-37343887735937019983761347257565460793017434711231522112529403320770975 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G032082F01AtanDown ^ 2)) * q11EdgeS000G032082F01AtanH3) = N3.frac (-37343887735937019983761347257565460793017434711231522112529403320770975) (((693 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 240 : Nat) : Int) + (-37343887735937019983761347257565460793017434711231522112529403320770975 : Int) * 5) * (((3465 * 2 ^ 240 : Nat) : Int) : Int) = (1224238296452740655301306361278554704164481253361247780367710450479181649893 : Int) * 5 * ((693 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS000G032082F01AtanDown ^ 2)) * q11EdgeS000G032082F01AtanH3)) = N3.frac (1224238296452740655301306361278554704164481253361247780367710450479181649893) (((3465 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (1224238296452740655301306361278554704164481253361247780367710450479181649893 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) = (1224238296452740655301306361278554704164481253361247780367710450479181649893 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS000G032082F01AtanDown ^ 2)) * q11EdgeS000G032082F01AtanH3)) = q11EdgeS000G032082F01AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G032082F01AtanDown ^ 2) 2 3 q11EdgeS000G032082F01AtanH3 q11EdgeS000G032082F01AtanH2 q11EdgeS000G032082F01AtanH3_exact hBridge33
private theorem root158SharedFracBridge_7f270e848e83ce52 : q11EdgeS000G032082F01AtanH1 = N3.frac (493349800054808655110721075590536704641295893617331092315181861109126406074440888542002454777472191) (((693 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS000G032082F01AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G032082F01AtanH1_exact : hsum (-q11EdgeS000G032082F01AtanDown ^ 2) 1 5 = q11EdgeS000G032082F01AtanH1 := by
  have hBridge1 : q11EdgeS000G032082F01AtanDown = N3.frac (16066769905) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (16066769905 : Int) * (16066769905 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (258141095180213709025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G032082F01AtanDown * q11EdgeS000G032082F01AtanDown) = N3.frac (258141095180213709025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G032082F01AtanDown ^ 2) = (q11EdgeS000G032082F01AtanDown * q11EdgeS000G032082F01AtanDown) := pow_two q11EdgeS000G032082F01AtanDown
  have hBridge8 : (q11EdgeS000G032082F01AtanDown ^ 2) = N3.frac (258141095180213709025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G032082F01AtanDown ^ 2)) = N3.frac (-258141095180213709025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (258141095180213709025) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G032082F01AtanH1 = N3.frac (493349800054808655110721075590536704641295893617331092315181861109126406074440888542002454777472191) (((693 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_7f270e848e83ce52
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G032082F01AtanH2 = N3.frac (1224238296452740655301306361278554704164481253361247780367710450479181649893) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_7c2c5de2cc423163
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((693 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-258141095180213709025 : Int) * (1224238296452740655301306361278554704164481253361247780367710450479181649893 : Int) * (((693 * 2 ^ 320 : Nat) : Int) : Int) = (-63205242921573922528938534629833831928851047055697542584750297806350580887078513301787304876865 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G032082F01AtanDown ^ 2)) * q11EdgeS000G032082F01AtanH2) = N3.frac (-63205242921573922528938534629833831928851047055697542584750297806350580887078513301787304876865) (((693 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((693 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 320 : Nat) : Int) + (-63205242921573922528938534629833831928851047055697542584750297806350580887078513301787304876865 : Int) * 3) * (((693 * 2 ^ 320 : Nat) : Int) : Int) = (493349800054808655110721075590536704641295893617331092315181861109126406074440888542002454777472191 : Int) * 3 * ((693 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS000G032082F01AtanDown ^ 2)) * q11EdgeS000G032082F01AtanH2)) = N3.frac (493349800054808655110721075590536704641295893617331092315181861109126406074440888542002454777472191) (((693 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (493349800054808655110721075590536704641295893617331092315181861109126406074440888542002454777472191 : Int) * ((693 * 2 ^ 320 : Nat) : Int) = (493349800054808655110721075590536704641295893617331092315181861109126406074440888542002454777472191 : Int) * ((693 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS000G032082F01AtanDown ^ 2)) * q11EdgeS000G032082F01AtanH2)) = q11EdgeS000G032082F01AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G032082F01AtanDown ^ 2) 1 4 q11EdgeS000G032082F01AtanH2 q11EdgeS000G032082F01AtanH1 q11EdgeS000G032082F01AtanH2_exact hBridge33
private theorem root158SharedFracBridge_71fdd2a7a9302dec : q11EdgeS000G032082F01AtanH0 = N3.frac (1789371811656534564867991608097370534926837910714720704167327865891750380655205598985946981073189301645488005937560109685793) (((693 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS000G032082F01AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G032082F01AtanH0_exact : hsum (-q11EdgeS000G032082F01AtanDown ^ 2) 0 6 = q11EdgeS000G032082F01AtanH0 := by
  have hBridge1 : q11EdgeS000G032082F01AtanDown = N3.frac (16066769905) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (16066769905 : Int) * (16066769905 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (258141095180213709025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G032082F01AtanDown * q11EdgeS000G032082F01AtanDown) = N3.frac (258141095180213709025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G032082F01AtanDown ^ 2) = (q11EdgeS000G032082F01AtanDown * q11EdgeS000G032082F01AtanDown) := pow_two q11EdgeS000G032082F01AtanDown
  have hBridge8 : (q11EdgeS000G032082F01AtanDown ^ 2) = N3.frac (258141095180213709025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G032082F01AtanDown ^ 2)) = N3.frac (-258141095180213709025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (258141095180213709025) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G032082F01AtanH0 = N3.frac (1789371811656534564867991608097370534926837910714720704167327865891750380655205598985946981073189301645488005937560109685793) (((693 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_71fdd2a7a9302dec
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G032082F01AtanH1 = N3.frac (493349800054808655110721075590536704641295893617331092315181861109126406074440888542002454777472191) (((693 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_7f270e848e83ce52
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-258141095180213709025 : Int) * (493349800054808655110721075590536704641295893617331092315181861109126406074440888542002454777472191 : Int) * (((693 * 2 ^ 400 : Nat) : Int) : Int) = (-127353857693087763560378100716693983648203715931190224319068190918421402465348892397248749946215539592892239553903223775 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((693 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G032082F01AtanDown ^ 2)) * q11EdgeS000G032082F01AtanH1) = N3.frac (-127353857693087763560378100716693983648203715931190224319068190918421402465348892397248749946215539592892239553903223775) (((693 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((693 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 400 : Nat) : Int) + (-127353857693087763560378100716693983648203715931190224319068190918421402465348892397248749946215539592892239553903223775 : Int) * 1) * (((693 * 2 ^ 400 : Nat) : Int) : Int) = (1789371811656534564867991608097370534926837910714720704167327865891750380655205598985946981073189301645488005937560109685793 : Int) * 1 * ((693 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS000G032082F01AtanDown ^ 2)) * q11EdgeS000G032082F01AtanH1)) = N3.frac (1789371811656534564867991608097370534926837910714720704167327865891750380655205598985946981073189301645488005937560109685793) (((693 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (1789371811656534564867991608097370534926837910714720704167327865891750380655205598985946981073189301645488005937560109685793 : Int) * ((693 * 2 ^ 400 : Nat) : Int) = (1789371811656534564867991608097370534926837910714720704167327865891750380655205598985946981073189301645488005937560109685793 : Int) * ((693 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS000G032082F01AtanDown ^ 2)) * q11EdgeS000G032082F01AtanH1)) = q11EdgeS000G032082F01AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G032082F01AtanDown ^ 2) 0 5 q11EdgeS000G032082F01AtanH1 q11EdgeS000G032082F01AtanH0 q11EdgeS000G032082F01AtanH1_exact hBridge33
theorem q11EdgeS000G032082F01AtanP0_exact : (q11EdgeS000G032082F01AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS000G032082F01AtanP0 := by
  have hBridge1 : q11EdgeS000G032082F01AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS000G032082F01AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_6dc90c3c083b337e : q11EdgeS000G032082F01AtanP1 = N3.frac (258141095180213709025) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS000G032082F01AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G032082F01AtanP1_exact : (q11EdgeS000G032082F01AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS000G032082F01AtanP1 := by
  have hBridge1 : q11EdgeS000G032082F01AtanP1 = N3.frac (258141095180213709025) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_6dc90c3c083b337e
  have hBridge2 : q11EdgeS000G032082F01AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS000G032082F01AtanDown = N3.frac (16066769905) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (16066769905 : Int) * (16066769905 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (258141095180213709025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G032082F01AtanDown * q11EdgeS000G032082F01AtanDown) = N3.frac (258141095180213709025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G032082F01AtanDown ^ 2) = (q11EdgeS000G032082F01AtanDown * q11EdgeS000G032082F01AtanDown) := pow_two q11EdgeS000G032082F01AtanDown
  have hBridge10 : (q11EdgeS000G032082F01AtanDown ^ 2) = N3.frac (258141095180213709025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (258141095180213709025 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (258141095180213709025 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G032082F01AtanP0 * (q11EdgeS000G032082F01AtanDown ^ 2)) = N3.frac (258141095180213709025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (258141095180213709025 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (258141095180213709025 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G032082F01AtanP0 * (q11EdgeS000G032082F01AtanDown ^ 2)) = q11EdgeS000G032082F01AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G032082F01AtanDown ^ 2) 0 q11EdgeS000G032082F01AtanP0 q11EdgeS000G032082F01AtanP1 q11EdgeS000G032082F01AtanP0_exact hBridge19
private theorem root158SharedFracBridge_a58202358f322719 : q11EdgeS000G032082F01AtanP2 = N3.frac (66636825020840153395926745670547366450625) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS000G032082F01AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G032082F01AtanP2_exact : (q11EdgeS000G032082F01AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS000G032082F01AtanP2 := by
  have hBridge1 : q11EdgeS000G032082F01AtanP2 = N3.frac (66636825020840153395926745670547366450625) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_a58202358f322719
  have hBridge2 : q11EdgeS000G032082F01AtanP1 = N3.frac (258141095180213709025) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_6dc90c3c083b337e
  have hBridge3 : q11EdgeS000G032082F01AtanDown = N3.frac (16066769905) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (16066769905 : Int) * (16066769905 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (258141095180213709025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G032082F01AtanDown * q11EdgeS000G032082F01AtanDown) = N3.frac (258141095180213709025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G032082F01AtanDown ^ 2) = (q11EdgeS000G032082F01AtanDown * q11EdgeS000G032082F01AtanDown) := pow_two q11EdgeS000G032082F01AtanDown
  have hBridge10 : (q11EdgeS000G032082F01AtanDown ^ 2) = N3.frac (258141095180213709025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (258141095180213709025 : Int) * (258141095180213709025 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (66636825020840153395926745670547366450625 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G032082F01AtanP1 * (q11EdgeS000G032082F01AtanDown ^ 2)) = N3.frac (66636825020840153395926745670547366450625) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (66636825020840153395926745670547366450625 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (66636825020840153395926745670547366450625 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G032082F01AtanP1 * (q11EdgeS000G032082F01AtanDown ^ 2)) = q11EdgeS000G032082F01AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G032082F01AtanDown ^ 2) 1 q11EdgeS000G032082F01AtanP1 q11EdgeS000G032082F01AtanP2 q11EdgeS000G032082F01AtanP1_exact hBridge19
private theorem root158SharedFracBridge_6929fb05b18d9d2e : q11EdgeS000G032082F01AtanP3 = N3.frac (17201702990211944412248025632311514589417802544387980779390625) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS000G032082F01AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G032082F01AtanP3_exact : (q11EdgeS000G032082F01AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS000G032082F01AtanP3 := by
  have hBridge1 : q11EdgeS000G032082F01AtanP3 = N3.frac (17201702990211944412248025632311514589417802544387980779390625) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_6929fb05b18d9d2e
  have hBridge2 : q11EdgeS000G032082F01AtanP2 = N3.frac (66636825020840153395926745670547366450625) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_a58202358f322719
  have hBridge3 : q11EdgeS000G032082F01AtanDown = N3.frac (16066769905) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (16066769905 : Int) * (16066769905 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (258141095180213709025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G032082F01AtanDown * q11EdgeS000G032082F01AtanDown) = N3.frac (258141095180213709025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G032082F01AtanDown ^ 2) = (q11EdgeS000G032082F01AtanDown * q11EdgeS000G032082F01AtanDown) := pow_two q11EdgeS000G032082F01AtanDown
  have hBridge10 : (q11EdgeS000G032082F01AtanDown ^ 2) = N3.frac (258141095180213709025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (66636825020840153395926745670547366450625 : Int) * (258141095180213709025 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (17201702990211944412248025632311514589417802544387980779390625 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G032082F01AtanP2 * (q11EdgeS000G032082F01AtanDown ^ 2)) = N3.frac (17201702990211944412248025632311514589417802544387980779390625) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (17201702990211944412248025632311514589417802544387980779390625 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (17201702990211944412248025632311514589417802544387980779390625 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G032082F01AtanP2 * (q11EdgeS000G032082F01AtanDown ^ 2)) = q11EdgeS000G032082F01AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G032082F01AtanDown ^ 2) 2 q11EdgeS000G032082F01AtanP2 q11EdgeS000G032082F01AtanP3 q11EdgeS000G032082F01AtanP2_exact hBridge19
private theorem root158SharedFracBridge_63e1bcf1726709ac : q11EdgeS000G032082F01AtanP4 = N3.frac (4440466448858068310069364521701302094652915889676481675120089585118769810562890625) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS000G032082F01AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G032082F01AtanP4_exact : (q11EdgeS000G032082F01AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS000G032082F01AtanP4 := by
  have hBridge1 : q11EdgeS000G032082F01AtanP4 = N3.frac (4440466448858068310069364521701302094652915889676481675120089585118769810562890625) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_63e1bcf1726709ac
  have hBridge2 : q11EdgeS000G032082F01AtanP3 = N3.frac (17201702990211944412248025632311514589417802544387980779390625) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_6929fb05b18d9d2e
  have hBridge3 : q11EdgeS000G032082F01AtanDown = N3.frac (16066769905) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (16066769905 : Int) * (16066769905 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (258141095180213709025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G032082F01AtanDown * q11EdgeS000G032082F01AtanDown) = N3.frac (258141095180213709025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G032082F01AtanDown ^ 2) = (q11EdgeS000G032082F01AtanDown * q11EdgeS000G032082F01AtanDown) := pow_two q11EdgeS000G032082F01AtanDown
  have hBridge10 : (q11EdgeS000G032082F01AtanDown ^ 2) = N3.frac (258141095180213709025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (17201702990211944412248025632311514589417802544387980779390625 : Int) * (258141095180213709025 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (4440466448858068310069364521701302094652915889676481675120089585118769810562890625 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G032082F01AtanP3 * (q11EdgeS000G032082F01AtanDown ^ 2)) = N3.frac (4440466448858068310069364521701302094652915889676481675120089585118769810562890625) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (4440466448858068310069364521701302094652915889676481675120089585118769810562890625 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (4440466448858068310069364521701302094652915889676481675120089585118769810562890625 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G032082F01AtanP3 * (q11EdgeS000G032082F01AtanDown ^ 2)) = q11EdgeS000G032082F01AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G032082F01AtanDown ^ 2) 3 q11EdgeS000G032082F01AtanP3 q11EdgeS000G032082F01AtanP4 q11EdgeS000G032082F01AtanP3_exact hBridge19
private theorem root158SharedFracBridge_563df8502710c41c : q11EdgeS000G032082F01AtanP5 = N3.frac (1146266872219216181695888249540539321120034106353389767872890651986491350376174105009469517556650390625) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS000G032082F01AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G032082F01AtanP5_exact : (q11EdgeS000G032082F01AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS000G032082F01AtanP5 := by
  have hBridge1 : q11EdgeS000G032082F01AtanP5 = N3.frac (1146266872219216181695888249540539321120034106353389767872890651986491350376174105009469517556650390625) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_563df8502710c41c
  have hBridge2 : q11EdgeS000G032082F01AtanP4 = N3.frac (4440466448858068310069364521701302094652915889676481675120089585118769810562890625) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_63e1bcf1726709ac
  have hBridge3 : q11EdgeS000G032082F01AtanDown = N3.frac (16066769905) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (16066769905 : Int) * (16066769905 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (258141095180213709025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G032082F01AtanDown * q11EdgeS000G032082F01AtanDown) = N3.frac (258141095180213709025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G032082F01AtanDown ^ 2) = (q11EdgeS000G032082F01AtanDown * q11EdgeS000G032082F01AtanDown) := pow_two q11EdgeS000G032082F01AtanDown
  have hBridge10 : (q11EdgeS000G032082F01AtanDown ^ 2) = N3.frac (258141095180213709025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (4440466448858068310069364521701302094652915889676481675120089585118769810562890625 : Int) * (258141095180213709025 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (1146266872219216181695888249540539321120034106353389767872890651986491350376174105009469517556650390625 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G032082F01AtanP4 * (q11EdgeS000G032082F01AtanDown ^ 2)) = N3.frac (1146266872219216181695888249540539321120034106353389767872890651986491350376174105009469517556650390625) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1146266872219216181695888249540539321120034106353389767872890651986491350376174105009469517556650390625 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (1146266872219216181695888249540539321120034106353389767872890651986491350376174105009469517556650390625 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G032082F01AtanP4 * (q11EdgeS000G032082F01AtanDown ^ 2)) = q11EdgeS000G032082F01AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G032082F01AtanDown ^ 2) 4 q11EdgeS000G032082F01AtanP4 q11EdgeS000G032082F01AtanP5 q11EdgeS000G032082F01AtanP4_exact hBridge19
private theorem root158SharedFracBridge_3bc35d7c2ef71829 : q11EdgeS000G032082F01AtanP6 = N3.frac (295898585763466549759806230715742403286097573809307355180949501168914211536870335825160611084111790874676556824746337890625) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS000G032082F01AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G032082F01AtanP6_exact : (q11EdgeS000G032082F01AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS000G032082F01AtanP6 := by
  have hBridge1 : q11EdgeS000G032082F01AtanP6 = N3.frac (295898585763466549759806230715742403286097573809307355180949501168914211536870335825160611084111790874676556824746337890625) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_3bc35d7c2ef71829
  have hBridge2 : q11EdgeS000G032082F01AtanP5 = N3.frac (1146266872219216181695888249540539321120034106353389767872890651986491350376174105009469517556650390625) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_563df8502710c41c
  have hBridge3 : q11EdgeS000G032082F01AtanDown = N3.frac (16066769905) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (16066769905 : Int) * (16066769905 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (258141095180213709025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G032082F01AtanDown * q11EdgeS000G032082F01AtanDown) = N3.frac (258141095180213709025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G032082F01AtanDown ^ 2) = (q11EdgeS000G032082F01AtanDown * q11EdgeS000G032082F01AtanDown) := pow_two q11EdgeS000G032082F01AtanDown
  have hBridge10 : (q11EdgeS000G032082F01AtanDown ^ 2) = N3.frac (258141095180213709025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1146266872219216181695888249540539321120034106353389767872890651986491350376174105009469517556650390625 : Int) * (258141095180213709025 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (295898585763466549759806230715742403286097573809307355180949501168914211536870335825160611084111790874676556824746337890625 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G032082F01AtanP5 * (q11EdgeS000G032082F01AtanDown ^ 2)) = N3.frac (295898585763466549759806230715742403286097573809307355180949501168914211536870335825160611084111790874676556824746337890625) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (295898585763466549759806230715742403286097573809307355180949501168914211536870335825160611084111790874676556824746337890625 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (295898585763466549759806230715742403286097573809307355180949501168914211536870335825160611084111790874676556824746337890625 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G032082F01AtanP5 * (q11EdgeS000G032082F01AtanDown ^ 2)) = q11EdgeS000G032082F01AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G032082F01AtanDown ^ 2) 5 q11EdgeS000G032082F01AtanP5 q11EdgeS000G032082F01AtanP6 q11EdgeS000G032082F01AtanP5_exact hBridge19
def q11EdgeS000G032082F01AtanSeries : QI := ⟨((451826991069573280023903118841707684536953569654498362935213376727976660121899312615191150525685339588967768969206619084348784265354980475569855871677124130395 : Rat) / (9009 * 2 ^ 520)), ((451826991097697112713706482084631343644933079788048128717325723157673634404497925975649160783170347356930566923698769163630495868024775276018303790136746232229 : Rat) / (9009 * 2 ^ 520))⟩
def q11EdgeS000G032082F01AtanShifted : QI := ⟨((451826991069573280023903118841707684536953569654498362935213376727976660121899312615191150525685339588967768969206619084348784265354980475569855871677124130395 : Rat) / (9009 * 2 ^ 520)), ((451826991097697112713706482084631343644933079788048128717325723157673634404497925975649160783170347356930566923698769163630495868024775276018303790136746232229 : Rat) / (9009 * 2 ^ 520))⟩
def q11EdgeS000G032082F01AtanPositive : QI := ⟨((4589185016005200476167007887056402660474924164277545882798209453467222096989465476436213876690630322607808753211150249813553860072305994803541201193080858336274021757708499307 : Rat) / (859165191650390625 * 2 ^ 520)), ((4589185016007882573873270072014213569404144303865030284931966396500171026811022084313941805482206585673327432587875423791764105946327946710278483745149877674128664487676249749 : Rat) / (859165191650390625 * 2 ^ 520))⟩
def q11EdgeS000G032082F01AtanValue : QI := ⟨((1711043199701 : Rat) / 1099511627776), ((1711043199703 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_fd7ed7799f5b8557 : q11EdgeS000G032082F01AtanSeries.lo = N3.frac (451826991069573280023903118841707684536953569654498362935213376727976660121899312615191150525685339588967768969206619084348784265354980475569855871677124130395) (((9009 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G032082F01AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_878fde9677b199e8 : q11EdgeS000G032082F01AtanSeries.hi = N3.frac (451826991097697112713706482084631343644933079788048128717325723157673634404497925975649160783170347356930566923698769163630495868024775276018303790136746232229) (((9009 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G032082F01AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G032082F01AtanSeries_exact : atser q11EdgeS000G032082F01AtanRatio = q11EdgeS000G032082F01AtanSeries := by
  refine q11Atser082_exact q11EdgeS000G032082F01AtanRatio q11EdgeS000G032082F01AtanDown q11EdgeS000G032082F01AtanUp q11EdgeS000G032082F01AtanH0 q11EdgeS000G032082F01AtanP6 q11EdgeS000G032082F01AtanSeries
    q11EdgeS000G032082F01AtanDown_exact q11EdgeS000G032082F01AtanUp_exact q11EdgeS000G032082F01AtanH0_exact q11EdgeS000G032082F01AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G032082F01AtanDown = N3.frac (16066769905) (1099511627776) := rfl
  have hBridge5 : q11EdgeS000G032082F01AtanUp = N3.frac (8033384953) (549755813888) := rfl
  have hBridge6 : q11EdgeS000G032082F01AtanH0 = N3.frac (1789371811656534564867991608097370534926837910714720704167327865891750380655205598985946981073189301645488005937560109685793) (((693 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_71fdd2a7a9302dec
  have hBridge7 : q11EdgeS000G032082F01AtanP6 = N3.frac (295898585763466549759806230715742403286097573809307355180949501168914211536870335825160611084111790874676556824746337890625) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_3bc35d7c2ef71829
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt10 : (0 : Int) * 1099511627776 ≤ (16066769905 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 16066769905 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS000G032082F01AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((693 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt14 : (((693 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt15 : (16066769905 : Int) * (1789371811656534564867991608097370534926837910714720704167327865891750380655205598985946981073189301645488005937560109685793 : Int) * (((693 * 2 ^ 440 : Nat) : Int) : Int) = (28749425172378537743413317866771387220196270720684351650196031439977451003683351499374911473432322474045693672836052079428197978459665 : Int) * 1099511627776 * ((693 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS000G032082F01AtanDown * q11EdgeS000G032082F01AtanH0) = N3.frac (28749425172378537743413317866771387220196270720684351650196031439977451003683351499374911473432322474045693672836052079428197978459665) (((693 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (16066769905 : Int) * (295898585763466549759806230715742403286097573809307355180949501168914211536870335825160611084111790874676556824746337890625 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (4754134492676525810155039726295176654849445603772895623116425274705473175447392109522933847957616745280906929800856820880054931640625 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS000G032082F01AtanDown * q11EdgeS000G032082F01AtanP6) = N3.frac (4754134492676525810155039726295176654849445603772895623116425274705473175447392109522933847957616745280906929800856820880054931640625) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (4754134492676525810155039726295176654849445603772895623116425274705473175447392109522933847957616745280906929800856820880054931640625 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (4754134492676525810155039726295176654849445603772895623116425274705473175447392109522933847957616745280906929800856820880054931640625 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS000G032082F01AtanDown * q11EdgeS000G032082F01AtanP6) / (13 : Rat)) = N3.frac (4754134492676525810155039726295176654849445603772895623116425274705473175447392109522933847957616745280906929800856820880054931640625) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((693 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt30 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt32 : ((28749425172378537743413317866771387220196270720684351650196031439977451003683351499374911473432322474045693672836052079428197978459665 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (4754134492676525810155039726295176654849445603772895623116425274705473175447392109522933847957616745280906929800856820880054931640625 : Int) * ((693 * 2 ^ 440 : Nat) : Int)) * (((9009 * 2 ^ 520 : Nat) : Int) : Int) = (451826991069573280023903118841707684536953569654498362935213376727976660121899312615191150525685339588967768969206619084348784265354980475569855871677124130395 : Int) * ((693 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS000G032082F01AtanDown * q11EdgeS000G032082F01AtanH0) - ((q11EdgeS000G032082F01AtanDown * q11EdgeS000G032082F01AtanP6) / (13 : Rat))) = N3.frac (451826991069573280023903118841707684536953569654498362935213376727976660121899312615191150525685339588967768969206619084348784265354980475569855871677124130395) (((9009 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((693 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt35 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt37 : ((28749425172378537743413317866771387220196270720684351650196031439977451003683351499374911473432322474045693672836052079428197978459665 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (4754134492676525810155039726295176654849445603772895623116425274705473175447392109522933847957616745280906929800856820880054931640625 : Int) * ((693 * 2 ^ 440 : Nat) : Int)) * (((9009 * 2 ^ 520 : Nat) : Int) : Int) = (451826991069573280023909708072114534201726444539559008050056998059583489355232951980621892311506509674431567755519888341157743602359684463123595627812378036645 : Int) * ((693 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS000G032082F01AtanDown * q11EdgeS000G032082F01AtanH0) + ((q11EdgeS000G032082F01AtanDown * q11EdgeS000G032082F01AtanP6) / (13 : Rat))) = N3.frac (451826991069573280023909708072114534201726444539559008050056998059583489355232951980621892311506509674431567755519888341157743602359684463123595627812378036645) (((9009 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((8033384953 : Int) * 1099511627776 - (16066769905 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := rfl
  have hBridge43 : (q11EdgeS000G032082F01AtanUp - q11EdgeS000G032082F01AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt47 : ((451826991069573280023909708072114534201726444539559008050056998059583489355232951980621892311506509674431567755519888341157743602359684463123595627812378036645 : Int) * 1099511627776 + (1 : Int) * ((9009 * 2 ^ 520 : Nat) : Int)) * (((9009 * 2 ^ 520 : Nat) : Int) : Int) = (451826991097697112713706482084631343644933079788048128717325723157673634404497925975649160783170347356930566923698769163630495868024775276018303790136746232229 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS000G032082F01AtanDown * q11EdgeS000G032082F01AtanH0) + ((q11EdgeS000G032082F01AtanDown * q11EdgeS000G032082F01AtanP6) / (13 : Rat))) + (q11EdgeS000G032082F01AtanUp - q11EdgeS000G032082F01AtanDown)) = N3.frac (451826991097697112713706482084631343644933079788048128717325723157673634404497925975649160783170347356930566923698769163630495868024775276018303790136746232229) (((9009 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS000G032082F01AtanSeries.lo = N3.frac (451826991069573280023903118841707684536953569654498362935213376727976660121899312615191150525685339588967768969206619084348784265354980475569855871677124130395) (((9009 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_fd7ed7799f5b8557
  have hBridge52 : q11EdgeS000G032082F01AtanSeries.hi = N3.frac (451826991097697112713706482084631343644933079788048128717325723157673634404497925975649160783170347356930566923698769163630495868024775276018303790136746232229) (((9009 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_878fde9677b199e8
  have hInt53 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt54 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt55 : (451826991069573280023903118841707684536953569654498362935213376727976660121899312615191150525685339588967768969206619084348784265354980475569855871677124130395 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) = (451826991069573280023903118841707684536953569654498362935213376727976660121899312615191150525685339588967768969206619084348784265354980475569855871677124130395 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS000G032082F01AtanDown * q11EdgeS000G032082F01AtanH0) - ((q11EdgeS000G032082F01AtanDown * q11EdgeS000G032082F01AtanP6) / (13 : Rat))) = q11EdgeS000G032082F01AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt58 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt59 : (451826991097697112713706482084631343644933079788048128717325723157673634404497925975649160783170347356930566923698769163630495868024775276018303790136746232229 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) = (451826991097697112713706482084631343644933079788048128717325723157673634404497925975649160783170347356930566923698769163630495868024775276018303790136746232229 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS000G032082F01AtanDown * q11EdgeS000G032082F01AtanH0) + ((q11EdgeS000G032082F01AtanDown * q11EdgeS000G032082F01AtanP6) / (13 : Rat))) + (q11EdgeS000G032082F01AtanUp - q11EdgeS000G032082F01AtanDown)) = q11EdgeS000G032082F01AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_f22abb0469cbb9b7 : q11EdgeS000G032082F01AtanShifted.lo = N3.frac (451826991069573280023903118841707684536953569654498362935213376727976660121899312615191150525685339588967768969206619084348784265354980475569855871677124130395) (((9009 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G032082F01AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_4e950e125df26366 : q11EdgeS000G032082F01AtanShifted.hi = N3.frac (451826991097697112713706482084631343644933079788048128717325723157673634404497925975649160783170347356930566923698769163630495868024775276018303790136746232229) (((9009 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G032082F01AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G032082F01AtanShifted_exact : atanS q11EdgeS000G032082F01AtanReduced = q11EdgeS000G032082F01AtanShifted := by
  refine q11AtanS082_exact q11EdgeS000G032082F01AtanReduced q11EdgeS000G032082F01AtanRatio q11EdgeS000G032082F01AtanIndex q11EdgeS000G032082F01AtanSeries q11EdgeS000G032082F01AtanShifted
    q11EdgeS000G032082F01AtanIndex_exact q11EdgeS000G032082F01AtanRatio_exact q11EdgeS000G032082F01AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G032082F01AtanSeries.lo = N3.frac (451826991069573280023903118841707684536953569654498362935213376727976660121899312615191150525685339588967768969206619084348784265354980475569855871677124130395) (((9009 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_fd7ed7799f5b8557
  have hBridge5 : q11EdgeS000G032082F01AtanSeries.hi = N3.frac (451826991097697112713706482084631343644933079788048128717325723157673634404497925975649160783170347356930566923698769163630495868024775276018303790136746232229) (((9009 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_878fde9677b199e8
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt8 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt9 : ((0 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) + (451826991069573280023903118841707684536953569654498362935213376727976660121899312615191150525685339588967768969206619084348784265354980475569855871677124130395 : Int) * 1) * (((9009 * 2 ^ 520 : Nat) : Int) : Int) = (451826991069573280023903118841707684536953569654498362935213376727976660121899312615191150525685339588967768969206619084348784265354980475569855871677124130395 : Int) * 1 * ((9009 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS000G032082F01AtanSeries.lo) = N3.frac (451826991069573280023903118841707684536953569654498362935213376727976660121899312615191150525685339588967768969206619084348784265354980475569855871677124130395) (((9009 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt13 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt14 : ((0 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) + (451826991097697112713706482084631343644933079788048128717325723157673634404497925975649160783170347356930566923698769163630495868024775276018303790136746232229 : Int) * 1) * (((9009 * 2 ^ 520 : Nat) : Int) : Int) = (451826991097697112713706482084631343644933079788048128717325723157673634404497925975649160783170347356930566923698769163630495868024775276018303790136746232229 : Int) * 1 * ((9009 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS000G032082F01AtanSeries.hi) = N3.frac (451826991097697112713706482084631343644933079788048128717325723157673634404497925975649160783170347356930566923698769163630495868024775276018303790136746232229) (((9009 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS000G032082F01AtanShifted.lo = N3.frac (451826991069573280023903118841707684536953569654498362935213376727976660121899312615191150525685339588967768969206619084348784265354980475569855871677124130395) (((9009 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_f22abb0469cbb9b7
  have hBridge17 : q11EdgeS000G032082F01AtanShifted.hi = N3.frac (451826991097697112713706482084631343644933079788048128717325723157673634404497925975649160783170347356930566923698769163630495868024775276018303790136746232229) (((9009 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_4e950e125df26366
  have hInt18 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt19 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt20 : (451826991069573280023903118841707684536953569654498362935213376727976660121899312615191150525685339588967768969206619084348784265354980475569855871677124130395 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) = (451826991069573280023903118841707684536953569654498362935213376727976660121899312615191150525685339588967768969206619084348784265354980475569855871677124130395 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS000G032082F01AtanSeries.lo) = q11EdgeS000G032082F01AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt23 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt24 : (451826991097697112713706482084631343644933079788048128717325723157673634404497925975649160783170347356930566923698769163630495868024775276018303790136746232229 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) = (451826991097697112713706482084631343644933079788048128717325723157673634404497925975649160783170347356930566923698769163630495868024775276018303790136746232229 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS000G032082F01AtanSeries.hi) = q11EdgeS000G032082F01AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS000G032082F01AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_5f8bdabe0aa55a8c : q11EdgeS000G032082F01AtanPositive.lo = N3.frac (4589185016005200476167007887056402660474924164277545882798209453467222096989465476436213876690630322607808753211150249813553860072305994803541201193080858336274021757708499307) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G032082F01AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_740501c8f90d9ce1 : q11EdgeS000G032082F01AtanPositive.hi = N3.frac (4589185016007882573873270072014213569404144303865030284931966396500171026811022084313941805482206585673327432587875423791764105946327946710278483745149877674128664487676249749) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G032082F01AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G032082F01AtanPositive_exact : atanP q11EdgeS000G032082F01AtanMagnitude = q11EdgeS000G032082F01AtanPositive := by
  refine q11AtanP082_exact q11EdgeS000G032082F01AtanMagnitude q11EdgeS000G032082F01AtanReduced q11EdgeS000G032082F01AtanShifted q11EdgeS000G032082F01AtanPositive
    q11EdgeS000G032082F01AtanReduced_exact q11EdgeS000G032082F01AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G032082F01AtanMagnitude = N3.frac (18631167724673771) (272250585937500) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (272250585937500 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 272250585937499 rfl
  have hInt7 : (1 : Int) * 272250585937500 < (18631167724673771 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 18358917138736270 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS000G032082F01AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS000G032082F01AtanShifted.lo = N3.frac (451826991069573280023903118841707684536953569654498362935213376727976660121899312615191150525685339588967768969206619084348784265354980475569855871677124130395) (((9009 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_f22abb0469cbb9b7
  have hBridge24 : q11EdgeS000G032082F01AtanShifted.hi = N3.frac (451826991097697112713706482084631343644933079788048128717325723157673634404497925975649160783170347356930566923698769163630495868024775276018303790136746232229) (((9009 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_4e950e125df26366
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt32 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt33 : ((157079632679489661923 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) - (451826991097697112713706482084631343644933079788048128717325723157673634404497925975649160783170347356930566923698769163630495868024775276018303790136746232229 : Int) * 100000000000000000000) * (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) = (4589185016005200476167007887056402660474924164277545882798209453467222096989465476436213876690630322607808753211150249813553860072305994803541201193080858336274021757708499307 : Int) * 100000000000000000000 * ((9009 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS000G032082F01AtanShifted.hi) = N3.frac (4589185016005200476167007887056402660474924164277545882798209453467222096989465476436213876690630322607808753211150249813553860072305994803541201193080858336274021757708499307) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt42 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt43 : ((314159265358979323847 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) - (451826991069573280023903118841707684536953569654498362935213376727976660121899312615191150525685339588967768969206619084348784265354980475569855871677124130395 : Int) * 200000000000000000000) * (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) = (4589185016007882573873270072014213569404144303865030284931966396500171026811022084313941805482206585673327432587875423791764105946327946710278483745149877674128664487676249749 : Int) * 200000000000000000000 * ((9009 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS000G032082F01AtanShifted.lo) = N3.frac (4589185016007882573873270072014213569404144303865030284931966396500171026811022084313941805482206585673327432587875423791764105946327946710278483745149877674128664487676249749) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS000G032082F01AtanPositive.lo = N3.frac (4589185016005200476167007887056402660474924164277545882798209453467222096989465476436213876690630322607808753211150249813553860072305994803541201193080858336274021757708499307) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_5f8bdabe0aa55a8c
  have hBridge46 : q11EdgeS000G032082F01AtanPositive.hi = N3.frac (4589185016007882573873270072014213569404144303865030284931966396500171026811022084313941805482206585673327432587875423791764105946327946710278483745149877674128664487676249749) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_740501c8f90d9ce1
  have hInt47 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt48 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt49 : (4589185016005200476167007887056402660474924164277545882798209453467222096989465476436213876690630322607808753211150249813553860072305994803541201193080858336274021757708499307 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) = (4589185016005200476167007887056402660474924164277545882798209453467222096989465476436213876690630322607808753211150249813553860072305994803541201193080858336274021757708499307 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS000G032082F01AtanShifted.hi) = q11EdgeS000G032082F01AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt52 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt53 : (4589185016007882573873270072014213569404144303865030284931966396500171026811022084313941805482206585673327432587875423791764105946327946710278483745149877674128664487676249749 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) = (4589185016007882573873270072014213569404144303865030284931966396500171026811022084313941805482206585673327432587875423791764105946327946710278483745149877674128664487676249749 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS000G032082F01AtanShifted.lo) = q11EdgeS000G032082F01AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS000G032082F01AtanValue_exact : atanI q11EdgeS000G032082F01AtanArgument = q11EdgeS000G032082F01AtanValue := by
  refine q11AtanI082_exact q11EdgeS000G032082F01AtanArgument q11EdgeS000G032082F01AtanMagnitude q11EdgeS000G032082F01AtanPositive q11EdgeS000G032082F01AtanValue
    q11EdgeS000G032082F01AtanMagnitude_exact q11EdgeS000G032082F01AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G032082F01AtanArgument = N3.frac (18631167724673771) (272250585937500) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (272250585937500 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 272250585937499 rfl
  have hInt7 : (0 : Int) * 272250585937500 ≤ (18631167724673771 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 18631167724673771 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS000G032082F01AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS000G032082F01AtanPositive.lo = N3.frac (4589185016005200476167007887056402660474924164277545882798209453467222096989465476436213876690630322607808753211150249813553860072305994803541201193080858336274021757708499307) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_5f8bdabe0aa55a8c
  have hBridge10 : q11EdgeS000G032082F01AtanPositive.hi = N3.frac (4589185016007882573873270072014213569404144303865030284931966396500171026811022084313941805482206585673327432587875423791764105946327946710278483745149877674128664487676249749) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_740501c8f90d9ce1
  have hInt11 : 0 < ((859165191650390625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt12 : (1711043199701 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) ≤ (4589185016005200476167007887056402660474924164277545882798209453467222096989465476436213876690630322607808753211150249813553860072305994803541201193080858336274021757708499307 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 2226898932187620235392722960405448874110688298745293917012717007299485965394393445838067611690813196014846995697640505572877296949424921727195182560411531200112748749737951232 rfl
  have hInt13 : (4589185016005200476167007887056402660474924164277545882798209453467222096989465476436213876690630322607808753211150249813553860072305994803541201193080858336274021757708499307 : Int) * 1099511627776 < ((1711043199701 : Int)+1) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 722098666466013975302159637466535202121284520534903151832780186218320971786577860656270414485593859162386818032878362399326529472763228874548487944857307199887251250262048767 rfl
  have hBridge14 : (rdn q11EdgeS000G032082F01AtanPositive.lo) = N3.frac (1711043199701) 1099511627776 := root129_rdn_cert (1711043199701 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((859165191650390625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt16 : ((1711043199703 : Int)-1) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) < (4589185016007882573873270072014213569404144303865030284931966396500171026811022084313941805482206585673327432587875423791764105946327946710278483745149877674128664487676249749 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 2226898948400596916294894724910393645955627626562360960666600043358574169983001901426763225526037040074550350945866633707737643460733251137702440919722616505878453218101428223 rfl
  have hInt17 : (4589185016007882573873270072014213569404144303865030284931966396500171026811022084313941805482206585673327432587875423791764105946327946710278483745149877674128664487676249749 : Int) * 1099511627776 ≤ (1711043199703 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 722098650253037294399987872961590430276345192717836108178897150159232767197969405067574800650370015102683462784652234264466182961454899464041229585546221894121546781898571776 rfl
  have hBridge18 : (rup q11EdgeS000G032082F01AtanPositive.hi) = N3.frac (1711043199703) 1099511627776 := root129_rup_cert (1711043199703 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS000G032082F01AtanValue.lo = N3.frac (1711043199701) (1099511627776) := rfl
  have hBridge20 : q11EdgeS000G032082F01AtanValue.hi = N3.frac (1711043199703) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1711043199701 : Int) * 1099511627776 = (1711043199701 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS000G032082F01AtanPositive.lo) = q11EdgeS000G032082F01AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1711043199703 : Int) * 1099511627776 = (1711043199703 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS000G032082F01AtanPositive.hi) = q11EdgeS000G032082F01AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS000G032082F01 : EV := ⟨⟨((1653195288231 : Rat) / 1099511627776), ((413298822059 : Rat) / 274877906944)⟩, ⟨((1497882642749 : Rat) / 1099511627776), ((748941321375 : Rat) / 549755813888)⟩, ⟨((1711043199701 : Rat) / 1099511627776), ((1711043199703 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS000G032082F01AtU_exact : edge q11EdgeS000G032082F01U q11EdgeS000G032082Y = q11EdgeS000G032082F01 := by
  refine q11Edge082_exact q11EdgeS000G032082F01U q11EdgeS000G032082Y q11EdgeS000G032082F01LogArgument q11EdgeS000G032082F01AtanArgument q11EdgeS000G032082F01LogValue q11EdgeS000G032082F01AtanValue q11EdgeS000G032082F01
    q11EdgeS000G032082F01LogArgument_exact q11EdgeS000G032082F01AtanArgument_exact q11EdgeS000G032082F01LogValue_exact q11EdgeS000G032082F01AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G032082F01U = N3.frac (18631167724673771) (4771335707551250) := rfl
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
  have hInt18 : (0 : Int) * 4771335707551250 ≤ (18631167724673771 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 18631167724673771 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS000G032082F01U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (3817068566041 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3817068566040 rfl
  have hInt22 : (0 : Int) * 3817068566041 ≤ (217800468750 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 217800468750 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS000G032082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS000G032082F01LogValue.lo = N3.frac (1497882642749) (549755813888) := rfl
  have hBridge25 : q11EdgeS000G032082F01LogValue.hi = N3.frac (748941321375) (274877906944) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (1497882642749 : Int) * (1099511627776 : Int) = (1497882642749 : Int) * 2 * 549755813888 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G032082F01LogValue.lo) = N3.frac (1497882642749) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (748941321375 : Int) * (549755813888 : Int) = (748941321375 : Int) * 2 * 274877906944 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G032082F01LogValue.hi) = N3.frac (748941321375) (549755813888) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS000G032082F01AtanValue.lo = N3.frac (1711043199701) (1099511627776) := rfl
  have hBridge37 : q11EdgeS000G032082F01AtanValue.hi = N3.frac (1711043199703) (1099511627776) := rfl
  have hInt38 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((1497882642749 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (398371014973 : Int) * 1099511627776 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G032082F01LogValue.lo) - (1 : Rat)) = N3.frac (398371014973) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (4771335707551250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (5246139090475427582443520000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (18631167724673771 : Int) * (398371014973 : Int) * (5246139090475427582443520000 : Int) = (7422117196610489168581373183 : Int) * 4771335707551250 * 1099511627776 := rfl
  have hBridge47 : (q11EdgeS000G032082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G032082F01LogValue.lo) - (1 : Rat))) = N3.frac (7422117196610489168581373183) (5246139090475427582443520000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (3817068566041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (2098455636190171032977408 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (217800468750 : Int) * (1711043199701 : Int) * (2098455636190171032977408 : Int) = (186333005473188829921875 : Int) * 3817068566041 * 1099511627776 := rfl
  have hBridge52 : (q11EdgeS000G032082Y * q11EdgeS000G032082F01AtanValue.lo) = N3.frac (186333005473188829921875) (2098455636190171032977408) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (5246139090475427582443520000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2098455636190171032977408 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (5246139090475427582443520000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((7422117196610489168581373183 : Int) * 2098455636190171032977408 + (186333005473188829921875 : Int) * 5246139090475427582443520000) * (5246139090475427582443520000 : Int) = (7887949710293461243386060683 : Int) * 5246139090475427582443520000 * 2098455636190171032977408 := rfl
  have hBridge57 : ((q11EdgeS000G032082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G032082F01LogValue.lo) - (1 : Rat))) + (q11EdgeS000G032082Y * q11EdgeS000G032082F01AtanValue.lo)) = N3.frac (7887949710293461243386060683) (5246139090475427582443520000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((748941321375 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (199185507487 : Int) * 549755813888 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G032082F01LogValue.hi) - (1 : Rat)) = N3.frac (199185507487) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (4771335707551250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (2623069545237713791221760000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (18631167724673771 : Int) * (199185507487 : Int) * (2623069545237713791221760000 : Int) = (3711058598314560168153023477 : Int) * 4771335707551250 * 549755813888 := rfl
  have hBridge67 : (q11EdgeS000G032082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G032082F01LogValue.hi) - (1 : Rat))) = N3.frac (3711058598314560168153023477) (2623069545237713791221760000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (3817068566041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (2098455636190171032977408 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (217800468750 : Int) * (1711043199703 : Int) * (2098455636190171032977408 : Int) = (186333005473406630390625 : Int) * 3817068566041 * 1099511627776 := rfl
  have hBridge72 : (q11EdgeS000G032082Y * q11EdgeS000G032082F01AtanValue.hi) = N3.frac (186333005473406630390625) (2098455636190171032977408) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (2623069545237713791221760000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (2098455636190171032977408 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (2623069545237713791221760000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((3711058598314560168153023477 : Int) * 2098455636190171032977408 + (186333005473406630390625 : Int) * 2623069545237713791221760000) * (2623069545237713791221760000 : Int) = (3943974855156318456141304727 : Int) * 2623069545237713791221760000 * 2098455636190171032977408 := rfl
  have hBridge77 : ((q11EdgeS000G032082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G032082F01LogValue.hi) - (1 : Rat))) + (q11EdgeS000G032082Y * q11EdgeS000G032082F01AtanValue.hi)) = N3.frac (3943974855156318456141304727) (2623069545237713791221760000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (5246139090475427582443520000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (1653195288231 : Int) * 5246139090475427582443520000 ≤ (7887949710293461243386060683 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1550505383893933875431211008 rfl
  have hInt80 : (7887949710293461243386060683 : Int) * 1099511627776 < ((1653195288231 : Int)+1) * 5246139090475427582443520000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3695633706581493707012308991 rfl
  have hBridge81 : (rdn ((q11EdgeS000G032082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G032082F01LogValue.lo) - (1 : Rat))) + (q11EdgeS000G032082Y * q11EdgeS000G032082F01AtanValue.lo))) = N3.frac (1653195288231) 1099511627776 := root129_rdn_cert (1653195288231 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (2623069545237713791221760000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((1653195288236 : Int)-1) * 2623069545237713791221760000 < (3943974855156318456141304727 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 824909972065088248219697151 rfl
  have hInt84 : (3943974855156318456141304727 : Int) * 1099511627776 ≤ (1653195288236 : Int) * 2623069545237713791221760000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1798159573172625543002062848 rfl
  have hBridge85 : (rup ((q11EdgeS000G032082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G032082F01LogValue.hi) - (1 : Rat))) + (q11EdgeS000G032082Y * q11EdgeS000G032082F01AtanValue.hi))) = N3.frac (1653195288236) 1099511627776 := root129_rup_cert (1653195288236 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS000G032082F01.g.lo = N3.frac (1653195288231) (1099511627776) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (1653195288231 : Int) * 1099511627776 = (1653195288231 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS000G032082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G032082F01LogValue.lo) - (1 : Rat))) + (q11EdgeS000G032082Y * q11EdgeS000G032082F01AtanValue.lo))) = q11EdgeS000G032082F01.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS000G032082F01.g.hi = N3.frac (413298822059) (274877906944) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (1653195288236 : Int) * 274877906944 = (413298822059 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS000G032082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G032082F01LogValue.hi) - (1 : Rat))) + (q11EdgeS000G032082Y * q11EdgeS000G032082F01AtanValue.hi))) = q11EdgeS000G032082F01.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS000G032082F01.l.lo = N3.frac (1497882642749) (1099511627776) := rfl
  have hInt97 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (1497882642749 : Int) * 1099511627776 = (1497882642749 : Int) * 1099511627776 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G032082F01LogValue.lo) = q11EdgeS000G032082F01.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS000G032082F01.l.hi = N3.frac (748941321375) (549755813888) := rfl
  have hInt102 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (748941321375 : Int) * 549755813888 = (748941321375 : Int) * 549755813888 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G032082F01LogValue.hi) = q11EdgeS000G032082F01.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS000G032082F01.a.lo = N3.frac (1711043199701) (1099511627776) := rfl
  have hInt107 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (1711043199701 : Int) * 1099511627776 = (1711043199701 : Int) * 1099511627776 := rfl
  have hBridge110 : q11EdgeS000G032082F01AtanValue.lo = q11EdgeS000G032082F01.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS000G032082F01.a.hi = N3.frac (1711043199703) (1099511627776) := rfl
  have hInt112 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (1711043199703 : Int) * 1099511627776 = (1711043199703 : Int) * 1099511627776 := rfl
  have hBridge115 : q11EdgeS000G032082F01AtanValue.hi = q11EdgeS000G032082F01.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS000G032082F01_exact : edge (q11EdgeS000G032082X + frequencyEdge 1) q11EdgeS000G032082Y = q11EdgeS000G032082F01 := by
  rw [q11EdgeS000G032082F01U_exact]
  exact q11EdgeS000G032082F01AtU_exact

end Li2Lean.P0.Q11Data
end
