/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S002G015.Coordinates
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
def q11EdgeS002G015082E0U : Rat := ((12027956272611515351929 : Rat) / 5026922286208286605000)
def q11EdgeS002G015082E0LogArgument : Rat := ((145377647901379076736093856723020848724021041 : Rat) / 25269947671577546949142941369822426025000000)
def q11EdgeS002G015082E0AtanArgument : Rat := ((12027956272611515351929 : Rat) / 840187958450000000000)
theorem q11EdgeS002G015082E0U_exact : q11EdgeS002G015082X = q11EdgeS002G015082E0U := by
  have hBridge1 : q11EdgeS002G015082X = N3.frac (12027956272611515351929) (5026922286208286605000) := rfl
  have hBridge2 : q11EdgeS002G015082E0U = N3.frac (12027956272611515351929) (5026922286208286605000) := rfl
  have hInt3 : (5026922286208286605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5026922286208286605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (12027956272611515351929 : Int) * 5026922286208286605000 = (12027956272611515351929 : Int) * 5026922286208286605000 := rfl
  have hBridge6 : q11EdgeS002G015082X = q11EdgeS002G015082E0U := by simpa only [hBridge1, hBridge2] using N3.eq hInt3 hInt4 hInt5
  exact hBridge6
theorem q11EdgeS002G015082E0LogArgument_exact : q11EdgeS002G015082E0U ^ 2 + q11EdgeS002G015082Y ^ 2 = q11EdgeS002G015082E0LogArgument := by
  have hBridge1 : q11EdgeS002G015082E0U = N3.frac (12027956272611515351929) (5026922286208286605000) := rfl
  have hInt2 : (5026922286208286605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (5026922286208286605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (25269947671577546949142941369822426025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (12027956272611515351929 : Int) * (12027956272611515351929 : Int) * (25269947671577546949142941369822426025000000 : Int) = (144671732095854697809691356723020848724021041 : Int) * 5026922286208286605000 * 5026922286208286605000 := rfl
  have hBridge6 : (q11EdgeS002G015082E0U * q11EdgeS002G015082E0U) = N3.frac (144671732095854697809691356723020848724021041) (25269947671577546949142941369822426025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G015082E0U ^ 2) = (q11EdgeS002G015082E0U * q11EdgeS002G015082E0U) := pow_two q11EdgeS002G015082E0U
  have hBridge8 : (q11EdgeS002G015082E0U ^ 2) = N3.frac (144671732095854697809691356723020848724021041) (25269947671577546949142941369822426025000000) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G015082Y = N3.frac (168037591690000000) (1005384457241657321) := rfl
  have hInt10 : (1005384457241657321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1005384457241657321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1010797906863101877965717654792897041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (168037591690000000 : Int) * (168037591690000000 : Int) * (1010797906863101877965717654792897041 : Int) = (28236632220975157056100000000000000 : Int) * 1005384457241657321 * 1005384457241657321 := rfl
  have hBridge14 : (q11EdgeS002G015082Y * q11EdgeS002G015082Y) = N3.frac (28236632220975157056100000000000000) (1010797906863101877965717654792897041) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS002G015082Y ^ 2) = (q11EdgeS002G015082Y * q11EdgeS002G015082Y) := pow_two q11EdgeS002G015082Y
  have hBridge16 : (q11EdgeS002G015082Y ^ 2) = N3.frac (28236632220975157056100000000000000) (1010797906863101877965717654792897041) := hBridge15.trans hBridge14
  have hInt17 : (25269947671577546949142941369822426025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1010797906863101877965717654792897041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (25269947671577546949142941369822426025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((144671732095854697809691356723020848724021041 : Int) * 1010797906863101877965717654792897041 + (28236632220975157056100000000000000 : Int) * 25269947671577546949142941369822426025000000) * (25269947671577546949142941369822426025000000 : Int) = (145377647901379076736093856723020848724021041 : Int) * 25269947671577546949142941369822426025000000 * 1010797906863101877965717654792897041 := rfl
  have hBridge21 : ((q11EdgeS002G015082E0U ^ 2) + (q11EdgeS002G015082Y ^ 2)) = N3.frac (145377647901379076736093856723020848724021041) (25269947671577546949142941369822426025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS002G015082E0LogArgument = N3.frac (145377647901379076736093856723020848724021041) (25269947671577546949142941369822426025000000) := rfl
  have hInt23 : (25269947671577546949142941369822426025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (25269947671577546949142941369822426025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (145377647901379076736093856723020848724021041 : Int) * 25269947671577546949142941369822426025000000 = (145377647901379076736093856723020848724021041 : Int) * 25269947671577546949142941369822426025000000 := rfl
  have hBridge26 : ((q11EdgeS002G015082E0U ^ 2) + (q11EdgeS002G015082Y ^ 2)) = q11EdgeS002G015082E0LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS002G015082E0AtanArgument_exact : q11EdgeS002G015082E0U / q11EdgeS002G015082Y = q11EdgeS002G015082E0AtanArgument := by
  have hBridge1 : q11EdgeS002G015082E0U = N3.frac (12027956272611515351929) (5026922286208286605000) := rfl
  have hBridge2 : q11EdgeS002G015082Y = N3.frac (168037591690000000) (1005384457241657321) := rfl
  have hInt3 : (5026922286208286605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1005384457241657321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (840187958450000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (168037591690000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (12027956272611515351929 : Int) * 1005384457241657321 * (840187958450000000000 : Int) = (12027956272611515351929 : Int) * 5026922286208286605000 * (168037591690000000 : Int) := rfl
  have hBridge8 : (q11EdgeS002G015082E0U / q11EdgeS002G015082Y) = N3.frac (12027956272611515351929) (840187958450000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS002G015082E0AtanArgument = N3.frac (12027956272611515351929) (840187958450000000000) := rfl
  have hInt10 : (840187958450000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (840187958450000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (12027956272611515351929 : Int) * 840187958450000000000 = (12027956272611515351929 : Int) * 840187958450000000000 := rfl
  have hBridge13 : (q11EdgeS002G015082E0U / q11EdgeS002G015082Y) = q11EdgeS002G015082E0AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS002G015082E0LogK : Int := 3
def q11EdgeS002G015082E0LogDown : Rat := ((790684335617 : Rat) / 1099511627776)
def q11EdgeS002G015082E0LogUp : Rat := ((395342167809 : Rat) / 549755813888)
def q11EdgeS002G015082E0LogY : Rat := ((-308827292159 : Rat) / 1890195963393)
theorem q11EdgeS002G015082E0LogK_exact : logRed q11EdgeS002G015082E0LogArgument = q11EdgeS002G015082E0LogK := by
  have hBridge1 : q11EdgeS002G015082E0LogArgument = N3.frac (145377647901379076736093856723020848724021041) (25269947671577546949142941369822426025000000) := rfl
  have hInt2 : (25269947671577546949142941369822426025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (7103888474338345472787987086456262824956561 : Int) * 145377647901379076736093856723020848724021041 + (-40868568893579861329740192761659170625084003 : Int) * 25269947671577546949142941369822426025000000 = 1 := rfl
  have hBridge4 : q11EdgeS002G015082E0LogArgument.num = (145377647901379076736093856723020848724021041 : Int) ∧ q11EdgeS002G015082E0LogArgument.den = (25269947671577546949142941369822426025000000 : Nat) := N3.canonical hInt2 (7103888474338345472787987086456262824956561) (-40868568893579861329740192761659170625084003) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 146 ≤ 145377647901379076736093856723020848724021041 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (145377647901379076736093856723020848724021041 : Nat) < 2 ^ (146 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 145377647901379076736093856723020848724021041 = 146 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 144 ≤ 25269947671577546949142941369822426025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (25269947671577546949142941369822426025000000 : Nat) < 2 ^ (144 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 25269947671577546949142941369822426025000000 = 144 := N3.log2 hInt8 hInt9
  have hBridge11 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt12 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt13 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge14 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (2 : Int) = (4 : Rat) := hBridge14
  have hBridge16 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge15.trans hBridge11
  have hInt17 : (25269947671577546949142941369822426025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (101079790686310187796571765479289704100000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (145377647901379076736093856723020848724021041 : Int) * 1 * (101079790686310187796571765479289704100000000 : Int) = (145377647901379076736093856723020848724021041 : Int) * 25269947671577546949142941369822426025000000 * (4 : Int) := rfl
  have hBridge22 : (q11EdgeS002G015082E0LogArgument / pow2z (2 : Int)) = N3.frac (145377647901379076736093856723020848724021041) (101079790686310187796571765479289704100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt40 : 0 < (101079790686310187796571765479289704100000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 101079790686310187796571765479289704099999999 rfl
  have hInt41 : (4 : Int) * 101079790686310187796571765479289704100000000 < (145377647901379076736093856723020848724021041 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 31813780958896479021994508251903729772063122 rfl
  have hBridge42 : ((4 : Rat) / (3 : Rat)) < (q11EdgeS002G015082E0LogArgument / pow2z (2 : Int)) := by simpa only [hBridge30, hBridge22] using N3.lt hInt39 hInt40 hInt41
  have hInt43 : (146 : Int) - 144 = 2 := rfl
  have he : (Nat.log2 q11EdgeS002G015082E0LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS002G015082E0LogArgument.den : Int) = 2 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 145377647901379076736093856723020848724021041 : Int) - (Nat.log2 25269947671577546949142941369822426025000000 : Int)) = 2
    rw [hBridge7, hBridge10]
    exact hInt43
  exact root129_logRed_upper q11EdgeS002G015082E0LogArgument (2) he hBridge42
theorem q11EdgeS002G015082E0LogDown_exact : rdn (q11EdgeS002G015082E0LogArgument / pow2z q11EdgeS002G015082E0LogK) = q11EdgeS002G015082E0LogDown := by
  have hBridge1 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt2 : 0 ≤ (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3 rfl
  have hInt3 : ((2 : Int) ^ 3) = 8 := rfl
  have hBridge4 : pow2z (3 : Int) = (8 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (3 : Int) = (8 : Rat) := hBridge4
  have hBridge6 : pow2z (3 : Int) = N3.frac (8) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS002G015082E0LogK = pow2z (3 : Int) := by simp only [q11EdgeS002G015082E0LogK]
  have hBridge8 : pow2z q11EdgeS002G015082E0LogK = N3.frac (8) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G015082E0LogArgument = N3.frac (145377647901379076736093856723020848724021041) (25269947671577546949142941369822426025000000) := rfl
  have hInt10 : (25269947671577546949142941369822426025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (202159581372620375593143530958579408200000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (145377647901379076736093856723020848724021041 : Int) * 1 * (202159581372620375593143530958579408200000000 : Int) = (145377647901379076736093856723020848724021041 : Int) * 25269947671577546949142941369822426025000000 * (8 : Int) := rfl
  have hBridge15 : (q11EdgeS002G015082E0LogArgument / pow2z q11EdgeS002G015082E0LogK) = N3.frac (145377647901379076736093856723020848724021041) (202159581372620375593143530958579408200000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (202159581372620375593143530958579408200000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (790684335617 : Int) * 202159581372620375593143530958579408200000000 ≤ (145377647901379076736093856723020848724021041 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 70308387108874500936544033779385522584034816 rfl
  have hInt18 : (145377647901379076736093856723020848724021041 : Int) * 1099511627776 < ((790684335617 : Int)+1) * 202159581372620375593143530958579408200000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 131851194263745874656599497179193885615965183 rfl
  have hBridge19 : (rdn (q11EdgeS002G015082E0LogArgument / pow2z q11EdgeS002G015082E0LogK)) = N3.frac (790684335617) 1099511627776 := root129_rdn_cert (790684335617 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS002G015082E0LogDown = N3.frac (790684335617) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (790684335617 : Int) * 1099511627776 = (790684335617 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS002G015082E0LogArgument / pow2z q11EdgeS002G015082E0LogK)) = q11EdgeS002G015082E0LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS002G015082E0LogUp_exact : rup (q11EdgeS002G015082E0LogArgument / pow2z q11EdgeS002G015082E0LogK) = q11EdgeS002G015082E0LogUp := by
  have hBridge1 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt2 : 0 ≤ (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3 rfl
  have hInt3 : ((2 : Int) ^ 3) = 8 := rfl
  have hBridge4 : pow2z (3 : Int) = (8 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (3 : Int) = (8 : Rat) := hBridge4
  have hBridge6 : pow2z (3 : Int) = N3.frac (8) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS002G015082E0LogK = pow2z (3 : Int) := by simp only [q11EdgeS002G015082E0LogK]
  have hBridge8 : pow2z q11EdgeS002G015082E0LogK = N3.frac (8) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G015082E0LogArgument = N3.frac (145377647901379076736093856723020848724021041) (25269947671577546949142941369822426025000000) := rfl
  have hInt10 : (25269947671577546949142941369822426025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (202159581372620375593143530958579408200000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (145377647901379076736093856723020848724021041 : Int) * 1 * (202159581372620375593143530958579408200000000 : Int) = (145377647901379076736093856723020848724021041 : Int) * 25269947671577546949142941369822426025000000 * (8 : Int) := rfl
  have hBridge15 : (q11EdgeS002G015082E0LogArgument / pow2z q11EdgeS002G015082E0LogK) = N3.frac (145377647901379076736093856723020848724021041) (202159581372620375593143530958579408200000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (202159581372620375593143530958579408200000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((790684335618 : Int)-1) * 202159581372620375593143530958579408200000000 < (145377647901379076736093856723020848724021041 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 70308387108874500936544033779385522584034815 rfl
  have hInt18 : (145377647901379076736093856723020848724021041 : Int) * 1099511627776 ≤ (790684335618 : Int) * 202159581372620375593143530958579408200000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 131851194263745874656599497179193885615965184 rfl
  have hBridge19 : (rup (q11EdgeS002G015082E0LogArgument / pow2z q11EdgeS002G015082E0LogK)) = N3.frac (790684335618) 1099511627776 := root129_rup_cert (790684335618 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS002G015082E0LogUp = N3.frac (395342167809) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (790684335618 : Int) * 549755813888 = (395342167809 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS002G015082E0LogArgument / pow2z q11EdgeS002G015082E0LogK)) = q11EdgeS002G015082E0LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS002G015082E0LogY_exact : logCoordinate q11EdgeS002G015082E0LogDown = q11EdgeS002G015082E0LogY := by
  have hBridge1 : q11EdgeS002G015082E0LogDown = N3.frac (790684335617) (1099511627776) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((790684335617 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-308827292159 : Int) * 1099511627776 * 1 := rfl
  have hBridge7 : (q11EdgeS002G015082E0LogDown - (1 : Rat)) = N3.frac (-308827292159) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((790684335617 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (1890195963393 : Int) * 1099511627776 * 1 := rfl
  have hBridge13 : (q11EdgeS002G015082E0LogDown + (1 : Rat)) = N3.frac (1890195963393) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1890195963393 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1890195963393 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-308827292159 : Int) * 1099511627776 * (1890195963393 : Int) = (-308827292159 : Int) * 1099511627776 * (1890195963393 : Int) := rfl
  have hBridge19 : ((q11EdgeS002G015082E0LogDown - (1 : Rat)) / (q11EdgeS002G015082E0LogDown + (1 : Rat))) = N3.frac (-308827292159) (1890195963393) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS002G015082E0LogDown = ((q11EdgeS002G015082E0LogDown - (1 : Rat)) / (q11EdgeS002G015082E0LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS002G015082E0LogDown = N3.frac (-308827292159) (1890195963393) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS002G015082E0LogY = N3.frac (-308827292159) (1890195963393) := rfl
  have hInt23 : (1890195963393 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1890195963393 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-308827292159 : Int) * 1890195963393 = (-308827292159 : Int) * 1890195963393 := rfl
  have hBridge26 : logCoordinate q11EdgeS002G015082E0LogDown = q11EdgeS002G015082E0LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS002G015082E0LogH0 : Rat := ((25130224523826431570464053744434638616316331431172527909488717413464022593343444056725263922625100626439212830448830430217132 : Rat) / 24904999296692926870134635839855964461038788357488272244719235822097483004337761715086780366718564234196425853674391599148985)
def q11EdgeS002G015082E0LogH1 : Rat := ((2361487692981782063170108828725979501006372268856490604876252867508866366230513440642633704503500787 : Rat) / 6970643482328195252609833548509187981690821382385736822803505816753576911538392309200720407857550265)
def q11EdgeS002G015082E0LogH2 : Rat := ((397799690044236514058118540886856696845184415888859524777873961350234347872 : Rat) / 1951008710294429801606613939602251170325977670634316992943408963202983212985)
def q11EdgeS002G015082E0LogH3 : Rat := ((15932904930481406075474210495771932220648006542655 : Rat) / 109213302826194314247553853931420253023057775337253)
def q11EdgeS002G015082E0LogH4 : Rat := ((495797743799252449910228 : Rat) / 4366805397811011706310771)
def q11EdgeS002G015082E0LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS002G015082E0LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS002G015082E0LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS002G015082E0LogP1 : Rat := ((95374296382260342881281 : Rat) / 3572840780027191396072449)
def q11EdgeS002G015082E0LogP2 : Rat := ((9096256410411238328164543646066517692860200961 : Rat) / 12765191239425309457506294615360808794902856857601)
def q11EdgeS002G015082E0LogP3 : Rat := ((867549054855597020416760591996180505630577090044836612422119425111041 : Rat) / 45607995825064592764829936250442235150477400092750267367508261477472334849)
def q11EdgeS002G015082E0LogP4 : Rat := ((82741880683947546657377944313066234591925940087818176625309142288294731641903749717305323521 : Rat) / 162950107379100668242827277757357641130434785562263977675926110002031668061936443591705152391475201)
def q11EdgeS002G015082E0LogP5 : Rat := ((7891448651576435444262405091126123407706129865939001355690485865249508172234767168251212541995730958174656999910401 : Rat) / 582194788753860628133017461191438130258049597967258312214215902334746355945558066066963696884330073007189175800180582837249)
def q11EdgeS002G015082E0LogP6 : Rat := ((752641362580839688067604936007571379850522830925178434158948327045420533013847648459081760900521168162887675242298413522259751155180103681 : Rat) / 2080089283179109323722382050915639605742691534935230312577956622710917270370174458934304769565214136548553958558894538910485505911205724155579852801)
theorem q11EdgeS002G015082E0LogH6_exact : hsum (q11EdgeS002G015082E0LogY ^ 2) 6 0 = q11EdgeS002G015082E0LogH6 := by
  have hBridge1 : q11EdgeS002G015082E0LogY = N3.frac (-308827292159) (1890195963393) := rfl
  have hInt2 : (1890195963393 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1890195963393 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3572840780027191396072449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-308827292159 : Int) * (-308827292159 : Int) * (3572840780027191396072449 : Int) = (95374296382260342881281 : Int) * 1890195963393 * 1890195963393 := rfl
  have hBridge6 : (q11EdgeS002G015082E0LogY * q11EdgeS002G015082E0LogY) = N3.frac (95374296382260342881281) (3572840780027191396072449) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G015082E0LogY ^ 2) = (q11EdgeS002G015082E0LogY * q11EdgeS002G015082E0LogY) := pow_two q11EdgeS002G015082E0LogY
  have hBridge8 : (q11EdgeS002G015082E0LogY ^ 2) = N3.frac (95374296382260342881281) (3572840780027191396072449) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G015082E0LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS002G015082E0LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS002G015082E0LogH5_exact : hsum (q11EdgeS002G015082E0LogY ^ 2) 5 1 = q11EdgeS002G015082E0LogH5 := by
  have hBridge1 : q11EdgeS002G015082E0LogY = N3.frac (-308827292159) (1890195963393) := rfl
  have hInt2 : (1890195963393 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1890195963393 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3572840780027191396072449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-308827292159 : Int) * (-308827292159 : Int) * (3572840780027191396072449 : Int) = (95374296382260342881281 : Int) * 1890195963393 * 1890195963393 := rfl
  have hBridge6 : (q11EdgeS002G015082E0LogY * q11EdgeS002G015082E0LogY) = N3.frac (95374296382260342881281) (3572840780027191396072449) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G015082E0LogY ^ 2) = (q11EdgeS002G015082E0LogY * q11EdgeS002G015082E0LogY) := pow_two q11EdgeS002G015082E0LogY
  have hBridge8 : (q11EdgeS002G015082E0LogY ^ 2) = N3.frac (95374296382260342881281) (3572840780027191396072449) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G015082E0LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G015082E0LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (3572840780027191396072449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (95374296382260342881281 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 3572840780027191396072449 * 1 := rfl
  have hBridge23 : ((q11EdgeS002G015082E0LogY ^ 2) * q11EdgeS002G015082E0LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS002G015082E0LogY ^ 2) * q11EdgeS002G015082E0LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS002G015082E0LogY ^ 2) * q11EdgeS002G015082E0LogH6)) = q11EdgeS002G015082E0LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G015082E0LogY ^ 2) 5 0 q11EdgeS002G015082E0LogH6 q11EdgeS002G015082E0LogH5 q11EdgeS002G015082E0LogH6_exact hBridge32
theorem q11EdgeS002G015082E0LogH4_exact : hsum (q11EdgeS002G015082E0LogY ^ 2) 4 2 = q11EdgeS002G015082E0LogH4 := by
  have hBridge1 : q11EdgeS002G015082E0LogY = N3.frac (-308827292159) (1890195963393) := rfl
  have hInt2 : (1890195963393 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1890195963393 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3572840780027191396072449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-308827292159 : Int) * (-308827292159 : Int) * (3572840780027191396072449 : Int) = (95374296382260342881281 : Int) * 1890195963393 * 1890195963393 := rfl
  have hBridge6 : (q11EdgeS002G015082E0LogY * q11EdgeS002G015082E0LogY) = N3.frac (95374296382260342881281) (3572840780027191396072449) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G015082E0LogY ^ 2) = (q11EdgeS002G015082E0LogY * q11EdgeS002G015082E0LogY) := pow_two q11EdgeS002G015082E0LogY
  have hBridge8 : (q11EdgeS002G015082E0LogY ^ 2) = N3.frac (95374296382260342881281) (3572840780027191396072449) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G015082E0LogH4 = N3.frac (495797743799252449910228) (4366805397811011706310771) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G015082E0LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (3572840780027191396072449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (39301248580299105356796939 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (95374296382260342881281 : Int) * (1 : Int) * (39301248580299105356796939 : Int) = (95374296382260342881281 : Int) * 3572840780027191396072449 * 11 := rfl
  have hBridge23 : ((q11EdgeS002G015082E0LogY ^ 2) * q11EdgeS002G015082E0LogH5) = N3.frac (95374296382260342881281) (39301248580299105356796939) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (39301248580299105356796939 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (4366805397811011706310771 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 39301248580299105356796939 + (95374296382260342881281 : Int) * 9) * (4366805397811011706310771 : Int) = (495797743799252449910228 : Int) * 9 * 39301248580299105356796939 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS002G015082E0LogY ^ 2) * q11EdgeS002G015082E0LogH5)) = N3.frac (495797743799252449910228) (4366805397811011706310771) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (4366805397811011706310771 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (4366805397811011706310771 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (495797743799252449910228 : Int) * 4366805397811011706310771 = (495797743799252449910228 : Int) * 4366805397811011706310771 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS002G015082E0LogY ^ 2) * q11EdgeS002G015082E0LogH5)) = q11EdgeS002G015082E0LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G015082E0LogY ^ 2) 4 1 q11EdgeS002G015082E0LogH5 q11EdgeS002G015082E0LogH4 q11EdgeS002G015082E0LogH5_exact hBridge32
theorem q11EdgeS002G015082E0LogH3_exact : hsum (q11EdgeS002G015082E0LogY ^ 2) 3 3 = q11EdgeS002G015082E0LogH3 := by
  have hBridge1 : q11EdgeS002G015082E0LogY = N3.frac (-308827292159) (1890195963393) := rfl
  have hInt2 : (1890195963393 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1890195963393 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3572840780027191396072449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-308827292159 : Int) * (-308827292159 : Int) * (3572840780027191396072449 : Int) = (95374296382260342881281 : Int) * 1890195963393 * 1890195963393 := rfl
  have hBridge6 : (q11EdgeS002G015082E0LogY * q11EdgeS002G015082E0LogY) = N3.frac (95374296382260342881281) (3572840780027191396072449) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G015082E0LogY ^ 2) = (q11EdgeS002G015082E0LogY * q11EdgeS002G015082E0LogY) := pow_two q11EdgeS002G015082E0LogY
  have hBridge8 : (q11EdgeS002G015082E0LogY ^ 2) = N3.frac (95374296382260342881281) (3572840780027191396072449) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G015082E0LogH3 = N3.frac (15932904930481406075474210495771932220648006542655) (109213302826194314247553853931420253023057775337253) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G015082E0LogH4 = N3.frac (495797743799252449910228) (4366805397811011706310771) := rfl
  have hInt19 : (3572840780027191396072449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (4366805397811011706310771 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (15601900403742044892507693418774321860436825048179 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (95374296382260342881281 : Int) * (495797743799252449910228 : Int) * (15601900403742044892507693418774321860436825048179 : Int) = (47286360962765883280931010999658622887311642068 : Int) * 3572840780027191396072449 * 4366805397811011706310771 := rfl
  have hBridge23 : ((q11EdgeS002G015082E0LogY ^ 2) * q11EdgeS002G015082E0LogH4) = N3.frac (47286360962765883280931010999658622887311642068) (15601900403742044892507693418774321860436825048179) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (15601900403742044892507693418774321860436825048179 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (109213302826194314247553853931420253023057775337253 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 15601900403742044892507693418774321860436825048179 + (47286360962765883280931010999658622887311642068 : Int) * 7) * (109213302826194314247553853931420253023057775337253 : Int) = (15932904930481406075474210495771932220648006542655 : Int) * 7 * 15601900403742044892507693418774321860436825048179 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS002G015082E0LogY ^ 2) * q11EdgeS002G015082E0LogH4)) = N3.frac (15932904930481406075474210495771932220648006542655) (109213302826194314247553853931420253023057775337253) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (109213302826194314247553853931420253023057775337253 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (109213302826194314247553853931420253023057775337253 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (15932904930481406075474210495771932220648006542655 : Int) * 109213302826194314247553853931420253023057775337253 = (15932904930481406075474210495771932220648006542655 : Int) * 109213302826194314247553853931420253023057775337253 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS002G015082E0LogY ^ 2) * q11EdgeS002G015082E0LogH4)) = q11EdgeS002G015082E0LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G015082E0LogY ^ 2) 3 2 q11EdgeS002G015082E0LogH4 q11EdgeS002G015082E0LogH3 q11EdgeS002G015082E0LogH4_exact hBridge32
theorem q11EdgeS002G015082E0LogH2_exact : hsum (q11EdgeS002G015082E0LogY ^ 2) 2 4 = q11EdgeS002G015082E0LogH2 := by
  have hBridge1 : q11EdgeS002G015082E0LogY = N3.frac (-308827292159) (1890195963393) := rfl
  have hInt2 : (1890195963393 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1890195963393 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3572840780027191396072449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-308827292159 : Int) * (-308827292159 : Int) * (3572840780027191396072449 : Int) = (95374296382260342881281 : Int) * 1890195963393 * 1890195963393 := rfl
  have hBridge6 : (q11EdgeS002G015082E0LogY * q11EdgeS002G015082E0LogY) = N3.frac (95374296382260342881281) (3572840780027191396072449) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G015082E0LogY ^ 2) = (q11EdgeS002G015082E0LogY * q11EdgeS002G015082E0LogY) := pow_two q11EdgeS002G015082E0LogY
  have hBridge8 : (q11EdgeS002G015082E0LogY ^ 2) = N3.frac (95374296382260342881281) (3572840780027191396072449) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G015082E0LogH2 = N3.frac (397799690044236514058118540886856696845184415888859524777873961350234347872) (1951008710294429801606613939602251170325977670634316992943408963202983212985) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G015082E0LogH3 = N3.frac (15932904930481406075474210495771932220648006542655) (109213302826194314247553853931420253023057775337253) := rfl
  have hInt19 : (3572840780027191396072449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (109213302826194314247553853931420253023057775337253 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (390201742058885960321322787920450234065195534126863398588681792640596642597 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (95374296382260342881281 : Int) * (15932904930481406075474210495771932220648006542655 : Int) * (390201742058885960321322787920450234065195534126863398588681792640596642597 : Int) = (1519589597070110747359150593281292555997776352399225237838433741927541055 : Int) * 3572840780027191396072449 * 109213302826194314247553853931420253023057775337253 := rfl
  have hBridge23 : ((q11EdgeS002G015082E0LogY ^ 2) * q11EdgeS002G015082E0LogH3) = N3.frac (1519589597070110747359150593281292555997776352399225237838433741927541055) (390201742058885960321322787920450234065195534126863398588681792640596642597) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (390201742058885960321322787920450234065195534126863398588681792640596642597 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1951008710294429801606613939602251170325977670634316992943408963202983212985 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 390201742058885960321322787920450234065195534126863398588681792640596642597 + (1519589597070110747359150593281292555997776352399225237838433741927541055 : Int) * 5) * (1951008710294429801606613939602251170325977670634316992943408963202983212985 : Int) = (397799690044236514058118540886856696845184415888859524777873961350234347872 : Int) * 5 * 390201742058885960321322787920450234065195534126863398588681792640596642597 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS002G015082E0LogY ^ 2) * q11EdgeS002G015082E0LogH3)) = N3.frac (397799690044236514058118540886856696845184415888859524777873961350234347872) (1951008710294429801606613939602251170325977670634316992943408963202983212985) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1951008710294429801606613939602251170325977670634316992943408963202983212985 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1951008710294429801606613939602251170325977670634316992943408963202983212985 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (397799690044236514058118540886856696845184415888859524777873961350234347872 : Int) * 1951008710294429801606613939602251170325977670634316992943408963202983212985 = (397799690044236514058118540886856696845184415888859524777873961350234347872 : Int) * 1951008710294429801606613939602251170325977670634316992943408963202983212985 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS002G015082E0LogY ^ 2) * q11EdgeS002G015082E0LogH3)) = q11EdgeS002G015082E0LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G015082E0LogY ^ 2) 2 3 q11EdgeS002G015082E0LogH3 q11EdgeS002G015082E0LogH2 q11EdgeS002G015082E0LogH3_exact hBridge32
theorem q11EdgeS002G015082E0LogH1_exact : hsum (q11EdgeS002G015082E0LogY ^ 2) 1 5 = q11EdgeS002G015082E0LogH1 := by
  have hBridge1 : q11EdgeS002G015082E0LogY = N3.frac (-308827292159) (1890195963393) := rfl
  have hInt2 : (1890195963393 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1890195963393 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3572840780027191396072449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-308827292159 : Int) * (-308827292159 : Int) * (3572840780027191396072449 : Int) = (95374296382260342881281 : Int) * 1890195963393 * 1890195963393 := rfl
  have hBridge6 : (q11EdgeS002G015082E0LogY * q11EdgeS002G015082E0LogY) = N3.frac (95374296382260342881281) (3572840780027191396072449) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G015082E0LogY ^ 2) = (q11EdgeS002G015082E0LogY * q11EdgeS002G015082E0LogY) := pow_two q11EdgeS002G015082E0LogY
  have hBridge8 : (q11EdgeS002G015082E0LogY ^ 2) = N3.frac (95374296382260342881281) (3572840780027191396072449) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G015082E0LogH1 = N3.frac (2361487692981782063170108828725979501006372268856490604876252867508866366230513440642633704503500787) (6970643482328195252609833548509187981690821382385736822803505816753576911538392309200720407857550265) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G015082E0LogH2 = N3.frac (397799690044236514058118540886856696845184415888859524777873961350234347872) (1951008710294429801606613939602251170325977670634316992943408963202983212985) := rfl
  have hInt19 : (3572840780027191396072449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1951008710294429801606613939602251170325977670634316992943408963202983212985 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (6970643482328195252609833548509187981690821382385736822803505816753576911538392309200720407857550265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (95374296382260342881281 : Int) * (397799690044236514058118540886856696845184415888859524777873961350234347872 : Int) * (6970643482328195252609833548509187981690821382385736822803505816753576911538392309200720407857550265 : Int) = (37939865539050312300164312556250173776098474727911663941750928591007395717716004242393568550984032 : Int) * 3572840780027191396072449 * 1951008710294429801606613939602251170325977670634316992943408963202983212985 := rfl
  have hBridge23 : ((q11EdgeS002G015082E0LogY ^ 2) * q11EdgeS002G015082E0LogH2) = N3.frac (37939865539050312300164312556250173776098474727911663941750928591007395717716004242393568550984032) (6970643482328195252609833548509187981690821382385736822803505816753576911538392309200720407857550265) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (6970643482328195252609833548509187981690821382385736822803505816753576911538392309200720407857550265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (6970643482328195252609833548509187981690821382385736822803505816753576911538392309200720407857550265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 6970643482328195252609833548509187981690821382385736822803505816753576911538392309200720407857550265 + (37939865539050312300164312556250173776098474727911663941750928591007395717716004242393568550984032 : Int) * 3) * (6970643482328195252609833548509187981690821382385736822803505816753576911538392309200720407857550265 : Int) = (2361487692981782063170108828725979501006372268856490604876252867508866366230513440642633704503500787 : Int) * 3 * 6970643482328195252609833548509187981690821382385736822803505816753576911538392309200720407857550265 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS002G015082E0LogY ^ 2) * q11EdgeS002G015082E0LogH2)) = N3.frac (2361487692981782063170108828725979501006372268856490604876252867508866366230513440642633704503500787) (6970643482328195252609833548509187981690821382385736822803505816753576911538392309200720407857550265) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (6970643482328195252609833548509187981690821382385736822803505816753576911538392309200720407857550265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (6970643482328195252609833548509187981690821382385736822803505816753576911538392309200720407857550265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (2361487692981782063170108828725979501006372268856490604876252867508866366230513440642633704503500787 : Int) * 6970643482328195252609833548509187981690821382385736822803505816753576911538392309200720407857550265 = (2361487692981782063170108828725979501006372268856490604876252867508866366230513440642633704503500787 : Int) * 6970643482328195252609833548509187981690821382385736822803505816753576911538392309200720407857550265 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS002G015082E0LogY ^ 2) * q11EdgeS002G015082E0LogH2)) = q11EdgeS002G015082E0LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G015082E0LogY ^ 2) 1 4 q11EdgeS002G015082E0LogH2 q11EdgeS002G015082E0LogH1 q11EdgeS002G015082E0LogH2_exact hBridge32
theorem q11EdgeS002G015082E0LogH0_exact : hsum (q11EdgeS002G015082E0LogY ^ 2) 0 6 = q11EdgeS002G015082E0LogH0 := by
  have hBridge1 : q11EdgeS002G015082E0LogY = N3.frac (-308827292159) (1890195963393) := rfl
  have hInt2 : (1890195963393 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1890195963393 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3572840780027191396072449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-308827292159 : Int) * (-308827292159 : Int) * (3572840780027191396072449 : Int) = (95374296382260342881281 : Int) * 1890195963393 * 1890195963393 := rfl
  have hBridge6 : (q11EdgeS002G015082E0LogY * q11EdgeS002G015082E0LogY) = N3.frac (95374296382260342881281) (3572840780027191396072449) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G015082E0LogY ^ 2) = (q11EdgeS002G015082E0LogY * q11EdgeS002G015082E0LogY) := pow_two q11EdgeS002G015082E0LogY
  have hBridge8 : (q11EdgeS002G015082E0LogY ^ 2) = N3.frac (95374296382260342881281) (3572840780027191396072449) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G015082E0LogH0 = N3.frac (25130224523826431570464053744434638616316331431172527909488717413464022593343444056725263922625100626439212830448830430217132) (24904999296692926870134635839855964461038788357488272244719235822097483004337761715086780366718564234196425853674391599148985) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G015082E0LogH1 = N3.frac (2361487692981782063170108828725979501006372268856490604876252867508866366230513440642633704503500787) (6970643482328195252609833548509187981690821382385736822803505816753576911538392309200720407857550265) := rfl
  have hInt19 : (3572840780027191396072449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (6970643482328195252609833548509187981690821382385736822803505816753576911538392309200720407857550265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (24904999296692926870134635839855964461038788357488272244719235822097483004337761715086780366718564234196425853674391599148985 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (95374296382260342881281 : Int) * (2361487692981782063170108828725979501006372268856490604876252867508866366230513440642633704503500787 : Int) * (24904999296692926870134635839855964461038788357488272244719235822097483004337761715086780366718564234196425853674391599148985 : Int) = (225225227133504700329417904578674155277543073684255664769481591366539589005682341638483555906536392242786976774438831068147 : Int) * 3572840780027191396072449 * 6970643482328195252609833548509187981690821382385736822803505816753576911538392309200720407857550265 := rfl
  have hBridge23 : ((q11EdgeS002G015082E0LogY ^ 2) * q11EdgeS002G015082E0LogH1) = N3.frac (225225227133504700329417904578674155277543073684255664769481591366539589005682341638483555906536392242786976774438831068147) (24904999296692926870134635839855964461038788357488272244719235822097483004337761715086780366718564234196425853674391599148985) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (24904999296692926870134635839855964461038788357488272244719235822097483004337761715086780366718564234196425853674391599148985 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (24904999296692926870134635839855964461038788357488272244719235822097483004337761715086780366718564234196425853674391599148985 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 24904999296692926870134635839855964461038788357488272244719235822097483004337761715086780366718564234196425853674391599148985 + (225225227133504700329417904578674155277543073684255664769481591366539589005682341638483555906536392242786976774438831068147 : Int) * 1) * (24904999296692926870134635839855964461038788357488272244719235822097483004337761715086780366718564234196425853674391599148985 : Int) = (25130224523826431570464053744434638616316331431172527909488717413464022593343444056725263922625100626439212830448830430217132 : Int) * 1 * 24904999296692926870134635839855964461038788357488272244719235822097483004337761715086780366718564234196425853674391599148985 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS002G015082E0LogY ^ 2) * q11EdgeS002G015082E0LogH1)) = N3.frac (25130224523826431570464053744434638616316331431172527909488717413464022593343444056725263922625100626439212830448830430217132) (24904999296692926870134635839855964461038788357488272244719235822097483004337761715086780366718564234196425853674391599148985) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (24904999296692926870134635839855964461038788357488272244719235822097483004337761715086780366718564234196425853674391599148985 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (24904999296692926870134635839855964461038788357488272244719235822097483004337761715086780366718564234196425853674391599148985 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (25130224523826431570464053744434638616316331431172527909488717413464022593343444056725263922625100626439212830448830430217132 : Int) * 24904999296692926870134635839855964461038788357488272244719235822097483004337761715086780366718564234196425853674391599148985 = (25130224523826431570464053744434638616316331431172527909488717413464022593343444056725263922625100626439212830448830430217132 : Int) * 24904999296692926870134635839855964461038788357488272244719235822097483004337761715086780366718564234196425853674391599148985 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS002G015082E0LogY ^ 2) * q11EdgeS002G015082E0LogH1)) = q11EdgeS002G015082E0LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G015082E0LogY ^ 2) 0 5 q11EdgeS002G015082E0LogH1 q11EdgeS002G015082E0LogH0 q11EdgeS002G015082E0LogH1_exact hBridge32
theorem q11EdgeS002G015082E0LogP0_exact : (q11EdgeS002G015082E0LogY ^ 2) ^ (0 : Nat) = q11EdgeS002G015082E0LogP0 := by
  have hBridge1 : q11EdgeS002G015082E0LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS002G015082E0LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS002G015082E0LogP1_exact : (q11EdgeS002G015082E0LogY ^ 2) ^ (1 : Nat) = q11EdgeS002G015082E0LogP1 := by
  have hBridge1 : q11EdgeS002G015082E0LogP1 = N3.frac (95374296382260342881281) (3572840780027191396072449) := rfl
  have hBridge2 : q11EdgeS002G015082E0LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS002G015082E0LogY = N3.frac (-308827292159) (1890195963393) := rfl
  have hInt4 : (1890195963393 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1890195963393 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3572840780027191396072449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-308827292159 : Int) * (-308827292159 : Int) * (3572840780027191396072449 : Int) = (95374296382260342881281 : Int) * 1890195963393 * 1890195963393 := rfl
  have hBridge8 : (q11EdgeS002G015082E0LogY * q11EdgeS002G015082E0LogY) = N3.frac (95374296382260342881281) (3572840780027191396072449) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G015082E0LogY ^ 2) = (q11EdgeS002G015082E0LogY * q11EdgeS002G015082E0LogY) := pow_two q11EdgeS002G015082E0LogY
  have hBridge10 : (q11EdgeS002G015082E0LogY ^ 2) = N3.frac (95374296382260342881281) (3572840780027191396072449) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3572840780027191396072449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (3572840780027191396072449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (95374296382260342881281 : Int) * (3572840780027191396072449 : Int) = (95374296382260342881281 : Int) * 1 * 3572840780027191396072449 := rfl
  have hBridge15 : (q11EdgeS002G015082E0LogP0 * (q11EdgeS002G015082E0LogY ^ 2)) = N3.frac (95374296382260342881281) (3572840780027191396072449) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (3572840780027191396072449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (3572840780027191396072449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (95374296382260342881281 : Int) * 3572840780027191396072449 = (95374296382260342881281 : Int) * 3572840780027191396072449 := rfl
  have hBridge19 : (q11EdgeS002G015082E0LogP0 * (q11EdgeS002G015082E0LogY ^ 2)) = q11EdgeS002G015082E0LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G015082E0LogY ^ 2) 0 q11EdgeS002G015082E0LogP0 q11EdgeS002G015082E0LogP1 q11EdgeS002G015082E0LogP0_exact hBridge19
theorem q11EdgeS002G015082E0LogP2_exact : (q11EdgeS002G015082E0LogY ^ 2) ^ (2 : Nat) = q11EdgeS002G015082E0LogP2 := by
  have hBridge1 : q11EdgeS002G015082E0LogP2 = N3.frac (9096256410411238328164543646066517692860200961) (12765191239425309457506294615360808794902856857601) := rfl
  have hBridge2 : q11EdgeS002G015082E0LogP1 = N3.frac (95374296382260342881281) (3572840780027191396072449) := rfl
  have hBridge3 : q11EdgeS002G015082E0LogY = N3.frac (-308827292159) (1890195963393) := rfl
  have hInt4 : (1890195963393 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1890195963393 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3572840780027191396072449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-308827292159 : Int) * (-308827292159 : Int) * (3572840780027191396072449 : Int) = (95374296382260342881281 : Int) * 1890195963393 * 1890195963393 := rfl
  have hBridge8 : (q11EdgeS002G015082E0LogY * q11EdgeS002G015082E0LogY) = N3.frac (95374296382260342881281) (3572840780027191396072449) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G015082E0LogY ^ 2) = (q11EdgeS002G015082E0LogY * q11EdgeS002G015082E0LogY) := pow_two q11EdgeS002G015082E0LogY
  have hBridge10 : (q11EdgeS002G015082E0LogY ^ 2) = N3.frac (95374296382260342881281) (3572840780027191396072449) := hBridge9.trans hBridge8
  have hInt11 : (3572840780027191396072449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3572840780027191396072449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (12765191239425309457506294615360808794902856857601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (95374296382260342881281 : Int) * (95374296382260342881281 : Int) * (12765191239425309457506294615360808794902856857601 : Int) = (9096256410411238328164543646066517692860200961 : Int) * 3572840780027191396072449 * 3572840780027191396072449 := rfl
  have hBridge15 : (q11EdgeS002G015082E0LogP1 * (q11EdgeS002G015082E0LogY ^ 2)) = N3.frac (9096256410411238328164543646066517692860200961) (12765191239425309457506294615360808794902856857601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (12765191239425309457506294615360808794902856857601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (12765191239425309457506294615360808794902856857601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (9096256410411238328164543646066517692860200961 : Int) * 12765191239425309457506294615360808794902856857601 = (9096256410411238328164543646066517692860200961 : Int) * 12765191239425309457506294615360808794902856857601 := rfl
  have hBridge19 : (q11EdgeS002G015082E0LogP1 * (q11EdgeS002G015082E0LogY ^ 2)) = q11EdgeS002G015082E0LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G015082E0LogY ^ 2) 1 q11EdgeS002G015082E0LogP1 q11EdgeS002G015082E0LogP2 q11EdgeS002G015082E0LogP1_exact hBridge19
theorem q11EdgeS002G015082E0LogP3_exact : (q11EdgeS002G015082E0LogY ^ 2) ^ (3 : Nat) = q11EdgeS002G015082E0LogP3 := by
  have hBridge1 : q11EdgeS002G015082E0LogP3 = N3.frac (867549054855597020416760591996180505630577090044836612422119425111041) (45607995825064592764829936250442235150477400092750267367508261477472334849) := rfl
  have hBridge2 : q11EdgeS002G015082E0LogP2 = N3.frac (9096256410411238328164543646066517692860200961) (12765191239425309457506294615360808794902856857601) := rfl
  have hBridge3 : q11EdgeS002G015082E0LogY = N3.frac (-308827292159) (1890195963393) := rfl
  have hInt4 : (1890195963393 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1890195963393 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3572840780027191396072449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-308827292159 : Int) * (-308827292159 : Int) * (3572840780027191396072449 : Int) = (95374296382260342881281 : Int) * 1890195963393 * 1890195963393 := rfl
  have hBridge8 : (q11EdgeS002G015082E0LogY * q11EdgeS002G015082E0LogY) = N3.frac (95374296382260342881281) (3572840780027191396072449) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G015082E0LogY ^ 2) = (q11EdgeS002G015082E0LogY * q11EdgeS002G015082E0LogY) := pow_two q11EdgeS002G015082E0LogY
  have hBridge10 : (q11EdgeS002G015082E0LogY ^ 2) = N3.frac (95374296382260342881281) (3572840780027191396072449) := hBridge9.trans hBridge8
  have hInt11 : (12765191239425309457506294615360808794902856857601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3572840780027191396072449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (45607995825064592764829936250442235150477400092750267367508261477472334849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9096256410411238328164543646066517692860200961 : Int) * (95374296382260342881281 : Int) * (45607995825064592764829936250442235150477400092750267367508261477472334849 : Int) = (867549054855597020416760591996180505630577090044836612422119425111041 : Int) * 12765191239425309457506294615360808794902856857601 * 3572840780027191396072449 := rfl
  have hBridge15 : (q11EdgeS002G015082E0LogP2 * (q11EdgeS002G015082E0LogY ^ 2)) = N3.frac (867549054855597020416760591996180505630577090044836612422119425111041) (45607995825064592764829936250442235150477400092750267367508261477472334849) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (45607995825064592764829936250442235150477400092750267367508261477472334849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (45607995825064592764829936250442235150477400092750267367508261477472334849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (867549054855597020416760591996180505630577090044836612422119425111041 : Int) * 45607995825064592764829936250442235150477400092750267367508261477472334849 = (867549054855597020416760591996180505630577090044836612422119425111041 : Int) * 45607995825064592764829936250442235150477400092750267367508261477472334849 := rfl
  have hBridge19 : (q11EdgeS002G015082E0LogP2 * (q11EdgeS002G015082E0LogY ^ 2)) = q11EdgeS002G015082E0LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G015082E0LogY ^ 2) 2 q11EdgeS002G015082E0LogP2 q11EdgeS002G015082E0LogP3 q11EdgeS002G015082E0LogP2_exact hBridge19
theorem q11EdgeS002G015082E0LogP4_exact : (q11EdgeS002G015082E0LogY ^ 2) ^ (4 : Nat) = q11EdgeS002G015082E0LogP4 := by
  have hBridge1 : q11EdgeS002G015082E0LogP4 = N3.frac (82741880683947546657377944313066234591925940087818176625309142288294731641903749717305323521) (162950107379100668242827277757357641130434785562263977675926110002031668061936443591705152391475201) := rfl
  have hBridge2 : q11EdgeS002G015082E0LogP3 = N3.frac (867549054855597020416760591996180505630577090044836612422119425111041) (45607995825064592764829936250442235150477400092750267367508261477472334849) := rfl
  have hBridge3 : q11EdgeS002G015082E0LogY = N3.frac (-308827292159) (1890195963393) := rfl
  have hInt4 : (1890195963393 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1890195963393 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3572840780027191396072449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-308827292159 : Int) * (-308827292159 : Int) * (3572840780027191396072449 : Int) = (95374296382260342881281 : Int) * 1890195963393 * 1890195963393 := rfl
  have hBridge8 : (q11EdgeS002G015082E0LogY * q11EdgeS002G015082E0LogY) = N3.frac (95374296382260342881281) (3572840780027191396072449) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G015082E0LogY ^ 2) = (q11EdgeS002G015082E0LogY * q11EdgeS002G015082E0LogY) := pow_two q11EdgeS002G015082E0LogY
  have hBridge10 : (q11EdgeS002G015082E0LogY ^ 2) = N3.frac (95374296382260342881281) (3572840780027191396072449) := hBridge9.trans hBridge8
  have hInt11 : (45607995825064592764829936250442235150477400092750267367508261477472334849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3572840780027191396072449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (162950107379100668242827277757357641130434785562263977675926110002031668061936443591705152391475201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (867549054855597020416760591996180505630577090044836612422119425111041 : Int) * (95374296382260342881281 : Int) * (162950107379100668242827277757357641130434785562263977675926110002031668061936443591705152391475201 : Int) = (82741880683947546657377944313066234591925940087818176625309142288294731641903749717305323521 : Int) * 45607995825064592764829936250442235150477400092750267367508261477472334849 * 3572840780027191396072449 := rfl
  have hBridge15 : (q11EdgeS002G015082E0LogP3 * (q11EdgeS002G015082E0LogY ^ 2)) = N3.frac (82741880683947546657377944313066234591925940087818176625309142288294731641903749717305323521) (162950107379100668242827277757357641130434785562263977675926110002031668061936443591705152391475201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (162950107379100668242827277757357641130434785562263977675926110002031668061936443591705152391475201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (162950107379100668242827277757357641130434785562263977675926110002031668061936443591705152391475201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (82741880683947546657377944313066234591925940087818176625309142288294731641903749717305323521 : Int) * 162950107379100668242827277757357641130434785562263977675926110002031668061936443591705152391475201 = (82741880683947546657377944313066234591925940087818176625309142288294731641903749717305323521 : Int) * 162950107379100668242827277757357641130434785562263977675926110002031668061936443591705152391475201 := rfl
  have hBridge19 : (q11EdgeS002G015082E0LogP3 * (q11EdgeS002G015082E0LogY ^ 2)) = q11EdgeS002G015082E0LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G015082E0LogY ^ 2) 3 q11EdgeS002G015082E0LogP3 q11EdgeS002G015082E0LogP4 q11EdgeS002G015082E0LogP3_exact hBridge19
theorem q11EdgeS002G015082E0LogP5_exact : (q11EdgeS002G015082E0LogY ^ 2) ^ (5 : Nat) = q11EdgeS002G015082E0LogP5 := by
  have hBridge1 : q11EdgeS002G015082E0LogP5 = N3.frac (7891448651576435444262405091126123407706129865939001355690485865249508172234767168251212541995730958174656999910401) (582194788753860628133017461191438130258049597967258312214215902334746355945558066066963696884330073007189175800180582837249) := rfl
  have hBridge2 : q11EdgeS002G015082E0LogP4 = N3.frac (82741880683947546657377944313066234591925940087818176625309142288294731641903749717305323521) (162950107379100668242827277757357641130434785562263977675926110002031668061936443591705152391475201) := rfl
  have hBridge3 : q11EdgeS002G015082E0LogY = N3.frac (-308827292159) (1890195963393) := rfl
  have hInt4 : (1890195963393 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1890195963393 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3572840780027191396072449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-308827292159 : Int) * (-308827292159 : Int) * (3572840780027191396072449 : Int) = (95374296382260342881281 : Int) * 1890195963393 * 1890195963393 := rfl
  have hBridge8 : (q11EdgeS002G015082E0LogY * q11EdgeS002G015082E0LogY) = N3.frac (95374296382260342881281) (3572840780027191396072449) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G015082E0LogY ^ 2) = (q11EdgeS002G015082E0LogY * q11EdgeS002G015082E0LogY) := pow_two q11EdgeS002G015082E0LogY
  have hBridge10 : (q11EdgeS002G015082E0LogY ^ 2) = N3.frac (95374296382260342881281) (3572840780027191396072449) := hBridge9.trans hBridge8
  have hInt11 : (162950107379100668242827277757357641130434785562263977675926110002031668061936443591705152391475201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3572840780027191396072449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (582194788753860628133017461191438130258049597967258312214215902334746355945558066066963696884330073007189175800180582837249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (82741880683947546657377944313066234591925940087818176625309142288294731641903749717305323521 : Int) * (95374296382260342881281 : Int) * (582194788753860628133017461191438130258049597967258312214215902334746355945558066066963696884330073007189175800180582837249 : Int) = (7891448651576435444262405091126123407706129865939001355690485865249508172234767168251212541995730958174656999910401 : Int) * 162950107379100668242827277757357641130434785562263977675926110002031668061936443591705152391475201 * 3572840780027191396072449 := rfl
  have hBridge15 : (q11EdgeS002G015082E0LogP4 * (q11EdgeS002G015082E0LogY ^ 2)) = N3.frac (7891448651576435444262405091126123407706129865939001355690485865249508172234767168251212541995730958174656999910401) (582194788753860628133017461191438130258049597967258312214215902334746355945558066066963696884330073007189175800180582837249) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (582194788753860628133017461191438130258049597967258312214215902334746355945558066066963696884330073007189175800180582837249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (582194788753860628133017461191438130258049597967258312214215902334746355945558066066963696884330073007189175800180582837249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (7891448651576435444262405091126123407706129865939001355690485865249508172234767168251212541995730958174656999910401 : Int) * 582194788753860628133017461191438130258049597967258312214215902334746355945558066066963696884330073007189175800180582837249 = (7891448651576435444262405091126123407706129865939001355690485865249508172234767168251212541995730958174656999910401 : Int) * 582194788753860628133017461191438130258049597967258312214215902334746355945558066066963696884330073007189175800180582837249 := rfl
  have hBridge19 : (q11EdgeS002G015082E0LogP4 * (q11EdgeS002G015082E0LogY ^ 2)) = q11EdgeS002G015082E0LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G015082E0LogY ^ 2) 4 q11EdgeS002G015082E0LogP4 q11EdgeS002G015082E0LogP5 q11EdgeS002G015082E0LogP4_exact hBridge19
theorem q11EdgeS002G015082E0LogP6_exact : (q11EdgeS002G015082E0LogY ^ 2) ^ (6 : Nat) = q11EdgeS002G015082E0LogP6 := by
  have hBridge1 : q11EdgeS002G015082E0LogP6 = N3.frac (752641362580839688067604936007571379850522830925178434158948327045420533013847648459081760900521168162887675242298413522259751155180103681) (2080089283179109323722382050915639605742691534935230312577956622710917270370174458934304769565214136548553958558894538910485505911205724155579852801) := rfl
  have hBridge2 : q11EdgeS002G015082E0LogP5 = N3.frac (7891448651576435444262405091126123407706129865939001355690485865249508172234767168251212541995730958174656999910401) (582194788753860628133017461191438130258049597967258312214215902334746355945558066066963696884330073007189175800180582837249) := rfl
  have hBridge3 : q11EdgeS002G015082E0LogY = N3.frac (-308827292159) (1890195963393) := rfl
  have hInt4 : (1890195963393 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1890195963393 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3572840780027191396072449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-308827292159 : Int) * (-308827292159 : Int) * (3572840780027191396072449 : Int) = (95374296382260342881281 : Int) * 1890195963393 * 1890195963393 := rfl
  have hBridge8 : (q11EdgeS002G015082E0LogY * q11EdgeS002G015082E0LogY) = N3.frac (95374296382260342881281) (3572840780027191396072449) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G015082E0LogY ^ 2) = (q11EdgeS002G015082E0LogY * q11EdgeS002G015082E0LogY) := pow_two q11EdgeS002G015082E0LogY
  have hBridge10 : (q11EdgeS002G015082E0LogY ^ 2) = N3.frac (95374296382260342881281) (3572840780027191396072449) := hBridge9.trans hBridge8
  have hInt11 : (582194788753860628133017461191438130258049597967258312214215902334746355945558066066963696884330073007189175800180582837249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3572840780027191396072449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2080089283179109323722382050915639605742691534935230312577956622710917270370174458934304769565214136548553958558894538910485505911205724155579852801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7891448651576435444262405091126123407706129865939001355690485865249508172234767168251212541995730958174656999910401 : Int) * (95374296382260342881281 : Int) * (2080089283179109323722382050915639605742691534935230312577956622710917270370174458934304769565214136548553958558894538910485505911205724155579852801 : Int) = (752641362580839688067604936007571379850522830925178434158948327045420533013847648459081760900521168162887675242298413522259751155180103681 : Int) * 582194788753860628133017461191438130258049597967258312214215902334746355945558066066963696884330073007189175800180582837249 * 3572840780027191396072449 := rfl
  have hBridge15 : (q11EdgeS002G015082E0LogP5 * (q11EdgeS002G015082E0LogY ^ 2)) = N3.frac (752641362580839688067604936007571379850522830925178434158948327045420533013847648459081760900521168162887675242298413522259751155180103681) (2080089283179109323722382050915639605742691534935230312577956622710917270370174458934304769565214136548553958558894538910485505911205724155579852801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (2080089283179109323722382050915639605742691534935230312577956622710917270370174458934304769565214136548553958558894538910485505911205724155579852801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2080089283179109323722382050915639605742691534935230312577956622710917270370174458934304769565214136548553958558894538910485505911205724155579852801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (752641362580839688067604936007571379850522830925178434158948327045420533013847648459081760900521168162887675242298413522259751155180103681 : Int) * 2080089283179109323722382050915639605742691534935230312577956622710917270370174458934304769565214136548553958558894538910485505911205724155579852801 = (752641362580839688067604936007571379850522830925178434158948327045420533013847648459081760900521168162887675242298413522259751155180103681 : Int) * 2080089283179109323722382050915639605742691534935230312577956622710917270370174458934304769565214136548553958558894538910485505911205724155579852801 := rfl
  have hBridge19 : (q11EdgeS002G015082E0LogP5 * (q11EdgeS002G015082E0LogY ^ 2)) = q11EdgeS002G015082E0LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G015082E0LogY ^ 2) 5 q11EdgeS002G015082E0LogP5 q11EdgeS002G015082E0LogP6 q11EdgeS002G015082E0LogP5_exact hBridge19
def q11EdgeS002G015082E0LogPositive : QI := ⟨((480959089373 : Rat) / 274877906944), ((961918178881 : Rat) / 549755813888)⟩
theorem q11EdgeS002G015082E0LogPositive_exact : logPos q11EdgeS002G015082E0LogArgument q11EdgeS002G015082E0LogK = q11EdgeS002G015082E0LogPositive := by
  refine q11LogPos082_exact q11EdgeS002G015082E0LogArgument q11EdgeS002G015082E0LogK q11EdgeS002G015082E0LogDown q11EdgeS002G015082E0LogUp q11EdgeS002G015082E0LogY q11EdgeS002G015082E0LogH0 q11EdgeS002G015082E0LogP6 q11EdgeS002G015082E0LogPositive
    q11EdgeS002G015082E0LogDown_exact q11EdgeS002G015082E0LogUp_exact q11EdgeS002G015082E0LogY_exact q11EdgeS002G015082E0LogH0_exact q11EdgeS002G015082E0LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G015082E0LogDown = N3.frac (790684335617) (1099511627776) := rfl
  have hBridge5 : q11EdgeS002G015082E0LogUp = N3.frac (395342167809) (549755813888) := rfl
  have hBridge6 : q11EdgeS002G015082E0LogY = N3.frac (-308827292159) (1890195963393) := rfl
  have hBridge7 : q11EdgeS002G015082E0LogH0 = N3.frac (25130224523826431570464053744434638616316331431172527909488717413464022593343444056725263922625100626439212830448830430217132) (24904999296692926870134635839855964461038788357488272244719235822097483004337761715086780366718564234196425853674391599148985) := rfl
  have hBridge8 : q11EdgeS002G015082E0LogP6 = N3.frac (752641362580839688067604936007571379850522830925178434158948327045420533013847648459081760900521168162887675242298413522259751155180103681) (2080089283179109323722382050915639605742691534935230312577956622710917270370174458934304769565214136548553958558894538910485505911205724155579852801) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt11 : (0 : Int) * 1099511627776 < (790684335617 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 790684335616 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS002G015082E0LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1890195963393 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1890195963392 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-308827292159 : Int) * 1 < (0 : Int) * 1890195963393 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 308827292158 rfl
  have hBridge16 : q11EdgeS002G015082E0LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS002G015082E0LogY) = N3.frac (308827292159) (1890195963393) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-308827292159) (1890195963393))
  have hInt18 : (1890195963393 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (24904999296692926870134635839855964461038788357488272244719235822097483004337761715086780366718564234196425853674391599148985 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (47075329138914474344183034190933770410790382572923976841306138611548308245344659503017728797868194356754666441683359077686561581013106105 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-308827292159 : Int) * (25130224523826431570464053744434638616316331431172527909488717413464022593343444056725263922625100626439212830448830430217132 : Int) * (47075329138914474344183034190933770410790382572923976841306138611548308245344659503017728797868194356754666441683359077686561581013106105 : Int) = (-7760899191041012039218123520939994060240707191257792876638253640962044505669852646333565250228924321388116700643002286372515885971067988 : Int) * 1890195963393 * 24904999296692926870134635839855964461038788357488272244719235822097483004337761715086780366718564234196425853674391599148985 := rfl
  have hBridge22 : (q11EdgeS002G015082E0LogY * q11EdgeS002G015082E0LogH0) = N3.frac (-7760899191041012039218123520939994060240707191257792876638253640962044505669852646333565250228924321388116700643002286372515885971067988) (47075329138914474344183034190933770410790382572923976841306138611548308245344659503017728797868194356754666441683359077686561581013106105) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (47075329138914474344183034190933770410790382572923976841306138611548308245344659503017728797868194356754666441683359077686561581013106105 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (47075329138914474344183034190933770410790382572923976841306138611548308245344659503017728797868194356754666441683359077686561581013106105 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-7760899191041012039218123520939994060240707191257792876638253640962044505669852646333565250228924321388116700643002286372515885971067988 : Int) * (47075329138914474344183034190933770410790382572923976841306138611548308245344659503017728797868194356754666441683359077686561581013106105 : Int) = (-15521798382082024078436247041879988120481414382515585753276507281924089011339705292667130500457848642776233401286004572745031771942135976 : Int) * 1 * 47075329138914474344183034190933770410790382572923976841306138611548308245344659503017728797868194356754666441683359077686561581013106105 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS002G015082E0LogY * q11EdgeS002G015082E0LogH0)) = N3.frac (-15521798382082024078436247041879988120481414382515585753276507281924089011339705292667130500457848642776233401286004572745031771942135976) (47075329138914474344183034190933770410790382572923976841306138611548308245344659503017728797868194356754666441683359077686561581013106105) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (1890195963393 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (2080089283179109323722382050915639605742691534935230312577956622710917270370174458934304769565214136548553958558894538910485505911205724155579852801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (3931776366562191337925096649607298582347593521145723576539627243880426893206073765138810720004994800573736601619273460904991675435194500084472471281727324513793 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (308827292159 : Int) * (752641362580839688067604936007571379850522830925178434158948327045420533013847648459081760900521168162887675242298413522259751155180103681 : Int) * (3931776366562191337925096649607298582347593521145723576539627243880426893206073765138810720004994800573736601619273460904991675435194500084472471281727324513793 : Int) = (232436193972700828602396655715800745561144180055029840555211680440640368212085032523387969130493433735604081383153603267501108419887443625756098337279 : Int) * 1890195963393 * 2080089283179109323722382050915639605742691534935230312577956622710917270370174458934304769565214136548553958558894538910485505911205724155579852801 := rfl
  have hBridge32 : ((-q11EdgeS002G015082E0LogY) * q11EdgeS002G015082E0LogP6) = N3.frac (232436193972700828602396655715800745561144180055029840555211680440640368212085032523387969130493433735604081383153603267501108419887443625756098337279) (3931776366562191337925096649607298582347593521145723576539627243880426893206073765138810720004994800573736601619273460904991675435194500084472471281727324513793) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (1890195963393 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1890195963393 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (3572840780027191396072449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-308827292159 : Int) * (-308827292159 : Int) * (3572840780027191396072449 : Int) = (95374296382260342881281 : Int) * 1890195963393 * 1890195963393 := rfl
  have hBridge37 : (q11EdgeS002G015082E0LogY * q11EdgeS002G015082E0LogY) = N3.frac (95374296382260342881281) (3572840780027191396072449) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS002G015082E0LogY ^ 2) = (q11EdgeS002G015082E0LogY * q11EdgeS002G015082E0LogY) := pow_two q11EdgeS002G015082E0LogY
  have hBridge39 : (q11EdgeS002G015082E0LogY ^ 2) = N3.frac (95374296382260342881281) (3572840780027191396072449) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (3572840780027191396072449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (3572840780027191396072449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 3572840780027191396072449 - (95374296382260342881281 : Int) * 1) * (3572840780027191396072449 : Int) = (3477466483644931053191168 : Int) * 1 * 3572840780027191396072449 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS002G015082E0LogY ^ 2)) = N3.frac (3477466483644931053191168) (3572840780027191396072449) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (3931776366562191337925096649607298582347593521145723576539627243880426893206073765138810720004994800573736601619273460904991675435194500084472471281727324513793 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (3572840780027191396072449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (3826820554764046997992384655519501142232131401000902062614703720609116368833830988496895918366281311580392057475482084807261015920145810773349131994175138430976 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (3477466483644931053191168 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (232436193972700828602396655715800745561144180055029840555211680440640368212085032523387969130493433735604081383153603267501108419887443625756098337279 : Int) * 3572840780027191396072449 * (3826820554764046997992384655519501142232131401000902062614703720609116368833830988496895918366281311580392057475482084807261015920145810773349131994175138430976 : Int) = (232436193972700828602396655715800745561144180055029840555211680440640368212085032523387969130493433735604081383153603267501108419887443625756098337279 : Int) * 3931776366562191337925096649607298582347593521145723576539627243880426893206073765138810720004994800573736601619273460904991675435194500084472471281727324513793 * (3477466483644931053191168 : Int) := rfl
  have hBridge50 : (((-q11EdgeS002G015082E0LogY) * q11EdgeS002G015082E0LogP6) / ((1 : Rat) - (q11EdgeS002G015082E0LogY ^ 2))) = N3.frac (232436193972700828602396655715800745561144180055029840555211680440640368212085032523387969130493433735604081383153603267501108419887443625756098337279) (3826820554764046997992384655519501142232131401000902062614703720609116368833830988496895918366281311580392057475482084807261015920145810773349131994175138430976) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (3826820554764046997992384655519501142232131401000902062614703720609116368833830988496895918366281311580392057475482084807261015920145810773349131994175138430976 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (1913410277382023498996192327759750571116065700500451031307351860304558184416915494248447959183140655790196028737741042403630507960072905386674565997087569215488 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (232436193972700828602396655715800745561144180055029840555211680440640368212085032523387969130493433735604081383153603267501108419887443625756098337279 : Int) * (1913410277382023498996192327759750571116065700500451031307351860304558184416915494248447959183140655790196028737741042403630507960072905386674565997087569215488 : Int) = (232436193972700828602396655715800745561144180055029840555211680440640368212085032523387969130493433735604081383153603267501108419887443625756098337279 : Int) * 1 * 3826820554764046997992384655519501142232131401000902062614703720609116368833830988496895918366281311580392057475482084807261015920145810773349131994175138430976 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS002G015082E0LogY) * q11EdgeS002G015082E0LogP6) / ((1 : Rat) - (q11EdgeS002G015082E0LogY ^ 2)))) = N3.frac (232436193972700828602396655715800745561144180055029840555211680440640368212085032523387969130493433735604081383153603267501108419887443625756098337279) (1913410277382023498996192327759750571116065700500451031307351860304558184416915494248447959183140655790196028737741042403630507960072905386674565997087569215488) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge61 : (q11EdgeS002G015082E0LogK : Rat) = (3 : Rat) := by simp only [q11EdgeS002G015082E0LogK, Int.cast_ofNat]
  have hBridge62 : (q11EdgeS002G015082E0LogK : Rat) = N3.frac (3) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (3 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS002G015082E0LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((395342167809 : Int) * 1099511627776 - (790684335617 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := rfl
  have hBridge71 : (q11EdgeS002G015082E0LogUp - q11EdgeS002G015082E0LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (790684335617 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (790684335617 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 1099511627776 * (790684335617 : Int) = (1 : Int) * 1099511627776 * (790684335617 : Int) := rfl
  have hBridge77 : ((q11EdgeS002G015082E0LogUp - q11EdgeS002G015082E0LogDown) / q11EdgeS002G015082E0LogDown) = N3.frac (1) (790684335617) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (47075329138914474344183034190933770410790382572923976841306138611548308245344659503017728797868194356754666441683359077686561581013106105 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (1913410277382023498996192327759750571116065700500451031307351860304558184416915494248447959183140655790196028737741042403630507960072905386674565997087569215488 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (66969359708370822464866731471591269989062299517515786095757315110659536454592042298695678571409922952656861005820936484127067778602551688533609809898064922542080 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-15521798382082024078436247041879988120481414382515585753276507281924089011339705292667130500457848642776233401286004572745031771942135976 : Int) * 1913410277382023498996192327759750571116065700500451031307351860304558184416915494248447959183140655790196028737741042403630507960072905386674565997087569215488 - (232436193972700828602396655715800745561144180055029840555211680440640368212085032523387969130493433735604081383153603267501108419887443625756098337279 : Int) * 47075329138914474344183034190933770410790382572923976841306138611548308245344659503017728797868194356754666441683359077686561581013106105) * (66969359708370822464866731471591269989062299517515786095757315110659536454592042298695678571409922952656861005820936484127067778602551688533609809898064922542080 : Int) = (-22081309224328867080310131488968333039632081816037044632023047434832884335157158076836978494192494064463093421424367281602051698743116127330288266294439478365661 : Int) * 47075329138914474344183034190933770410790382572923976841306138611548308245344659503017728797868194356754666441683359077686561581013106105 * 1913410277382023498996192327759750571116065700500451031307351860304558184416915494248447959183140655790196028737741042403630507960072905386674565997087569215488 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS002G015082E0LogY * q11EdgeS002G015082E0LogH0)) - ((2 : Rat) * (((-q11EdgeS002G015082E0LogY) * q11EdgeS002G015082E0LogP6) / ((1 : Rat) - (q11EdgeS002G015082E0LogY ^ 2))))) = N3.frac (-22081309224328867080310131488968333039632081816037044632023047434832884335157158076836978494192494064463093421424367281602051698743116127330288266294439478365661) (66969359708370822464866731471591269989062299517515786095757315110659536454592042298695678571409922952656861005820936484127067778602551688533609809898064922542080) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (3 : Int) * (693147180559945309417 : Int) * (1000000000000000000000 : Int) = (2079441541679835928251 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS002G015082E0LogK : Rat) * L2.lo) = N3.frac (2079441541679835928251) (1000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (66969359708370822464866731471591269989062299517515786095757315110659536454592042298695678571409922952656861005820936484127067778602551688533609809898064922542080 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (6386695834004480597006486079367758749872426940681055650306445609155610700091556768292968613759033484712301350195020340359408166752104920247422200193220608000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-22081309224328867080310131488968333039632081816037044632023047434832884335157158076836978494192494064463093421424367281602051698743116127330288266294439478365661 : Int) * 1000000000000000000000 + (2079441541679835928251 : Int) * 66969359708370822464866731471591269989062299517515786095757315110659536454592042298695678571409922952656861005820936484127067778602551688533609809898064922542080) * (6386695834004480597006486079367758749872426940681055650306445609155610700091556768292968613759033484712301350195020340359408166752104920247422200193220608000000000000000000000 : Int) = (11174922883315777149885669680335770928723171778369108687240967877850980869999325717690744422152754508119368956860980861624757960470414946852421915995041251679151352582010018483 : Int) * 66969359708370822464866731471591269989062299517515786095757315110659536454592042298695678571409922952656861005820936484127067778602551688533609809898064922542080 * 1000000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS002G015082E0LogY * q11EdgeS002G015082E0LogH0)) - ((2 : Rat) * (((-q11EdgeS002G015082E0LogY) * q11EdgeS002G015082E0LogP6) / ((1 : Rat) - (q11EdgeS002G015082E0LogY ^ 2))))) + ((q11EdgeS002G015082E0LogK : Rat) * L2.lo)) = N3.frac (11174922883315777149885669680335770928723171778369108687240967877850980869999325717690744422152754508119368956860980861624757960470414946852421915995041251679151352582010018483) (6386695834004480597006486079367758749872426940681055650306445609155610700091556768292968613759033484712301350195020340359408166752104920247422200193220608000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (47075329138914474344183034190933770410790382572923976841306138611548308245344659503017728797868194356754666441683359077686561581013106105 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (1913410277382023498996192327759750571116065700500451031307351860304558184416915494248447959183140655790196028737741042403630507960072905386674565997087569215488 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (66969359708370822464866731471591269989062299517515786095757315110659536454592042298695678571409922952656861005820936484127067778602551688533609809898064922542080 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-15521798382082024078436247041879988120481414382515585753276507281924089011339705292667130500457848642776233401286004572745031771942135976 : Int) * 1913410277382023498996192327759750571116065700500451031307351860304558184416915494248447959183140655790196028737741042403630507960072905386674565997087569215488 + (232436193972700828602396655715800745561144180055029840555211680440640368212085032523387969130493433735604081383153603267501108419887443625756098337279 : Int) * 47075329138914474344183034190933770410790382572923976841306138611548308245344659503017728797868194356754666441683359077686561581013106105) * (66969359708370822464866731471591269989062299517515786095757315110659536454592042298695678571409922952656861005820936484127067778602551688533609809898064922542080 : Int) = (-22081309208058333502221073486800567139526029626756952028170958595968066704312332301991026217555336225328553059932081584781299470018038537938167212491512594756131 : Int) * 47075329138914474344183034190933770410790382572923976841306138611548308245344659503017728797868194356754666441683359077686561581013106105 * 1913410277382023498996192327759750571116065700500451031307351860304558184416915494248447959183140655790196028737741042403630507960072905386674565997087569215488 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS002G015082E0LogY * q11EdgeS002G015082E0LogH0)) + ((2 : Rat) * (((-q11EdgeS002G015082E0LogY) * q11EdgeS002G015082E0LogP6) / ((1 : Rat) - (q11EdgeS002G015082E0LogY ^ 2))))) = N3.frac (-22081309208058333502221073486800567139526029626756952028170958595968066704312332301991026217555336225328553059932081584781299470018038537938167212491512594756131) (66969359708370822464866731471591269989062299517515786095757315110659536454592042298695678571409922952656861005820936484127067778602551688533609809898064922542080) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (66969359708370822464866731471591269989062299517515786095757315110659536454592042298695678571409922952656861005820936484127067778602551688533609809898064922542080 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (790684335617 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (66969359708370822464866731471591269989062299517515786095757315110659536454592042298695678571409922952656861005820936484127067778602551688533609809898064922542080 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-22081309208058333502221073486800567139526029626756952028170958595968066704312332301991026217555336225328553059932081584781299470018038537938167212491512594756131 : Int) * 790684335617 + (1 : Int) * 66969359708370822464866731471591269989062299517515786095757315110659536454592042298695678571409922952656861005820936484127067778602551688533609809898064922542080) * (66969359708370822464866731471591269989062299517515786095757315110659536454592042298695678571409922952656861005820936484127067778602551688533609809898064922542080 : Int) = (-22081309207973635530234424511708497920980319394434771159145988991748765876368964832072029639282826514133539399840619885683151701426455280433014183491824380473891 : Int) * 66969359708370822464866731471591269989062299517515786095757315110659536454592042298695678571409922952656861005820936484127067778602551688533609809898064922542080 * 790684335617 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS002G015082E0LogY * q11EdgeS002G015082E0LogH0)) + ((2 : Rat) * (((-q11EdgeS002G015082E0LogY) * q11EdgeS002G015082E0LogP6) / ((1 : Rat) - (q11EdgeS002G015082E0LogY ^ 2))))) + ((q11EdgeS002G015082E0LogUp - q11EdgeS002G015082E0LogDown) / q11EdgeS002G015082E0LogDown)) = N3.frac (-22081309207973635530234424511708497920980319394434771159145988991748765876368964832072029639282826514133539399840619885683151701426455280433014183491824380473891) (66969359708370822464866731471591269989062299517515786095757315110659536454592042298695678571409922952656861005820936484127067778602551688533609809898064922542080) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (3 : Int) * (693147180559945309418 : Int) * (500000000000000000000 : Int) = (1039720770839917964127 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS002G015082E0LogK : Rat) * L2.hi) = N3.frac (1039720770839917964127) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (66969359708370822464866731471591269989062299517515786095757315110659536454592042298695678571409922952656861005820936484127067778602551688533609809898064922542080 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (6386695834004480597006486079367758749872426940681055650306445609155610700091556768292968613759033484712301350195020340359408166752104920247422200193220608000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-22081309207973635530234424511708497920980319394434771159145988991748765876368964832072029639282826514133539399840619885683151701426455280433014183491824380473891 : Int) * 500000000000000000000 + (1039720770839917964127 : Int) * 66969359708370822464866731471591269989062299517515786095757315110659536454592042298695678571409922952656861005820936484127067778602551688533609809898064922542080) * (6386695834004480597006486079367758749872426940681055650306445609155610700091556768292968613759033484712301350195020340359408166752104920247422200193220608000000000000000000000 : Int) = (11174922884875533576723268009535080047570671875264044989697274844788681696365317805064184922819701269939746407546289047657708417121542157121363345718630457703070537212374836557 : Int) * 66969359708370822464866731471591269989062299517515786095757315110659536454592042298695678571409922952656861005820936484127067778602551688533609809898064922542080 * 500000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS002G015082E0LogY * q11EdgeS002G015082E0LogH0)) + ((2 : Rat) * (((-q11EdgeS002G015082E0LogY) * q11EdgeS002G015082E0LogP6) / ((1 : Rat) - (q11EdgeS002G015082E0LogY ^ 2))))) + ((q11EdgeS002G015082E0LogUp - q11EdgeS002G015082E0LogDown) / q11EdgeS002G015082E0LogDown)) + ((q11EdgeS002G015082E0LogK : Rat) * L2.hi)) = N3.frac (11174922884875533576723268009535080047570671875264044989697274844788681696365317805064184922819701269939746407546289047657708417121542157121363345718630457703070537212374836557) (6386695834004480597006486079367758749872426940681055650306445609155610700091556768292968613759033484712301350195020340359408166752104920247422200193220608000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (6386695834004480597006486079367758749872426940681055650306445609155610700091556768292968613759033484712301350195020340359408166752104920247422200193220608000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (1923836357492 : Int) * 6386695834004480597006486079367758749872426940681055650306445609155610700091556768292968613759033484712301350195020340359408166752104920247422200193220608000000000000000000000 ≤ (11174922883315777149885669680335770928723171778369108687240967877850980869999325717690744422152754508119368956860980861624757960470414946852421915995041251679151352582010018483 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5290422540910864492560064421892510078552143247681439442313138052274659864086062760708010305076073148318755071126751561592931011255063481262584290902601823717935956183176183808 rfl
  have hInt115 : (11174922883315777149885669680335770928723171778369108687240967877850980869999325717690744422152754508119368956860980861624757960470414946852421915995041251679151352582010018483 : Int) * 1099511627776 < ((1923836357492 : Int)+1) * 6386695834004480597006486079367758749872426940681055650306445609155610700091556768292968613759033484712301350195020340359408166752104920247422200193220608000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1096273293093616104446421657475248671320283692999616207993307556880950836005494007584958308682960336393546279068268778766477155497041438984837909290618784282064043816823816191 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS002G015082E0LogY * q11EdgeS002G015082E0LogH0)) - ((2 : Rat) * (((-q11EdgeS002G015082E0LogY) * q11EdgeS002G015082E0LogP6) / ((1 : Rat) - (q11EdgeS002G015082E0LogY ^ 2))))) + ((q11EdgeS002G015082E0LogK : Rat) * L2.lo))) = N3.frac (1923836357492) 1099511627776 := root129_rdn_cert (1923836357492 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (6386695834004480597006486079367758749872426940681055650306445609155610700091556768292968613759033484712301350195020340359408166752104920247422200193220608000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((1923836357762 : Int)-1) * 6386695834004480597006486079367758749872426940681055650306445609155610700091556768292968613759033484712301350195020340359408166752104920247422200193220608000000000000000000000 < (11174922884875533576723268009535080047570671875264044989697274844788681696365317805064184922819701269939746407546289047657708417121542157121363345718630457703070537212374836557 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2239570999990774834205589070580479008138433370046209845080118769987680256564873367698500932951445490438062221973464569355538862988454066494290099429065755725037953449021407231 rfl
  have hInt119 : (11174922884875533576723268009535080047570671875264044989697274844788681696365317805064184922819701269939746407546289047657708417121542157121363345718630457703070537212374836557 : Int) * 1099511627776 ≤ (1923836357762 : Int) * 6386695834004480597006486079367758749872426940681055650306445609155610700091556768292968613759033484712301350195020340359408166752104920247422200193220608000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4147124834013705762800897008787279741733993570634845805226326839167930443526683400594467680807587994274239128221555771003869303763650853753132100764154852274962046550978592768 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS002G015082E0LogY * q11EdgeS002G015082E0LogH0)) + ((2 : Rat) * (((-q11EdgeS002G015082E0LogY) * q11EdgeS002G015082E0LogP6) / ((1 : Rat) - (q11EdgeS002G015082E0LogY ^ 2))))) + ((q11EdgeS002G015082E0LogUp - q11EdgeS002G015082E0LogDown) / q11EdgeS002G015082E0LogDown)) + ((q11EdgeS002G015082E0LogK : Rat) * L2.hi))) = N3.frac (1923836357762) 1099511627776 := root129_rup_cert (1923836357762 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS002G015082E0LogPositive.lo = N3.frac (480959089373) (274877906944) := rfl
  have hBridge122 : q11EdgeS002G015082E0LogPositive.hi = N3.frac (961918178881) (549755813888) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (1923836357492 : Int) * 274877906944 = (480959089373 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS002G015082E0LogY * q11EdgeS002G015082E0LogH0)) - ((2 : Rat) * (((-q11EdgeS002G015082E0LogY) * q11EdgeS002G015082E0LogP6) / ((1 : Rat) - (q11EdgeS002G015082E0LogY ^ 2))))) + ((q11EdgeS002G015082E0LogK : Rat) * L2.lo))) = q11EdgeS002G015082E0LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (1923836357762 : Int) * 549755813888 = (961918178881 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS002G015082E0LogY * q11EdgeS002G015082E0LogH0)) + ((2 : Rat) * (((-q11EdgeS002G015082E0LogY) * q11EdgeS002G015082E0LogP6) / ((1 : Rat) - (q11EdgeS002G015082E0LogY ^ 2))))) + ((q11EdgeS002G015082E0LogUp - q11EdgeS002G015082E0LogDown) / q11EdgeS002G015082E0LogDown)) + ((q11EdgeS002G015082E0LogK : Rat) * L2.hi))) = q11EdgeS002G015082E0LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS002G015082E0LogValue : QI := ⟨((480959089373 : Rat) / 274877906944), ((961918178881 : Rat) / 549755813888)⟩
theorem q11EdgeS002G015082E0LogValue_exact : logI q11EdgeS002G015082E0LogArgument = q11EdgeS002G015082E0LogValue := by
  refine q11LogI082_exact q11EdgeS002G015082E0LogArgument q11EdgeS002G015082E0LogK q11EdgeS002G015082E0LogPositive q11EdgeS002G015082E0LogValue q11EdgeS002G015082E0LogK_exact q11EdgeS002G015082E0LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G015082E0LogArgument = N3.frac (145377647901379076736093856723020848724021041) (25269947671577546949142941369822426025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (25269947671577546949142941369822426025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 25269947671577546949142941369822426024999999 rfl
  have hInt7 : (0 : Int) * 25269947671577546949142941369822426025000000 < (145377647901379076736093856723020848724021041 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 145377647901379076736093856723020848724021040 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS002G015082E0LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS002G015082E0LogPositive.lo = N3.frac (480959089373) (274877906944) := rfl
  have hBridge10 : q11EdgeS002G015082E0LogPositive.hi = N3.frac (961918178881) (549755813888) := rfl
  have hBridge11 : q11EdgeS002G015082E0LogValue.lo = N3.frac (480959089373) (274877906944) := rfl
  have hBridge12 : q11EdgeS002G015082E0LogValue.hi = N3.frac (961918178881) (549755813888) := rfl
  have hInt13 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (480959089373 : Int) * 274877906944 = (480959089373 : Int) * 274877906944 := rfl
  have hBridge16 : q11EdgeS002G015082E0LogPositive.lo = q11EdgeS002G015082E0LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (961918178881 : Int) * 549755813888 = (961918178881 : Int) * 549755813888 := rfl
  have hBridge20 : q11EdgeS002G015082E0LogPositive.hi = q11EdgeS002G015082E0LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS002G015082E0AtanMagnitude : Rat := ((12027956272611515351929 : Rat) / 840187958450000000000)
def q11EdgeS002G015082E0AtanReduced : Rat := ((840187958450000000000 : Rat) / 12027956272611515351929)
def q11EdgeS002G015082E0AtanRatio : Rat := ((840187958450000000000 : Rat) / 12027956272611515351929)
def q11EdgeS002G015082E0AtanDown : Rat := ((19201026527 : Rat) / 274877906944)
def q11EdgeS002G015082E0AtanUp : Rat := ((76804106109 : Rat) / 1099511627776)
def q11EdgeS002G015082E0AtanIndex : Nat := 0
theorem q11EdgeS002G015082E0AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS002G015082E0AtanArgument = q11EdgeS002G015082E0AtanMagnitude := by
  have hBridge1 : q11EdgeS002G015082E0AtanArgument = N3.frac (12027956272611515351929) (840187958450000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (840187958450000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 840187958449999999999 rfl
  have hInt5 : (0 : Int) * 840187958450000000000 ≤ (12027956272611515351929 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 12027956272611515351929 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS002G015082E0AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS002G015082E0AtanMagnitude = N3.frac (12027956272611515351929) (840187958450000000000) := rfl
  have hInt8 : (840187958450000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (840187958450000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (12027956272611515351929 : Int) * 840187958450000000000 = (12027956272611515351929 : Int) * 840187958450000000000 := rfl
  have hBridge11 : q11EdgeS002G015082E0AtanArgument = q11EdgeS002G015082E0AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS002G015082E0AtanReduced_exact : q11AtanPArg082 q11EdgeS002G015082E0AtanMagnitude = q11EdgeS002G015082E0AtanReduced := by
  have hBridge1 : q11EdgeS002G015082E0AtanMagnitude = N3.frac (12027956272611515351929) (840187958450000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (840187958450000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 840187958449999999999 rfl
  have hInt5 : (1 : Int) * 840187958450000000000 < (12027956272611515351929 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 11187768314161515351928 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS002G015082E0AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (840187958450000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (12027956272611515351929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (12027956272611515351929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 840187958450000000000 * (12027956272611515351929 : Int) = (840187958450000000000 : Int) * 1 * (12027956272611515351929 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS002G015082E0AtanMagnitude) = N3.frac (840187958450000000000) (12027956272611515351929) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS002G015082E0AtanReduced = N3.frac (840187958450000000000) (12027956272611515351929) := rfl
  have hInt14 : (12027956272611515351929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (12027956272611515351929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (840187958450000000000 : Int) * 12027956272611515351929 = (840187958450000000000 : Int) * 12027956272611515351929 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS002G015082E0AtanMagnitude) = q11EdgeS002G015082E0AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS002G015082E0AtanIndex_exact : atIdx q11EdgeS002G015082E0AtanReduced = q11EdgeS002G015082E0AtanIndex := by
  have hBridge1 : q11EdgeS002G015082E0AtanReduced = N3.frac (840187958450000000000) (12027956272611515351929) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (12027956272611515351929 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 12027956272611515351928 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (840187958450000000000 : Int) * 8 < (1 : Int) * 12027956272611515351929 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5306452605011515351928 rfl
  have hBridge13 : q11EdgeS002G015082E0AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS002G015082E0AtanIndex]
theorem q11EdgeS002G015082E0AtanRatio_exact : (q11EdgeS002G015082E0AtanReduced - (q11EdgeS002G015082E0AtanIndex : Rat) / 4) / (1 + q11EdgeS002G015082E0AtanReduced * ((q11EdgeS002G015082E0AtanIndex : Rat) / 4)) = q11EdgeS002G015082E0AtanRatio := by
  have hBridge1 : q11EdgeS002G015082E0AtanReduced = N3.frac (840187958450000000000) (12027956272611515351929) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS002G015082E0AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS002G015082E0AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS002G015082E0AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS002G015082E0AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (12027956272611515351929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (12027956272611515351929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((840187958450000000000 : Int) * 1 - (0 : Int) * 12027956272611515351929) * (12027956272611515351929 : Int) = (840187958450000000000 : Int) * 12027956272611515351929 * 1 := rfl
  have hBridge16 : (q11EdgeS002G015082E0AtanReduced - ((q11EdgeS002G015082E0AtanIndex : Rat) / (4 : Rat))) = N3.frac (840187958450000000000) (12027956272611515351929) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (12027956272611515351929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (840187958450000000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 12027956272611515351929 * 1 := rfl
  have hBridge22 : (q11EdgeS002G015082E0AtanReduced * ((q11EdgeS002G015082E0AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS002G015082E0AtanReduced * ((q11EdgeS002G015082E0AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (12027956272611515351929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (12027956272611515351929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (840187958450000000000 : Int) * 1 * (12027956272611515351929 : Int) = (840187958450000000000 : Int) * 12027956272611515351929 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS002G015082E0AtanReduced - ((q11EdgeS002G015082E0AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS002G015082E0AtanReduced * ((q11EdgeS002G015082E0AtanIndex : Rat) / (4 : Rat))))) = N3.frac (840187958450000000000) (12027956272611515351929) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS002G015082E0AtanRatio = N3.frac (840187958450000000000) (12027956272611515351929) := rfl
  have hInt35 : (12027956272611515351929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (12027956272611515351929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (840187958450000000000 : Int) * 12027956272611515351929 = (840187958450000000000 : Int) * 12027956272611515351929 := rfl
  have hBridge38 : ((q11EdgeS002G015082E0AtanReduced - ((q11EdgeS002G015082E0AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS002G015082E0AtanReduced * ((q11EdgeS002G015082E0AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS002G015082E0AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS002G015082E0AtanDown_exact : rdn q11EdgeS002G015082E0AtanRatio = q11EdgeS002G015082E0AtanDown := by
  have hBridge1 : q11EdgeS002G015082E0AtanRatio = N3.frac (840187958450000000000) (12027956272611515351929) := rfl
  have hInt2 : 0 < (12027956272611515351929 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (76804106108 : Int) * 12027956272611515351929 ≤ (840187958450000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 9114754554974121517668 rfl
  have hInt4 : (840187958450000000000 : Int) * 1099511627776 < ((76804106108 : Int)+1) * 12027956272611515351929 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2913201717637393834260 rfl
  have hBridge5 : (rdn q11EdgeS002G015082E0AtanRatio) = N3.frac (76804106108) 1099511627776 := root129_rdn_cert (76804106108 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS002G015082E0AtanDown = N3.frac (19201026527) (274877906944) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (76804106108 : Int) * 274877906944 = (19201026527 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS002G015082E0AtanRatio) = q11EdgeS002G015082E0AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS002G015082E0AtanUp_exact : rup q11EdgeS002G015082E0AtanRatio = q11EdgeS002G015082E0AtanUp := by
  have hBridge1 : q11EdgeS002G015082E0AtanRatio = N3.frac (840187958450000000000) (12027956272611515351929) := rfl
  have hInt2 : 0 < (12027956272611515351929 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((76804106109 : Int)-1) * 12027956272611515351929 < (840187958450000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 9114754554974121517667 rfl
  have hInt4 : (840187958450000000000 : Int) * 1099511627776 ≤ (76804106109 : Int) * 12027956272611515351929 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2913201717637393834261 rfl
  have hBridge5 : (rup q11EdgeS002G015082E0AtanRatio) = N3.frac (76804106109) 1099511627776 := root129_rup_cert (76804106109 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS002G015082E0AtanUp = N3.frac (76804106109) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (76804106109 : Int) * 1099511627776 = (76804106109 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS002G015082E0AtanRatio) = q11EdgeS002G015082E0AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS002G015082E0AtanH0 : Rat := ((8519158733292595697073403269054433533145012610288449636643571122921136937107172212527439979240373162498718910961861893 : Rat) / (3465 * 2 ^ 380))
def q11EdgeS002G015082E0AtanH1 : Rat := ((37534597471425175272064205665230466246734012673154488926635466378393079789893592706775462288443 : Rat) / (3465 * 2 ^ 304))
def q11EdgeS002G015082E0AtanH2 : Rat := ((297893957108613762230834417887189776979881426888430503616015384811819653 : Rat) / (3465 * 2 ^ 228))
def q11EdgeS002G015082E0AtanH3 : Rat := ((563053689095906143477075966512465267802149924799 : Rat) / (693 * 2 ^ 152))
def q11EdgeS002G015082E0AtanH4 : Rat := ((827818386207842538474935 : Rat) / (99 * 2 ^ 76))
def q11EdgeS002G015082E0AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS002G015082E0AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS002G015082E0AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS002G015082E0AtanP1 : Rat := ((368679419690557681729 : Rat) / (1 * 2 ^ 76))
def q11EdgeS002G015082E0AtanP2 : Rat := ((135924514503366371248539182696930860429441 : Rat) / (1 * 2 ^ 152))
def q11EdgeS002G015082E0AtanP3 : Rat := ((50112571128821904921634249571169699987309363356331038339383489 : Rat) / (1 * 2 ^ 228))
def q11EdgeS002G015082E0AtanP4 : Rat := ((18475473642975855005180226939997246943639083873556811866313493933444971082939572481 : Rat) / (1 * 2 ^ 304))
def q11EdgeS002G015082E0AtanP5 : Rat := ((6811526901200531902076736715625231666294993623236931344965545983220160847559827044031662294073724899649 : Rat) / (1 * 2 ^ 380))
def q11EdgeS002G015082E0AtanP6 : Rat := ((2511269785141234730076374722972496779473697641878927290706119442586734059916166811439486602342011558638199946044316605813121 : Rat) / (1 * 2 ^ 456))
theorem q11EdgeS002G015082E0AtanH6_exact : hsum (-q11EdgeS002G015082E0AtanDown ^ 2) 6 0 = q11EdgeS002G015082E0AtanH6 := by
  have hBridge1 : q11EdgeS002G015082E0AtanDown = N3.frac (19201026527) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (19201026527 : Int) * (19201026527 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (368679419690557681729 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS002G015082E0AtanDown * q11EdgeS002G015082E0AtanDown) = N3.frac (368679419690557681729) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G015082E0AtanDown ^ 2) = (q11EdgeS002G015082E0AtanDown * q11EdgeS002G015082E0AtanDown) := pow_two q11EdgeS002G015082E0AtanDown
  have hBridge8 : (q11EdgeS002G015082E0AtanDown ^ 2) = N3.frac (368679419690557681729) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G015082E0AtanDown ^ 2)) = N3.frac (-368679419690557681729) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (368679419690557681729) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G015082E0AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS002G015082E0AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS002G015082E0AtanH5_exact : hsum (-q11EdgeS002G015082E0AtanDown ^ 2) 5 1 = q11EdgeS002G015082E0AtanH5 := by
  have hBridge1 : q11EdgeS002G015082E0AtanDown = N3.frac (19201026527) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (19201026527 : Int) * (19201026527 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (368679419690557681729 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS002G015082E0AtanDown * q11EdgeS002G015082E0AtanDown) = N3.frac (368679419690557681729) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G015082E0AtanDown ^ 2) = (q11EdgeS002G015082E0AtanDown * q11EdgeS002G015082E0AtanDown) := pow_two q11EdgeS002G015082E0AtanDown
  have hBridge8 : (q11EdgeS002G015082E0AtanDown ^ 2) = N3.frac (368679419690557681729) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G015082E0AtanDown ^ 2)) = N3.frac (-368679419690557681729) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (368679419690557681729) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G015082E0AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G015082E0AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-368679419690557681729 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS002G015082E0AtanDown ^ 2)) * q11EdgeS002G015082E0AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS002G015082E0AtanDown ^ 2)) * q11EdgeS002G015082E0AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS002G015082E0AtanDown ^ 2)) * q11EdgeS002G015082E0AtanH6)) = q11EdgeS002G015082E0AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G015082E0AtanDown ^ 2) 5 0 q11EdgeS002G015082E0AtanH6 q11EdgeS002G015082E0AtanH5 q11EdgeS002G015082E0AtanH6_exact hBridge33
private theorem root158SharedFracBridge_4cde5968a3ecfc61 : q11EdgeS002G015082E0AtanH4 = N3.frac (827818386207842538474935) (((99 * 2 ^ 76 : Nat) : Int)) := by simp only [q11EdgeS002G015082E0AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G015082E0AtanH4_exact : hsum (-q11EdgeS002G015082E0AtanDown ^ 2) 4 2 = q11EdgeS002G015082E0AtanH4 := by
  have hBridge1 : q11EdgeS002G015082E0AtanDown = N3.frac (19201026527) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (19201026527 : Int) * (19201026527 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (368679419690557681729 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS002G015082E0AtanDown * q11EdgeS002G015082E0AtanDown) = N3.frac (368679419690557681729) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G015082E0AtanDown ^ 2) = (q11EdgeS002G015082E0AtanDown * q11EdgeS002G015082E0AtanDown) := pow_two q11EdgeS002G015082E0AtanDown
  have hBridge8 : (q11EdgeS002G015082E0AtanDown ^ 2) = N3.frac (368679419690557681729) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G015082E0AtanDown ^ 2)) = N3.frac (-368679419690557681729) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (368679419690557681729) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G015082E0AtanH4 = N3.frac (827818386207842538474935) (((99 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_4cde5968a3ecfc61
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G015082E0AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-368679419690557681729 : Int) * (1 : Int) * (((11 * 2 ^ 76 : Nat) : Int) : Int) = (-368679419690557681729 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS002G015082E0AtanDown ^ 2)) * q11EdgeS002G015082E0AtanH5) = N3.frac (-368679419690557681729) (((11 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 76 : Nat) : Int) + (-368679419690557681729 : Int) * 9) * (((99 * 2 ^ 76 : Nat) : Int) : Int) = (827818386207842538474935 : Int) * 9 * ((11 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS002G015082E0AtanDown ^ 2)) * q11EdgeS002G015082E0AtanH5)) = N3.frac (827818386207842538474935) (((99 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (827818386207842538474935 : Int) * ((99 * 2 ^ 76 : Nat) : Int) = (827818386207842538474935 : Int) * ((99 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS002G015082E0AtanDown ^ 2)) * q11EdgeS002G015082E0AtanH5)) = q11EdgeS002G015082E0AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G015082E0AtanDown ^ 2) 4 1 q11EdgeS002G015082E0AtanH5 q11EdgeS002G015082E0AtanH4 q11EdgeS002G015082E0AtanH5_exact hBridge33
private theorem root158SharedFracBridge_ab624414bebbd3c1 : q11EdgeS002G015082E0AtanH3 = N3.frac (563053689095906143477075966512465267802149924799) (((693 * 2 ^ 152 : Nat) : Int)) := by simp only [q11EdgeS002G015082E0AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G015082E0AtanH3_exact : hsum (-q11EdgeS002G015082E0AtanDown ^ 2) 3 3 = q11EdgeS002G015082E0AtanH3 := by
  have hBridge1 : q11EdgeS002G015082E0AtanDown = N3.frac (19201026527) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (19201026527 : Int) * (19201026527 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (368679419690557681729 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS002G015082E0AtanDown * q11EdgeS002G015082E0AtanDown) = N3.frac (368679419690557681729) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G015082E0AtanDown ^ 2) = (q11EdgeS002G015082E0AtanDown * q11EdgeS002G015082E0AtanDown) := pow_two q11EdgeS002G015082E0AtanDown
  have hBridge8 : (q11EdgeS002G015082E0AtanDown ^ 2) = N3.frac (368679419690557681729) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G015082E0AtanDown ^ 2)) = N3.frac (-368679419690557681729) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (368679419690557681729) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G015082E0AtanH3 = N3.frac (563053689095906143477075966512465267802149924799) (((693 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_ab624414bebbd3c1
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G015082E0AtanH4 = N3.frac (827818386207842538474935) (((99 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_4cde5968a3ecfc61
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-368679419690557681729 : Int) * (827818386207842538474935 : Int) * (((99 * 2 ^ 152 : Nat) : Int) : Int) = (-305199602236281346000753912790686600773962615 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((99 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G015082E0AtanDown ^ 2)) * q11EdgeS002G015082E0AtanH4) = N3.frac (-305199602236281346000753912790686600773962615) (((99 * 2 ^ 152 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 152 : Nat) : Int) + (-305199602236281346000753912790686600773962615 : Int) * 7) * (((693 * 2 ^ 152 : Nat) : Int) : Int) = (563053689095906143477075966512465267802149924799 : Int) * 7 * ((99 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS002G015082E0AtanDown ^ 2)) * q11EdgeS002G015082E0AtanH4)) = N3.frac (563053689095906143477075966512465267802149924799) (((693 * 2 ^ 152 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (563053689095906143477075966512465267802149924799 : Int) * ((693 * 2 ^ 152 : Nat) : Int) = (563053689095906143477075966512465267802149924799 : Int) * ((693 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS002G015082E0AtanDown ^ 2)) * q11EdgeS002G015082E0AtanH4)) = q11EdgeS002G015082E0AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G015082E0AtanDown ^ 2) 3 2 q11EdgeS002G015082E0AtanH4 q11EdgeS002G015082E0AtanH3 q11EdgeS002G015082E0AtanH4_exact hBridge33
private theorem root158SharedFracBridge_cd1afdb2f3aef4c6 : q11EdgeS002G015082E0AtanH2 = N3.frac (297893957108613762230834417887189776979881426888430503616015384811819653) (((3465 * 2 ^ 228 : Nat) : Int)) := by simp only [q11EdgeS002G015082E0AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G015082E0AtanH2_exact : hsum (-q11EdgeS002G015082E0AtanDown ^ 2) 2 4 = q11EdgeS002G015082E0AtanH2 := by
  have hBridge1 : q11EdgeS002G015082E0AtanDown = N3.frac (19201026527) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (19201026527 : Int) * (19201026527 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (368679419690557681729 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS002G015082E0AtanDown * q11EdgeS002G015082E0AtanDown) = N3.frac (368679419690557681729) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G015082E0AtanDown ^ 2) = (q11EdgeS002G015082E0AtanDown * q11EdgeS002G015082E0AtanDown) := pow_two q11EdgeS002G015082E0AtanDown
  have hBridge8 : (q11EdgeS002G015082E0AtanDown ^ 2) = N3.frac (368679419690557681729) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G015082E0AtanDown ^ 2)) = N3.frac (-368679419690557681729) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (368679419690557681729) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G015082E0AtanH2 = N3.frac (297893957108613762230834417887189776979881426888430503616015384811819653) (((3465 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_cd1afdb2f3aef4c6
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G015082E0AtanH3 = N3.frac (563053689095906143477075966512465267802149924799) (((693 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_ab624414bebbd3c1
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-368679419690557681729 : Int) * (563053689095906143477075966512465267802149924799 : Int) * (((693 * 2 ^ 228 : Nat) : Int) : Int) = (-207586307350506362486689079536777585881446093739872810892289126297471 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((693 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G015082E0AtanDown ^ 2)) * q11EdgeS002G015082E0AtanH3) = N3.frac (-207586307350506362486689079536777585881446093739872810892289126297471) (((693 * 2 ^ 228 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 228 : Nat) : Int) + (-207586307350506362486689079536777585881446093739872810892289126297471 : Int) * 5) * (((3465 * 2 ^ 228 : Nat) : Int) : Int) = (297893957108613762230834417887189776979881426888430503616015384811819653 : Int) * 5 * ((693 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS002G015082E0AtanDown ^ 2)) * q11EdgeS002G015082E0AtanH3)) = N3.frac (297893957108613762230834417887189776979881426888430503616015384811819653) (((3465 * 2 ^ 228 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (297893957108613762230834417887189776979881426888430503616015384811819653 : Int) * ((3465 * 2 ^ 228 : Nat) : Int) = (297893957108613762230834417887189776979881426888430503616015384811819653 : Int) * ((3465 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS002G015082E0AtanDown ^ 2)) * q11EdgeS002G015082E0AtanH3)) = q11EdgeS002G015082E0AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G015082E0AtanDown ^ 2) 2 3 q11EdgeS002G015082E0AtanH3 q11EdgeS002G015082E0AtanH2 q11EdgeS002G015082E0AtanH3_exact hBridge33
private theorem root158SharedFracBridge_04ce3ca94c588f0a : q11EdgeS002G015082E0AtanH1 = N3.frac (37534597471425175272064205665230466246734012673154488926635466378393079789893592706775462288443) (((3465 * 2 ^ 304 : Nat) : Int)) := by simp only [q11EdgeS002G015082E0AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G015082E0AtanH1_exact : hsum (-q11EdgeS002G015082E0AtanDown ^ 2) 1 5 = q11EdgeS002G015082E0AtanH1 := by
  have hBridge1 : q11EdgeS002G015082E0AtanDown = N3.frac (19201026527) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (19201026527 : Int) * (19201026527 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (368679419690557681729 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS002G015082E0AtanDown * q11EdgeS002G015082E0AtanDown) = N3.frac (368679419690557681729) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G015082E0AtanDown ^ 2) = (q11EdgeS002G015082E0AtanDown * q11EdgeS002G015082E0AtanDown) := pow_two q11EdgeS002G015082E0AtanDown
  have hBridge8 : (q11EdgeS002G015082E0AtanDown ^ 2) = N3.frac (368679419690557681729) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G015082E0AtanDown ^ 2)) = N3.frac (-368679419690557681729) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (368679419690557681729) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G015082E0AtanH1 = N3.frac (37534597471425175272064205665230466246734012673154488926635466378393079789893592706775462288443) (((3465 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_04ce3ca94c588f0a
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G015082E0AtanH2 = N3.frac (297893957108613762230834417887189776979881426888430503616015384811819653) (((3465 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_cd1afdb2f3aef4c6
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-368679419690557681729 : Int) * (297893957108613762230834417887189776979881426888430503616015384811819653 : Int) * (((3465 * 2 ^ 304 : Nat) : Int) : Int) = (-109827371236127602176670656574842169497123241792012985120409125675886629732869623493721220037 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((3465 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G015082E0AtanDown ^ 2)) * q11EdgeS002G015082E0AtanH2) = N3.frac (-109827371236127602176670656574842169497123241792012985120409125675886629732869623493721220037) (((3465 * 2 ^ 304 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 304 : Nat) : Int) + (-109827371236127602176670656574842169497123241792012985120409125675886629732869623493721220037 : Int) * 3) * (((3465 * 2 ^ 304 : Nat) : Int) : Int) = (37534597471425175272064205665230466246734012673154488926635466378393079789893592706775462288443 : Int) * 3 * ((3465 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS002G015082E0AtanDown ^ 2)) * q11EdgeS002G015082E0AtanH2)) = N3.frac (37534597471425175272064205665230466246734012673154488926635466378393079789893592706775462288443) (((3465 * 2 ^ 304 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (37534597471425175272064205665230466246734012673154488926635466378393079789893592706775462288443 : Int) * ((3465 * 2 ^ 304 : Nat) : Int) = (37534597471425175272064205665230466246734012673154488926635466378393079789893592706775462288443 : Int) * ((3465 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS002G015082E0AtanDown ^ 2)) * q11EdgeS002G015082E0AtanH2)) = q11EdgeS002G015082E0AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G015082E0AtanDown ^ 2) 1 4 q11EdgeS002G015082E0AtanH2 q11EdgeS002G015082E0AtanH1 q11EdgeS002G015082E0AtanH2_exact hBridge33
private theorem root158SharedFracBridge_606a9c23fb1a91d8 : q11EdgeS002G015082E0AtanH0 = N3.frac (8519158733292595697073403269054433533145012610288449636643571122921136937107172212527439979240373162498718910961861893) (((3465 * 2 ^ 380 : Nat) : Int)) := by simp only [q11EdgeS002G015082E0AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G015082E0AtanH0_exact : hsum (-q11EdgeS002G015082E0AtanDown ^ 2) 0 6 = q11EdgeS002G015082E0AtanH0 := by
  have hBridge1 : q11EdgeS002G015082E0AtanDown = N3.frac (19201026527) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (19201026527 : Int) * (19201026527 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (368679419690557681729 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS002G015082E0AtanDown * q11EdgeS002G015082E0AtanDown) = N3.frac (368679419690557681729) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G015082E0AtanDown ^ 2) = (q11EdgeS002G015082E0AtanDown * q11EdgeS002G015082E0AtanDown) := pow_two q11EdgeS002G015082E0AtanDown
  have hBridge8 : (q11EdgeS002G015082E0AtanDown ^ 2) = N3.frac (368679419690557681729) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G015082E0AtanDown ^ 2)) = N3.frac (-368679419690557681729) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (368679419690557681729) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G015082E0AtanH0 = N3.frac (8519158733292595697073403269054433533145012610288449636643571122921136937107172212527439979240373162498718910961861893) (((3465 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_606a9c23fb1a91d8
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G015082E0AtanH1 = N3.frac (37534597471425175272064205665230466246734012673154488926635466378393079789893592706775462288443) (((3465 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_04ce3ca94c588f0a
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-368679419690557681729 : Int) * (37534597471425175272064205665230466246734012673154488926635466378393079789893592706775462288443 : Int) * (((3465 * 2 ^ 380 : Nat) : Int) : Int) = (-13838233614083707335776352632917831517568425471723657383981167435827184032692460506962056583141380963466463188957947 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((3465 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G015082E0AtanDown ^ 2)) * q11EdgeS002G015082E0AtanH1) = N3.frac (-13838233614083707335776352632917831517568425471723657383981167435827184032692460506962056583141380963466463188957947) (((3465 * 2 ^ 380 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 380 : Nat) : Int) + (-13838233614083707335776352632917831517568425471723657383981167435827184032692460506962056583141380963466463188957947 : Int) * 1) * (((3465 * 2 ^ 380 : Nat) : Int) : Int) = (8519158733292595697073403269054433533145012610288449636643571122921136937107172212527439979240373162498718910961861893 : Int) * 1 * ((3465 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS002G015082E0AtanDown ^ 2)) * q11EdgeS002G015082E0AtanH1)) = N3.frac (8519158733292595697073403269054433533145012610288449636643571122921136937107172212527439979240373162498718910961861893) (((3465 * 2 ^ 380 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (8519158733292595697073403269054433533145012610288449636643571122921136937107172212527439979240373162498718910961861893 : Int) * ((3465 * 2 ^ 380 : Nat) : Int) = (8519158733292595697073403269054433533145012610288449636643571122921136937107172212527439979240373162498718910961861893 : Int) * ((3465 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS002G015082E0AtanDown ^ 2)) * q11EdgeS002G015082E0AtanH1)) = q11EdgeS002G015082E0AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G015082E0AtanDown ^ 2) 0 5 q11EdgeS002G015082E0AtanH1 q11EdgeS002G015082E0AtanH0 q11EdgeS002G015082E0AtanH1_exact hBridge33
theorem q11EdgeS002G015082E0AtanP0_exact : (q11EdgeS002G015082E0AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS002G015082E0AtanP0 := by
  have hBridge1 : q11EdgeS002G015082E0AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS002G015082E0AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_eb82a0b533308d65 : q11EdgeS002G015082E0AtanP1 = N3.frac (368679419690557681729) (((1 * 2 ^ 76 : Nat) : Int)) := by simp only [q11EdgeS002G015082E0AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G015082E0AtanP1_exact : (q11EdgeS002G015082E0AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS002G015082E0AtanP1 := by
  have hBridge1 : q11EdgeS002G015082E0AtanP1 = N3.frac (368679419690557681729) (((1 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_eb82a0b533308d65
  have hBridge2 : q11EdgeS002G015082E0AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS002G015082E0AtanDown = N3.frac (19201026527) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (19201026527 : Int) * (19201026527 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (368679419690557681729 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS002G015082E0AtanDown * q11EdgeS002G015082E0AtanDown) = N3.frac (368679419690557681729) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G015082E0AtanDown ^ 2) = (q11EdgeS002G015082E0AtanDown * q11EdgeS002G015082E0AtanDown) := pow_two q11EdgeS002G015082E0AtanDown
  have hBridge10 : (q11EdgeS002G015082E0AtanDown ^ 2) = N3.frac (368679419690557681729) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (368679419690557681729 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (368679419690557681729 : Int) * 1 * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G015082E0AtanP0 * (q11EdgeS002G015082E0AtanDown ^ 2)) = N3.frac (368679419690557681729) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (368679419690557681729 : Int) * ((1 * 2 ^ 76 : Nat) : Int) = (368679419690557681729 : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G015082E0AtanP0 * (q11EdgeS002G015082E0AtanDown ^ 2)) = q11EdgeS002G015082E0AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G015082E0AtanDown ^ 2) 0 q11EdgeS002G015082E0AtanP0 q11EdgeS002G015082E0AtanP1 q11EdgeS002G015082E0AtanP0_exact hBridge19
private theorem root158SharedFracBridge_b0c0ff7ebc8208b5 : q11EdgeS002G015082E0AtanP2 = N3.frac (135924514503366371248539182696930860429441) (((1 * 2 ^ 152 : Nat) : Int)) := by simp only [q11EdgeS002G015082E0AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G015082E0AtanP2_exact : (q11EdgeS002G015082E0AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS002G015082E0AtanP2 := by
  have hBridge1 : q11EdgeS002G015082E0AtanP2 = N3.frac (135924514503366371248539182696930860429441) (((1 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_b0c0ff7ebc8208b5
  have hBridge2 : q11EdgeS002G015082E0AtanP1 = N3.frac (368679419690557681729) (((1 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_eb82a0b533308d65
  have hBridge3 : q11EdgeS002G015082E0AtanDown = N3.frac (19201026527) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (19201026527 : Int) * (19201026527 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (368679419690557681729 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS002G015082E0AtanDown * q11EdgeS002G015082E0AtanDown) = N3.frac (368679419690557681729) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G015082E0AtanDown ^ 2) = (q11EdgeS002G015082E0AtanDown * q11EdgeS002G015082E0AtanDown) := pow_two q11EdgeS002G015082E0AtanDown
  have hBridge10 : (q11EdgeS002G015082E0AtanDown ^ 2) = N3.frac (368679419690557681729) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (368679419690557681729 : Int) * (368679419690557681729 : Int) * (((1 * 2 ^ 152 : Nat) : Int) : Int) = (135924514503366371248539182696930860429441 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G015082E0AtanP1 * (q11EdgeS002G015082E0AtanDown ^ 2)) = N3.frac (135924514503366371248539182696930860429441) (((1 * 2 ^ 152 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (135924514503366371248539182696930860429441 : Int) * ((1 * 2 ^ 152 : Nat) : Int) = (135924514503366371248539182696930860429441 : Int) * ((1 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G015082E0AtanP1 * (q11EdgeS002G015082E0AtanDown ^ 2)) = q11EdgeS002G015082E0AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G015082E0AtanDown ^ 2) 1 q11EdgeS002G015082E0AtanP1 q11EdgeS002G015082E0AtanP2 q11EdgeS002G015082E0AtanP1_exact hBridge19
private theorem root158SharedFracBridge_3b0e85b0601d81b6 : q11EdgeS002G015082E0AtanP3 = N3.frac (50112571128821904921634249571169699987309363356331038339383489) (((1 * 2 ^ 228 : Nat) : Int)) := by simp only [q11EdgeS002G015082E0AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G015082E0AtanP3_exact : (q11EdgeS002G015082E0AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS002G015082E0AtanP3 := by
  have hBridge1 : q11EdgeS002G015082E0AtanP3 = N3.frac (50112571128821904921634249571169699987309363356331038339383489) (((1 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_3b0e85b0601d81b6
  have hBridge2 : q11EdgeS002G015082E0AtanP2 = N3.frac (135924514503366371248539182696930860429441) (((1 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_b0c0ff7ebc8208b5
  have hBridge3 : q11EdgeS002G015082E0AtanDown = N3.frac (19201026527) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (19201026527 : Int) * (19201026527 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (368679419690557681729 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS002G015082E0AtanDown * q11EdgeS002G015082E0AtanDown) = N3.frac (368679419690557681729) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G015082E0AtanDown ^ 2) = (q11EdgeS002G015082E0AtanDown * q11EdgeS002G015082E0AtanDown) := pow_two q11EdgeS002G015082E0AtanDown
  have hBridge10 : (q11EdgeS002G015082E0AtanDown ^ 2) = N3.frac (368679419690557681729) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (135924514503366371248539182696930860429441 : Int) * (368679419690557681729 : Int) * (((1 * 2 ^ 228 : Nat) : Int) : Int) = (50112571128821904921634249571169699987309363356331038339383489 : Int) * ((1 * 2 ^ 152 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G015082E0AtanP2 * (q11EdgeS002G015082E0AtanDown ^ 2)) = N3.frac (50112571128821904921634249571169699987309363356331038339383489) (((1 * 2 ^ 228 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (50112571128821904921634249571169699987309363356331038339383489 : Int) * ((1 * 2 ^ 228 : Nat) : Int) = (50112571128821904921634249571169699987309363356331038339383489 : Int) * ((1 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G015082E0AtanP2 * (q11EdgeS002G015082E0AtanDown ^ 2)) = q11EdgeS002G015082E0AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G015082E0AtanDown ^ 2) 2 q11EdgeS002G015082E0AtanP2 q11EdgeS002G015082E0AtanP3 q11EdgeS002G015082E0AtanP2_exact hBridge19
private theorem root158SharedFracBridge_bad8c589850fac6c : q11EdgeS002G015082E0AtanP4 = N3.frac (18475473642975855005180226939997246943639083873556811866313493933444971082939572481) (((1 * 2 ^ 304 : Nat) : Int)) := by simp only [q11EdgeS002G015082E0AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G015082E0AtanP4_exact : (q11EdgeS002G015082E0AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS002G015082E0AtanP4 := by
  have hBridge1 : q11EdgeS002G015082E0AtanP4 = N3.frac (18475473642975855005180226939997246943639083873556811866313493933444971082939572481) (((1 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_bad8c589850fac6c
  have hBridge2 : q11EdgeS002G015082E0AtanP3 = N3.frac (50112571128821904921634249571169699987309363356331038339383489) (((1 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_3b0e85b0601d81b6
  have hBridge3 : q11EdgeS002G015082E0AtanDown = N3.frac (19201026527) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (19201026527 : Int) * (19201026527 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (368679419690557681729 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS002G015082E0AtanDown * q11EdgeS002G015082E0AtanDown) = N3.frac (368679419690557681729) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G015082E0AtanDown ^ 2) = (q11EdgeS002G015082E0AtanDown * q11EdgeS002G015082E0AtanDown) := pow_two q11EdgeS002G015082E0AtanDown
  have hBridge10 : (q11EdgeS002G015082E0AtanDown ^ 2) = N3.frac (368679419690557681729) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (50112571128821904921634249571169699987309363356331038339383489 : Int) * (368679419690557681729 : Int) * (((1 * 2 ^ 304 : Nat) : Int) : Int) = (18475473642975855005180226939997246943639083873556811866313493933444971082939572481 : Int) * ((1 * 2 ^ 228 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G015082E0AtanP3 * (q11EdgeS002G015082E0AtanDown ^ 2)) = N3.frac (18475473642975855005180226939997246943639083873556811866313493933444971082939572481) (((1 * 2 ^ 304 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (18475473642975855005180226939997246943639083873556811866313493933444971082939572481 : Int) * ((1 * 2 ^ 304 : Nat) : Int) = (18475473642975855005180226939997246943639083873556811866313493933444971082939572481 : Int) * ((1 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G015082E0AtanP3 * (q11EdgeS002G015082E0AtanDown ^ 2)) = q11EdgeS002G015082E0AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G015082E0AtanDown ^ 2) 3 q11EdgeS002G015082E0AtanP3 q11EdgeS002G015082E0AtanP4 q11EdgeS002G015082E0AtanP3_exact hBridge19
private theorem root158SharedFracBridge_d1a82600f2b490ea : q11EdgeS002G015082E0AtanP5 = N3.frac (6811526901200531902076736715625231666294993623236931344965545983220160847559827044031662294073724899649) (((1 * 2 ^ 380 : Nat) : Int)) := by simp only [q11EdgeS002G015082E0AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G015082E0AtanP5_exact : (q11EdgeS002G015082E0AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS002G015082E0AtanP5 := by
  have hBridge1 : q11EdgeS002G015082E0AtanP5 = N3.frac (6811526901200531902076736715625231666294993623236931344965545983220160847559827044031662294073724899649) (((1 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_d1a82600f2b490ea
  have hBridge2 : q11EdgeS002G015082E0AtanP4 = N3.frac (18475473642975855005180226939997246943639083873556811866313493933444971082939572481) (((1 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_bad8c589850fac6c
  have hBridge3 : q11EdgeS002G015082E0AtanDown = N3.frac (19201026527) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (19201026527 : Int) * (19201026527 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (368679419690557681729 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS002G015082E0AtanDown * q11EdgeS002G015082E0AtanDown) = N3.frac (368679419690557681729) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G015082E0AtanDown ^ 2) = (q11EdgeS002G015082E0AtanDown * q11EdgeS002G015082E0AtanDown) := pow_two q11EdgeS002G015082E0AtanDown
  have hBridge10 : (q11EdgeS002G015082E0AtanDown ^ 2) = N3.frac (368679419690557681729) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (18475473642975855005180226939997246943639083873556811866313493933444971082939572481 : Int) * (368679419690557681729 : Int) * (((1 * 2 ^ 380 : Nat) : Int) : Int) = (6811526901200531902076736715625231666294993623236931344965545983220160847559827044031662294073724899649 : Int) * ((1 * 2 ^ 304 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G015082E0AtanP4 * (q11EdgeS002G015082E0AtanDown ^ 2)) = N3.frac (6811526901200531902076736715625231666294993623236931344965545983220160847559827044031662294073724899649) (((1 * 2 ^ 380 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (6811526901200531902076736715625231666294993623236931344965545983220160847559827044031662294073724899649 : Int) * ((1 * 2 ^ 380 : Nat) : Int) = (6811526901200531902076736715625231666294993623236931344965545983220160847559827044031662294073724899649 : Int) * ((1 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G015082E0AtanP4 * (q11EdgeS002G015082E0AtanDown ^ 2)) = q11EdgeS002G015082E0AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G015082E0AtanDown ^ 2) 4 q11EdgeS002G015082E0AtanP4 q11EdgeS002G015082E0AtanP5 q11EdgeS002G015082E0AtanP4_exact hBridge19
private theorem root158SharedFracBridge_01c9cff9f40cc840 : q11EdgeS002G015082E0AtanP6 = N3.frac (2511269785141234730076374722972496779473697641878927290706119442586734059916166811439486602342011558638199946044316605813121) (((1 * 2 ^ 456 : Nat) : Int)) := by simp only [q11EdgeS002G015082E0AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G015082E0AtanP6_exact : (q11EdgeS002G015082E0AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS002G015082E0AtanP6 := by
  have hBridge1 : q11EdgeS002G015082E0AtanP6 = N3.frac (2511269785141234730076374722972496779473697641878927290706119442586734059916166811439486602342011558638199946044316605813121) (((1 * 2 ^ 456 : Nat) : Int)) := root158SharedFracBridge_01c9cff9f40cc840
  have hBridge2 : q11EdgeS002G015082E0AtanP5 = N3.frac (6811526901200531902076736715625231666294993623236931344965545983220160847559827044031662294073724899649) (((1 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_d1a82600f2b490ea
  have hBridge3 : q11EdgeS002G015082E0AtanDown = N3.frac (19201026527) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (19201026527 : Int) * (19201026527 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (368679419690557681729 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS002G015082E0AtanDown * q11EdgeS002G015082E0AtanDown) = N3.frac (368679419690557681729) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G015082E0AtanDown ^ 2) = (q11EdgeS002G015082E0AtanDown * q11EdgeS002G015082E0AtanDown) := pow_two q11EdgeS002G015082E0AtanDown
  have hBridge10 : (q11EdgeS002G015082E0AtanDown ^ 2) = N3.frac (368679419690557681729) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (6811526901200531902076736715625231666294993623236931344965545983220160847559827044031662294073724899649 : Int) * (368679419690557681729 : Int) * (((1 * 2 ^ 456 : Nat) : Int) : Int) = (2511269785141234730076374722972496779473697641878927290706119442586734059916166811439486602342011558638199946044316605813121 : Int) * ((1 * 2 ^ 380 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G015082E0AtanP5 * (q11EdgeS002G015082E0AtanDown ^ 2)) = N3.frac (2511269785141234730076374722972496779473697641878927290706119442586734059916166811439486602342011558638199946044316605813121) (((1 * 2 ^ 456 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (2511269785141234730076374722972496779473697641878927290706119442586734059916166811439486602342011558638199946044316605813121 : Int) * ((1 * 2 ^ 456 : Nat) : Int) = (2511269785141234730076374722972496779473697641878927290706119442586734059916166811439486602342011558638199946044316605813121 : Int) * ((1 * 2 ^ 456 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G015082E0AtanP5 * (q11EdgeS002G015082E0AtanDown ^ 2)) = q11EdgeS002G015082E0AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G015082E0AtanDown ^ 2) 5 q11EdgeS002G015082E0AtanP5 q11EdgeS002G015082E0AtanP6 q11EdgeS002G015082E0AtanP5_exact hBridge19
def q11EdgeS002G015082E0AtanSeries : QI := ⟨((160673472823132124780764488585369522930605353159499494815429993800233148508014935287668628561924697676117843128274164659315164448718182418063338421719593 : Rat) / (45045 * 2 ^ 494)), ((160673472825227847759639091164535119099869160756702512310333266317636636859837866563240867588076861596063434168503324909767032609119840674473807870324183 : Rat) / (45045 * 2 ^ 494))⟩
def q11EdgeS002G015082E0AtanShifted : QI := ⟨((160673472823132124780764488585369522930605353159499494815429993800233148508014935287668628561924697676117843128274164659315164448718182418063338421719593 : Rat) / (45045 * 2 ^ 494)), ((160673472825227847759639091164535119099869160756702512310333266317636636859837866563240867588076861596063434168503324909767032609119840674473807870324183 : Rat) / (45045 * 2 ^ 494))⟩
def q11EdgeS002G015082E0AtanPositive : QI := ⟨((65961667157349105788204903734959285541445822075274677512352613873004146451597628911149097666550265065645786664841865941845536848191514954240534906412780800293341039813 : Rat) / (859165191650390625 * 2 ^ 494)), ((65961667157389078532009723308340830699923427756601361611410467883447199852629135538951968843737523463433626534436072757750877762827869354578267043054593362535621260091 : Rat) / (859165191650390625 * 2 ^ 494))⟩
def q11EdgeS002G015082E0AtanValue : QI := ⟨((412607318935 : Rat) / 274877906944), ((825214637871 : Rat) / 549755813888)⟩
private theorem root158SharedFracBridge_91bb71bf8c50464d : q11EdgeS002G015082E0AtanSeries.lo = N3.frac (160673472823132124780764488585369522930605353159499494815429993800233148508014935287668628561924697676117843128274164659315164448718182418063338421719593) (((45045 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS002G015082E0AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_5d392a97a2f9c582 : q11EdgeS002G015082E0AtanSeries.hi = N3.frac (160673472825227847759639091164535119099869160756702512310333266317636636859837866563240867588076861596063434168503324909767032609119840674473807870324183) (((45045 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS002G015082E0AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G015082E0AtanSeries_exact : atser q11EdgeS002G015082E0AtanRatio = q11EdgeS002G015082E0AtanSeries := by
  refine q11Atser082_exact q11EdgeS002G015082E0AtanRatio q11EdgeS002G015082E0AtanDown q11EdgeS002G015082E0AtanUp q11EdgeS002G015082E0AtanH0 q11EdgeS002G015082E0AtanP6 q11EdgeS002G015082E0AtanSeries
    q11EdgeS002G015082E0AtanDown_exact q11EdgeS002G015082E0AtanUp_exact q11EdgeS002G015082E0AtanH0_exact q11EdgeS002G015082E0AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G015082E0AtanDown = N3.frac (19201026527) (274877906944) := rfl
  have hBridge5 : q11EdgeS002G015082E0AtanUp = N3.frac (76804106109) (1099511627776) := rfl
  have hBridge6 : q11EdgeS002G015082E0AtanH0 = N3.frac (8519158733292595697073403269054433533145012610288449636643571122921136937107172212527439979240373162498718910961861893) (((3465 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_606a9c23fb1a91d8
  have hBridge7 : q11EdgeS002G015082E0AtanP6 = N3.frac (2511269785141234730076374722972496779473697641878927290706119442586734059916166811439486602342011558638199946044316605813121) (((1 * 2 ^ 456 : Nat) : Int)) := root158SharedFracBridge_01c9cff9f40cc840
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (274877906944 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 274877906943 rfl
  have hInt10 : (0 : Int) * 274877906944 ≤ (19201026527 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 19201026527 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS002G015082E0AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((3465 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt14 : (((3465 * 2 ^ 418 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 418 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt15 : (19201026527 : Int) * (8519158733292595697073403269054433533145012610288449636643571122921136937107172212527439979240373162498718910961861893 : Int) * (((3465 * 2 ^ 418 : Nat) : Int) : Int) = (163576592825674848032192472435282696476875720867898034594896720375219928058394344294696656756794734402516783412895261292803435611 : Int) * 274877906944 * ((3465 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS002G015082E0AtanDown * q11EdgeS002G015082E0AtanH0) = N3.frac (163576592825674848032192472435282696476875720867898034594896720375219928058394344294696656756794734402516783412895261292803435611) (((3465 * 2 ^ 418 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (19201026527 : Int) * (2511269785141234730076374722972496779473697641878927290706119442586734059916166811439486602342011558638199946044316605813121 : Int) * (((1 * 2 ^ 494 : Nat) : Int) : Int) = (48218957760950438493730155791787186954096537520494629031152439978338334182744726342606589306830064263952693159526891865804338725660767 : Int) * 274877906944 * ((1 * 2 ^ 456 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS002G015082E0AtanDown * q11EdgeS002G015082E0AtanP6) = N3.frac (48218957760950438493730155791787186954096537520494629031152439978338334182744726342606589306830064263952693159526891865804338725660767) (((1 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (48218957760950438493730155791787186954096537520494629031152439978338334182744726342606589306830064263952693159526891865804338725660767 : Int) * 1 * (((13 * 2 ^ 494 : Nat) : Int) : Int) = (48218957760950438493730155791787186954096537520494629031152439978338334182744726342606589306830064263952693159526891865804338725660767 : Int) * ((1 * 2 ^ 494 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS002G015082E0AtanDown * q11EdgeS002G015082E0AtanP6) / (13 : Rat)) = N3.frac (48218957760950438493730155791787186954096537520494629031152439978338334182744726342606589306830064263952693159526891865804338725660767) (((13 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((3465 * 2 ^ 418 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 418 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt30 : (((13 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : ((163576592825674848032192472435282696476875720867898034594896720375219928058394344294696656756794734402516783412895261292803435611 : Int) * ((13 * 2 ^ 494 : Nat) : Int) - (48218957760950438493730155791787186954096537520494629031152439978338334182744726342606589306830064263952693159526891865804338725660767 : Int) * ((3465 * 2 ^ 418 : Nat) : Int)) * (((45045 * 2 ^ 494 : Nat) : Int) : Int) = (160673472823132124780764488585369522930605353159499494815429993800233148508014935287668628561924697676117843128274164659315164448718182418063338421719593 : Int) * ((3465 * 2 ^ 418 : Nat) : Int) * ((13 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS002G015082E0AtanDown * q11EdgeS002G015082E0AtanH0) - ((q11EdgeS002G015082E0AtanDown * q11EdgeS002G015082E0AtanP6) / (13 : Rat))) = N3.frac (160673472823132124780764488585369522930605353159499494815429993800233148508014935287668628561924697676117843128274164659315164448718182418063338421719593) (((45045 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((3465 * 2 ^ 418 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 418 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt35 : (((13 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt37 : ((163576592825674848032192472435282696476875720867898034594896720375219928058394344294696656756794734402516783412895261292803435611 : Int) * ((13 * 2 ^ 494 : Nat) : Int) + (48218957760950438493730155791787186954096537520494629031152439978338334182744726342606589306830064263952693159526891865804338725660767 : Int) * ((3465 * 2 ^ 418 : Nat) : Int)) * (((45045 * 2 ^ 494 : Nat) : Int) : Int) = (160673472823132458938141771971908284480584990244705086704435010828012334394423985172324514982878251939781739460619513851478759970078812442130707250834903 : Int) * ((3465 * 2 ^ 418 : Nat) : Int) * ((13 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS002G015082E0AtanDown * q11EdgeS002G015082E0AtanH0) + ((q11EdgeS002G015082E0AtanDown * q11EdgeS002G015082E0AtanP6) / (13 : Rat))) = N3.frac (160673472823132458938141771971908284480584990244705086704435010828012334394423985172324514982878251939781739460619513851478759970078812442130707250834903) (((45045 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((76804106109 : Int) * 274877906944 - (19201026527 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 274877906944 := rfl
  have hBridge43 : (q11EdgeS002G015082E0AtanUp - q11EdgeS002G015082E0AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt47 : ((160673472823132458938141771971908284480584990244705086704435010828012334394423985172324514982878251939781739460619513851478759970078812442130707250834903 : Int) * 1099511627776 + (1 : Int) * ((45045 * 2 ^ 494 : Nat) : Int)) * (((45045 * 2 ^ 494 : Nat) : Int) : Int) = (160673472825227847759639091164535119099869160756702512310333266317636636859837866563240867588076861596063434168503324909767032609119840674473807870324183 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS002G015082E0AtanDown * q11EdgeS002G015082E0AtanH0) + ((q11EdgeS002G015082E0AtanDown * q11EdgeS002G015082E0AtanP6) / (13 : Rat))) + (q11EdgeS002G015082E0AtanUp - q11EdgeS002G015082E0AtanDown)) = N3.frac (160673472825227847759639091164535119099869160756702512310333266317636636859837866563240867588076861596063434168503324909767032609119840674473807870324183) (((45045 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS002G015082E0AtanSeries.lo = N3.frac (160673472823132124780764488585369522930605353159499494815429993800233148508014935287668628561924697676117843128274164659315164448718182418063338421719593) (((45045 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_91bb71bf8c50464d
  have hBridge52 : q11EdgeS002G015082E0AtanSeries.hi = N3.frac (160673472825227847759639091164535119099869160756702512310333266317636636859837866563240867588076861596063434168503324909767032609119840674473807870324183) (((45045 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_5d392a97a2f9c582
  have hInt53 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt54 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt55 : (160673472823132124780764488585369522930605353159499494815429993800233148508014935287668628561924697676117843128274164659315164448718182418063338421719593 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) = (160673472823132124780764488585369522930605353159499494815429993800233148508014935287668628561924697676117843128274164659315164448718182418063338421719593 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS002G015082E0AtanDown * q11EdgeS002G015082E0AtanH0) - ((q11EdgeS002G015082E0AtanDown * q11EdgeS002G015082E0AtanP6) / (13 : Rat))) = q11EdgeS002G015082E0AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt58 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt59 : (160673472825227847759639091164535119099869160756702512310333266317636636859837866563240867588076861596063434168503324909767032609119840674473807870324183 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) = (160673472825227847759639091164535119099869160756702512310333266317636636859837866563240867588076861596063434168503324909767032609119840674473807870324183 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS002G015082E0AtanDown * q11EdgeS002G015082E0AtanH0) + ((q11EdgeS002G015082E0AtanDown * q11EdgeS002G015082E0AtanP6) / (13 : Rat))) + (q11EdgeS002G015082E0AtanUp - q11EdgeS002G015082E0AtanDown)) = q11EdgeS002G015082E0AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_59df5e2554883fc0 : q11EdgeS002G015082E0AtanShifted.lo = N3.frac (160673472823132124780764488585369522930605353159499494815429993800233148508014935287668628561924697676117843128274164659315164448718182418063338421719593) (((45045 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS002G015082E0AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_448788d55b7abb26 : q11EdgeS002G015082E0AtanShifted.hi = N3.frac (160673472825227847759639091164535119099869160756702512310333266317636636859837866563240867588076861596063434168503324909767032609119840674473807870324183) (((45045 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS002G015082E0AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G015082E0AtanShifted_exact : atanS q11EdgeS002G015082E0AtanReduced = q11EdgeS002G015082E0AtanShifted := by
  refine q11AtanS082_exact q11EdgeS002G015082E0AtanReduced q11EdgeS002G015082E0AtanRatio q11EdgeS002G015082E0AtanIndex q11EdgeS002G015082E0AtanSeries q11EdgeS002G015082E0AtanShifted
    q11EdgeS002G015082E0AtanIndex_exact q11EdgeS002G015082E0AtanRatio_exact q11EdgeS002G015082E0AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G015082E0AtanSeries.lo = N3.frac (160673472823132124780764488585369522930605353159499494815429993800233148508014935287668628561924697676117843128274164659315164448718182418063338421719593) (((45045 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_91bb71bf8c50464d
  have hBridge5 : q11EdgeS002G015082E0AtanSeries.hi = N3.frac (160673472825227847759639091164535119099869160756702512310333266317636636859837866563240867588076861596063434168503324909767032609119840674473807870324183) (((45045 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_5d392a97a2f9c582
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt8 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt9 : ((0 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) + (160673472823132124780764488585369522930605353159499494815429993800233148508014935287668628561924697676117843128274164659315164448718182418063338421719593 : Int) * 1) * (((45045 * 2 ^ 494 : Nat) : Int) : Int) = (160673472823132124780764488585369522930605353159499494815429993800233148508014935287668628561924697676117843128274164659315164448718182418063338421719593 : Int) * 1 * ((45045 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS002G015082E0AtanSeries.lo) = N3.frac (160673472823132124780764488585369522930605353159499494815429993800233148508014935287668628561924697676117843128274164659315164448718182418063338421719593) (((45045 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt13 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt14 : ((0 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) + (160673472825227847759639091164535119099869160756702512310333266317636636859837866563240867588076861596063434168503324909767032609119840674473807870324183 : Int) * 1) * (((45045 * 2 ^ 494 : Nat) : Int) : Int) = (160673472825227847759639091164535119099869160756702512310333266317636636859837866563240867588076861596063434168503324909767032609119840674473807870324183 : Int) * 1 * ((45045 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS002G015082E0AtanSeries.hi) = N3.frac (160673472825227847759639091164535119099869160756702512310333266317636636859837866563240867588076861596063434168503324909767032609119840674473807870324183) (((45045 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS002G015082E0AtanShifted.lo = N3.frac (160673472823132124780764488585369522930605353159499494815429993800233148508014935287668628561924697676117843128274164659315164448718182418063338421719593) (((45045 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_59df5e2554883fc0
  have hBridge17 : q11EdgeS002G015082E0AtanShifted.hi = N3.frac (160673472825227847759639091164535119099869160756702512310333266317636636859837866563240867588076861596063434168503324909767032609119840674473807870324183) (((45045 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_448788d55b7abb26
  have hInt18 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt19 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt20 : (160673472823132124780764488585369522930605353159499494815429993800233148508014935287668628561924697676117843128274164659315164448718182418063338421719593 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) = (160673472823132124780764488585369522930605353159499494815429993800233148508014935287668628561924697676117843128274164659315164448718182418063338421719593 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS002G015082E0AtanSeries.lo) = q11EdgeS002G015082E0AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt23 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt24 : (160673472825227847759639091164535119099869160756702512310333266317636636859837866563240867588076861596063434168503324909767032609119840674473807870324183 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) = (160673472825227847759639091164535119099869160756702512310333266317636636859837866563240867588076861596063434168503324909767032609119840674473807870324183 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS002G015082E0AtanSeries.hi) = q11EdgeS002G015082E0AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS002G015082E0AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_4e718146975fe3ed : q11EdgeS002G015082E0AtanPositive.lo = N3.frac (65961667157349105788204903734959285541445822075274677512352613873004146451597628911149097666550265065645786664841865941845536848191514954240534906412780800293341039813) (((859165191650390625 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS002G015082E0AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_82450b27ddd2d733 : q11EdgeS002G015082E0AtanPositive.hi = N3.frac (65961667157389078532009723308340830699923427756601361611410467883447199852629135538951968843737523463433626534436072757750877762827869354578267043054593362535621260091) (((859165191650390625 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS002G015082E0AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G015082E0AtanPositive_exact : atanP q11EdgeS002G015082E0AtanMagnitude = q11EdgeS002G015082E0AtanPositive := by
  refine q11AtanP082_exact q11EdgeS002G015082E0AtanMagnitude q11EdgeS002G015082E0AtanReduced q11EdgeS002G015082E0AtanShifted q11EdgeS002G015082E0AtanPositive
    q11EdgeS002G015082E0AtanReduced_exact q11EdgeS002G015082E0AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G015082E0AtanMagnitude = N3.frac (12027956272611515351929) (840187958450000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (840187958450000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 840187958449999999999 rfl
  have hInt7 : (1 : Int) * 840187958450000000000 < (12027956272611515351929 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 11187768314161515351928 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS002G015082E0AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS002G015082E0AtanShifted.lo = N3.frac (160673472823132124780764488585369522930605353159499494815429993800233148508014935287668628561924697676117843128274164659315164448718182418063338421719593) (((45045 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_59df5e2554883fc0
  have hBridge24 : q11EdgeS002G015082E0AtanShifted.hi = N3.frac (160673472825227847759639091164535119099869160756702512310333266317636636859837866563240867588076861596063434168503324909767032609119840674473807870324183) (((45045 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_448788d55b7abb26
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : (((859165191650390625 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt33 : ((157079632679489661923 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) - (160673472825227847759639091164535119099869160756702512310333266317636636859837866563240867588076861596063434168503324909767032609119840674473807870324183 : Int) * 100000000000000000000) * (((859165191650390625 * 2 ^ 494 : Nat) : Int) : Int) = (65961667157349105788204903734959285541445822075274677512352613873004146451597628911149097666550265065645786664841865941845536848191514954240534906412780800293341039813 : Int) * 100000000000000000000 * ((45045 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS002G015082E0AtanShifted.hi) = N3.frac (65961667157349105788204903734959285541445822075274677512352613873004146451597628911149097666550265065645786664841865941845536848191514954240534906412780800293341039813) (((859165191650390625 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt42 : (((859165191650390625 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt43 : ((314159265358979323847 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) - (160673472823132124780764488585369522930605353159499494815429993800233148508014935287668628561924697676117843128274164659315164448718182418063338421719593 : Int) * 200000000000000000000) * (((859165191650390625 * 2 ^ 494 : Nat) : Int) : Int) = (65961667157389078532009723308340830699923427756601361611410467883447199852629135538951968843737523463433626534436072757750877762827869354578267043054593362535621260091 : Int) * 200000000000000000000 * ((45045 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS002G015082E0AtanShifted.lo) = N3.frac (65961667157389078532009723308340830699923427756601361611410467883447199852629135538951968843737523463433626534436072757750877762827869354578267043054593362535621260091) (((859165191650390625 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS002G015082E0AtanPositive.lo = N3.frac (65961667157349105788204903734959285541445822075274677512352613873004146451597628911149097666550265065645786664841865941845536848191514954240534906412780800293341039813) (((859165191650390625 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_4e718146975fe3ed
  have hBridge46 : q11EdgeS002G015082E0AtanPositive.hi = N3.frac (65961667157389078532009723308340830699923427756601361611410467883447199852629135538951968843737523463433626534436072757750877762827869354578267043054593362535621260091) (((859165191650390625 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_82450b27ddd2d733
  have hInt47 : (((859165191650390625 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt48 : (((859165191650390625 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt49 : (65961667157349105788204903734959285541445822075274677512352613873004146451597628911149097666550265065645786664841865941845536848191514954240534906412780800293341039813 : Int) * ((859165191650390625 * 2 ^ 494 : Nat) : Int) = (65961667157349105788204903734959285541445822075274677512352613873004146451597628911149097666550265065645786664841865941845536848191514954240534906412780800293341039813 : Int) * ((859165191650390625 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS002G015082E0AtanShifted.hi) = q11EdgeS002G015082E0AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((859165191650390625 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt52 : (((859165191650390625 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt53 : (65961667157389078532009723308340830699923427756601361611410467883447199852629135538951968843737523463433626534436072757750877762827869354578267043054593362535621260091 : Int) * ((859165191650390625 * 2 ^ 494 : Nat) : Int) = (65961667157389078532009723308340830699923427756601361611410467883447199852629135538951968843737523463433626534436072757750877762827869354578267043054593362535621260091 : Int) * ((859165191650390625 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS002G015082E0AtanShifted.lo) = q11EdgeS002G015082E0AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS002G015082E0AtanValue_exact : atanI q11EdgeS002G015082E0AtanArgument = q11EdgeS002G015082E0AtanValue := by
  refine q11AtanI082_exact q11EdgeS002G015082E0AtanArgument q11EdgeS002G015082E0AtanMagnitude q11EdgeS002G015082E0AtanPositive q11EdgeS002G015082E0AtanValue
    q11EdgeS002G015082E0AtanMagnitude_exact q11EdgeS002G015082E0AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G015082E0AtanArgument = N3.frac (12027956272611515351929) (840187958450000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (840187958450000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 840187958449999999999 rfl
  have hInt7 : (0 : Int) * 840187958450000000000 ≤ (12027956272611515351929 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 12027956272611515351929 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS002G015082E0AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS002G015082E0AtanPositive.lo = N3.frac (65961667157349105788204903734959285541445822075274677512352613873004146451597628911149097666550265065645786664841865941845536848191514954240534906412780800293341039813) (((859165191650390625 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_4e718146975fe3ed
  have hBridge10 : q11EdgeS002G015082E0AtanPositive.hi = N3.frac (65961667157389078532009723308340830699923427756601361611410467883447199852629135538951968843737523463433626534436072757750877762827869354578267043054593362535621260091) (((859165191650390625 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_82450b27ddd2d733
  have hInt11 : 0 < ((859165191650390625 * 2 ^ 494) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt12 : (1650429275740 : Int) * ((859165191650390625 * 2 ^ 494 : Nat) : Int) ≤ (65961667157349105788204903734959285541445822075274677512352613873004146451597628911149097666550265065645786664841865941845536848191514954240534906412780800293341039813 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 35906180558179231764341628501304917265692124554537091029661230126745445444098570176436348833196500937751612436011730191983325966467070055252272557211384978296052645888 rfl
  have hInt13 : (65961667157349105788204903734959285541445822075274677512352613873004146451597628911149097666550265065645786664841865941845536848191514954240534906412780800293341039813 : Int) * 1099511627776 < ((1650429275740 : Int)+1) * ((859165191650390625 * 2 ^ 494 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 8037308019628227630215886253705450310072126488070291936104621512731076423131536810538397545708185262527888849101945223118378428680911448379552748388615021703947354111 rfl
  have hBridge14 : (rdn q11EdgeS002G015082E0AtanPositive.lo) = N3.frac (1650429275740) 1099511627776 := root129_rdn_cert (1650429275740 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((859165191650390625 * 2 ^ 494) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt16 : ((1650429275742 : Int)-1) * ((859165191650390625 * 2 ^ 494 : Nat) : Int) < (65961667157389078532009723308340830699923427756601361611410467883447199852629135538951968843737523463433626534436072757750877762827869354578267043054593362535621260091 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 35913188587881961132512711662058658408495834491566799083506726407113693374135929665057400572725347253830015886573410960912311393079314262926231825706226466087675887615 rfl
  have hInt17 : (65961667157389078532009723308340830699923427756601361611410467883447199852629135538951968843737523463433626534436072757750877762827869354578267043054593362535621260091 : Int) * 1099511627776 ≤ (1650429275742 : Int) * ((859165191650390625 * 2 ^ 494 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 8030299989925498262044803092951709167268416551040583882259125232362828493094177321917345806179338946449485398540264454189393002068667240705593479893773533912324112384 rfl
  have hBridge18 : (rup q11EdgeS002G015082E0AtanPositive.hi) = N3.frac (1650429275742) 1099511627776 := root129_rup_cert (1650429275742 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS002G015082E0AtanValue.lo = N3.frac (412607318935) (274877906944) := rfl
  have hBridge20 : q11EdgeS002G015082E0AtanValue.hi = N3.frac (825214637871) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1650429275740 : Int) * 274877906944 = (412607318935 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS002G015082E0AtanPositive.lo) = q11EdgeS002G015082E0AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1650429275742 : Int) * 549755813888 = (825214637871 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS002G015082E0AtanPositive.hi) = q11EdgeS002G015082E0AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS002G015082E0 : EV := ⟨⟨((-13343014339 : Rat) / 274877906944), ((-6671507129 : Rat) / 137438953472)⟩, ⟨((480959089373 : Rat) / 549755813888), ((961918178881 : Rat) / 1099511627776)⟩, ⟨((412607318935 : Rat) / 274877906944), ((825214637871 : Rat) / 549755813888)⟩⟩
theorem q11EdgeS002G015082E0AtU_exact : edge q11EdgeS002G015082E0U q11EdgeS002G015082Y = q11EdgeS002G015082E0 := by
  refine q11Edge082_exact q11EdgeS002G015082E0U q11EdgeS002G015082Y q11EdgeS002G015082E0LogArgument q11EdgeS002G015082E0AtanArgument q11EdgeS002G015082E0LogValue q11EdgeS002G015082E0AtanValue q11EdgeS002G015082E0
    q11EdgeS002G015082E0LogArgument_exact q11EdgeS002G015082E0AtanArgument_exact q11EdgeS002G015082E0LogValue_exact q11EdgeS002G015082E0AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G015082E0U = N3.frac (12027956272611515351929) (5026922286208286605000) := rfl
  have hBridge5 : q11EdgeS002G015082Y = N3.frac (168037591690000000) (1005384457241657321) := rfl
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
  have hInt17 : 0 < (5026922286208286605000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5026922286208286604999 rfl
  have hInt18 : (0 : Int) * 5026922286208286605000 ≤ (12027956272611515351929 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 12027956272611515351929 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS002G015082E0U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (1005384457241657321 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1005384457241657320 rfl
  have hInt22 : (0 : Int) * 1005384457241657321 ≤ (168037591690000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 168037591690000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS002G015082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS002G015082E0LogValue.lo = N3.frac (480959089373) (274877906944) := rfl
  have hBridge25 : q11EdgeS002G015082E0LogValue.hi = N3.frac (961918178881) (549755813888) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (480959089373 : Int) * (549755813888 : Int) = (480959089373 : Int) * 2 * 274877906944 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G015082E0LogValue.lo) = N3.frac (480959089373) (549755813888) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (961918178881 : Int) * (1099511627776 : Int) = (961918178881 : Int) * 2 * 549755813888 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G015082E0LogValue.hi) = N3.frac (961918178881) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS002G015082E0AtanValue.lo = N3.frac (412607318935) (274877906944) := rfl
  have hBridge37 : q11EdgeS002G015082E0AtanValue.hi = N3.frac (825214637871) (549755813888) := rfl
  have hInt38 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((480959089373 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (-68796724515 : Int) * 549755813888 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G015082E0LogValue.lo) - (1 : Rat)) = N3.frac (-68796724515) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (5026922286208286605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (552715950561232456004348674048000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (12027956272611515351929 : Int) * (-68796724515 : Int) * (552715950561232456004348674048000 : Int) = (-165496798833064132256670537367887 : Int) * 5026922286208286605000 * 549755813888 := rfl
  have hBridge47 : (q11EdgeS002G015082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G015082E0LogValue.lo) - (1 : Rat))) = N3.frac (-165496798833064132256670537367887) (552715950561232456004348674048000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (1005384457241657321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (2159046681879814281266987008 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (168037591690000000 : Int) * (412607318935 : Int) * (2159046681879814281266987008 : Int) = (541668282714883872266796875 : Int) * 1005384457241657321 * 274877906944 := rfl
  have hBridge52 : (q11EdgeS002G015082Y * q11EdgeS002G015082E0AtanValue.lo) = N3.frac (541668282714883872266796875) (2159046681879814281266987008) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (552715950561232456004348674048000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2159046681879814281266987008 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (552715950561232456004348674048000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-165496798833064132256670537367887 : Int) * 2159046681879814281266987008 + (541668282714883872266796875 : Int) * 552715950561232456004348674048000) * (552715950561232456004348674048000 : Int) = (-26829718458053860956370537367887 : Int) * 552715950561232456004348674048000 * 2159046681879814281266987008 := rfl
  have hBridge57 : ((q11EdgeS002G015082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G015082E0LogValue.lo) - (1 : Rat))) + (q11EdgeS002G015082Y * q11EdgeS002G015082E0AtanValue.lo)) = N3.frac (-26829718458053860956370537367887) (552715950561232456004348674048000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((961918178881 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-137593448895 : Int) * 1099511627776 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G015082E0LogValue.hi) - (1 : Rat)) = N3.frac (-137593448895) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (5026922286208286605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (1105431901122464912008697348096000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (12027956272611515351929 : Int) * (-137593448895 : Int) * (1105431901122464912008697348096000 : Int) = (-330993597341373445152830160233691 : Int) * 5026922286208286605000 * 1099511627776 := rfl
  have hBridge67 : (q11EdgeS002G015082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G015082E0LogValue.hi) - (1 : Rat))) = N3.frac (-330993597341373445152830160233691) (1105431901122464912008697348096000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (1005384457241657321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (4318093363759628562533974016 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (168037591690000000 : Int) * (825214637871 : Int) * (4318093363759628562533974016 : Int) = (1083336565431080538218671875 : Int) * 1005384457241657321 * 549755813888 := rfl
  have hBridge72 : (q11EdgeS002G015082Y * q11EdgeS002G015082E0AtanValue.hi) = N3.frac (1083336565431080538218671875) (4318093363759628562533974016) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (1105431901122464912008697348096000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (4318093363759628562533974016 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (1105431901122464912008697348096000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-330993597341373445152830160233691 : Int) * 4318093363759628562533974016 + (1083336565431080538218671875 : Int) * 1105431901122464912008697348096000) * (1105431901122464912008697348096000 : Int) = (-53659436591016827368850160233691 : Int) * 1105431901122464912008697348096000 * 4318093363759628562533974016 := rfl
  have hBridge77 : ((q11EdgeS002G015082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G015082E0LogValue.hi) - (1 : Rat))) + (q11EdgeS002G015082Y * q11EdgeS002G015082E0AtanValue.hi)) = N3.frac (-53659436591016827368850160233691) (1105431901122464912008697348096000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (552715950561232456004348674048000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-53372057356 : Int) * 552715950561232456004348674048000 ≤ (-26829718458053860956370537367887 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 343565594692302358339134777458688 rfl
  have hInt80 : (-26829718458053860956370537367887 : Int) * 1099511627776 < ((-53372057356 : Int)+1) * 552715950561232456004348674048000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 209150355868930097665213896589311 rfl
  have hBridge81 : (rdn ((q11EdgeS002G015082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G015082E0LogValue.lo) - (1 : Rat))) + (q11EdgeS002G015082Y * q11EdgeS002G015082E0AtanValue.lo))) = N3.frac (-53372057356) 1099511627776 := root129_rdn_cert (-53372057356 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (1105431901122464912008697348096000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-53372057032 : Int)-1) * 1105431901122464912008697348096000 < (-53659436591016827368850160233691 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1073845761937894618631549992566783 rfl
  have hInt84 : (-53659436591016827368850160233691 : Int) * 1099511627776 ≤ (-53372057032 : Int) * 1105431901122464912008697348096000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 31586139184570293377147355529216 rfl
  have hBridge85 : (rup ((q11EdgeS002G015082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G015082E0LogValue.hi) - (1 : Rat))) + (q11EdgeS002G015082Y * q11EdgeS002G015082E0AtanValue.hi))) = N3.frac (-53372057032) 1099511627776 := root129_rup_cert (-53372057032 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS002G015082E0.g.lo = N3.frac (-13343014339) (274877906944) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-53372057356 : Int) * 274877906944 = (-13343014339 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS002G015082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G015082E0LogValue.lo) - (1 : Rat))) + (q11EdgeS002G015082Y * q11EdgeS002G015082E0AtanValue.lo))) = q11EdgeS002G015082E0.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS002G015082E0.g.hi = N3.frac (-6671507129) (137438953472) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-53372057032 : Int) * 137438953472 = (-6671507129 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS002G015082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G015082E0LogValue.hi) - (1 : Rat))) + (q11EdgeS002G015082Y * q11EdgeS002G015082E0AtanValue.hi))) = q11EdgeS002G015082E0.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS002G015082E0.l.lo = N3.frac (480959089373) (549755813888) := rfl
  have hInt97 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (480959089373 : Int) * 549755813888 = (480959089373 : Int) * 549755813888 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G015082E0LogValue.lo) = q11EdgeS002G015082E0.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS002G015082E0.l.hi = N3.frac (961918178881) (1099511627776) := rfl
  have hInt102 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (961918178881 : Int) * 1099511627776 = (961918178881 : Int) * 1099511627776 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G015082E0LogValue.hi) = q11EdgeS002G015082E0.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS002G015082E0.a.lo = N3.frac (412607318935) (274877906944) := rfl
  have hInt107 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (412607318935 : Int) * 274877906944 = (412607318935 : Int) * 274877906944 := rfl
  have hBridge110 : q11EdgeS002G015082E0AtanValue.lo = q11EdgeS002G015082E0.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS002G015082E0.a.hi = N3.frac (825214637871) (549755813888) := rfl
  have hInt112 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (825214637871 : Int) * 549755813888 = (825214637871 : Int) * 549755813888 := rfl
  have hBridge115 : q11EdgeS002G015082E0AtanValue.hi = q11EdgeS002G015082E0.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS002G015082E0_exact : edge (q11EdgeS002G015082X) q11EdgeS002G015082Y = q11EdgeS002G015082E0 := by
  rw [q11EdgeS002G015082E0U_exact]
  exact q11EdgeS002G015082E0AtU_exact

end Li2Lean.P0.Q11Data
end
