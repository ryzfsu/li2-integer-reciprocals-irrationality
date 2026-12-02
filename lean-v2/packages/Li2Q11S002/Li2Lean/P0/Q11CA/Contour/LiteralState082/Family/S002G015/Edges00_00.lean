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
def q11EdgeS002G015082P00U : Rat := ((10771225701059443700679 : Rat) / 5026922286208286605000)
def q11EdgeS002G015082P00LogArgument : Rat := ((116725218908687883360438425455508414545061041 : Rat) / 25269947671577546949142941369822426025000000)
def q11EdgeS002G015082P00AtanArgument : Rat := ((10771225701059443700679 : Rat) / 840187958450000000000)
theorem q11EdgeS002G015082P00U_exact : q11EdgeS002G015082X - pinnedEdge 0 = q11EdgeS002G015082P00U := by
  have hBridge1 : q11EdgeS002G015082X = N3.frac (12027956272611515351929) (5026922286208286605000) := rfl
  have hBridge2 : pinnedEdge 0 = N3.frac (8) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (5026922286208286605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (5026922286208286605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((12027956272611515351929 : Int) * 32 - (8 : Int) * 5026922286208286605000) * (5026922286208286605000 : Int) = (10771225701059443700679 : Int) * 5026922286208286605000 * 32 := rfl
  have hBridge7 : (q11EdgeS002G015082X - pinnedEdge 0) = N3.frac (10771225701059443700679) (5026922286208286605000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS002G015082P00U = N3.frac (10771225701059443700679) (5026922286208286605000) := rfl
  have hInt9 : (5026922286208286605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (5026922286208286605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (10771225701059443700679 : Int) * 5026922286208286605000 = (10771225701059443700679 : Int) * 5026922286208286605000 := rfl
  have hBridge12 : (q11EdgeS002G015082X - pinnedEdge 0) = q11EdgeS002G015082P00U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS002G015082P00LogArgument_exact : q11EdgeS002G015082P00U ^ 2 + q11EdgeS002G015082Y ^ 2 = q11EdgeS002G015082P00LogArgument := by
  have hBridge1 : q11EdgeS002G015082P00U = N3.frac (10771225701059443700679) (5026922286208286605000) := rfl
  have hInt2 : (5026922286208286605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (5026922286208286605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (25269947671577546949142941369822426025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (10771225701059443700679 : Int) * (10771225701059443700679 : Int) * (25269947671577546949142941369822426025000000 : Int) = (116019303103163504434035925455508414545061041 : Int) * 5026922286208286605000 * 5026922286208286605000 := rfl
  have hBridge6 : (q11EdgeS002G015082P00U * q11EdgeS002G015082P00U) = N3.frac (116019303103163504434035925455508414545061041) (25269947671577546949142941369822426025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G015082P00U ^ 2) = (q11EdgeS002G015082P00U * q11EdgeS002G015082P00U) := pow_two q11EdgeS002G015082P00U
  have hBridge8 : (q11EdgeS002G015082P00U ^ 2) = N3.frac (116019303103163504434035925455508414545061041) (25269947671577546949142941369822426025000000) := hBridge7.trans hBridge6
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
  have hInt20 : ((116019303103163504434035925455508414545061041 : Int) * 1010797906863101877965717654792897041 + (28236632220975157056100000000000000 : Int) * 25269947671577546949142941369822426025000000) * (25269947671577546949142941369822426025000000 : Int) = (116725218908687883360438425455508414545061041 : Int) * 25269947671577546949142941369822426025000000 * 1010797906863101877965717654792897041 := rfl
  have hBridge21 : ((q11EdgeS002G015082P00U ^ 2) + (q11EdgeS002G015082Y ^ 2)) = N3.frac (116725218908687883360438425455508414545061041) (25269947671577546949142941369822426025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS002G015082P00LogArgument = N3.frac (116725218908687883360438425455508414545061041) (25269947671577546949142941369822426025000000) := rfl
  have hInt23 : (25269947671577546949142941369822426025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (25269947671577546949142941369822426025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (116725218908687883360438425455508414545061041 : Int) * 25269947671577546949142941369822426025000000 = (116725218908687883360438425455508414545061041 : Int) * 25269947671577546949142941369822426025000000 := rfl
  have hBridge26 : ((q11EdgeS002G015082P00U ^ 2) + (q11EdgeS002G015082Y ^ 2)) = q11EdgeS002G015082P00LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS002G015082P00AtanArgument_exact : q11EdgeS002G015082P00U / q11EdgeS002G015082Y = q11EdgeS002G015082P00AtanArgument := by
  have hBridge1 : q11EdgeS002G015082P00U = N3.frac (10771225701059443700679) (5026922286208286605000) := rfl
  have hBridge2 : q11EdgeS002G015082Y = N3.frac (168037591690000000) (1005384457241657321) := rfl
  have hInt3 : (5026922286208286605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1005384457241657321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (840187958450000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (168037591690000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (10771225701059443700679 : Int) * 1005384457241657321 * (840187958450000000000 : Int) = (10771225701059443700679 : Int) * 5026922286208286605000 * (168037591690000000 : Int) := rfl
  have hBridge8 : (q11EdgeS002G015082P00U / q11EdgeS002G015082Y) = N3.frac (10771225701059443700679) (840187958450000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS002G015082P00AtanArgument = N3.frac (10771225701059443700679) (840187958450000000000) := rfl
  have hInt10 : (840187958450000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (840187958450000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (10771225701059443700679 : Int) * 840187958450000000000 = (10771225701059443700679 : Int) * 840187958450000000000 := rfl
  have hBridge13 : (q11EdgeS002G015082P00U / q11EdgeS002G015082Y) = q11EdgeS002G015082P00AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS002G015082P00LogK : Int := 2
def q11EdgeS002G015082P00LogDown : Rat := ((634848640729 : Rat) / 549755813888)
def q11EdgeS002G015082P00LogUp : Rat := ((1269697281459 : Rat) / 1099511627776)
def q11EdgeS002G015082P00LogY : Rat := ((85092826841 : Rat) / 1184604454617)
theorem q11EdgeS002G015082P00LogK_exact : logRed q11EdgeS002G015082P00LogArgument = q11EdgeS002G015082P00LogK := by
  have hBridge1 : q11EdgeS002G015082P00LogArgument = N3.frac (116725218908687883360438425455508414545061041) (25269947671577546949142941369822426025000000) := rfl
  have hInt2 : (25269947671577546949142941369822426025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (6025690807645233272395187740971454515116561 : Int) * 116725218908687883360438425455508414545061041 + (-27833460034804637021346921281170731671501719 : Int) * 25269947671577546949142941369822426025000000 = 1 := rfl
  have hBridge4 : q11EdgeS002G015082P00LogArgument.num = (116725218908687883360438425455508414545061041 : Int) ∧ q11EdgeS002G015082P00LogArgument.den = (25269947671577546949142941369822426025000000 : Nat) := N3.canonical hInt2 (6025690807645233272395187740971454515116561) (-27833460034804637021346921281170731671501719) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 146 ≤ 116725218908687883360438425455508414545061041 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (116725218908687883360438425455508414545061041 : Nat) < 2 ^ (146 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 116725218908687883360438425455508414545061041 = 146 := N3.log2 hInt5 hInt6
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
  have hInt21 : (116725218908687883360438425455508414545061041 : Int) * 1 * (101079790686310187796571765479289704100000000 : Int) = (116725218908687883360438425455508414545061041 : Int) * 25269947671577546949142941369822426025000000 * (4 : Int) := rfl
  have hBridge22 : (q11EdgeS002G015082P00LogArgument / pow2z (2 : Int)) = N3.frac (116725218908687883360438425455508414545061041) (101079790686310187796571765479289704100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (101079790686310187796571765479289704100000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 101079790686310187796571765479289704099999999 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (116725218908687883360438425455508414545061041 : Int) * 3 ≤ (4 : Int) * 101079790686310187796571765479289704100000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 54143506019177101104971785550633572764816877 rfl
  have hBridge42 : (q11EdgeS002G015082P00LogArgument / pow2z (2 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (101079790686310187796571765479289704100000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 101079790686310187796571765479289704099999999 rfl
  have hInt45 : (2 : Int) * 101079790686310187796571765479289704100000000 ≤ (116725218908687883360438425455508414545061041 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 148016075353443274488171745407945835435183123 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS002G015082P00LogArgument / pow2z (2 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (146 : Int) - 144 = 2 := rfl
  have he : (Nat.log2 q11EdgeS002G015082P00LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS002G015082P00LogArgument.den : Int) = 2 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 116725218908687883360438425455508414545061041 : Int) - (Nat.log2 25269947671577546949142941369822426025000000 : Int)) = 2
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS002G015082P00LogArgument (2) he hBridge42 hBridge46
theorem q11EdgeS002G015082P00LogDown_exact : rdn (q11EdgeS002G015082P00LogArgument / pow2z q11EdgeS002G015082P00LogK) = q11EdgeS002G015082P00LogDown := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS002G015082P00LogK = pow2z (2 : Int) := by simp only [q11EdgeS002G015082P00LogK]
  have hBridge8 : pow2z q11EdgeS002G015082P00LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G015082P00LogArgument = N3.frac (116725218908687883360438425455508414545061041) (25269947671577546949142941369822426025000000) := rfl
  have hInt10 : (25269947671577546949142941369822426025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (101079790686310187796571765479289704100000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (116725218908687883360438425455508414545061041 : Int) * 1 * (101079790686310187796571765479289704100000000 : Int) = (116725218908687883360438425455508414545061041 : Int) * 25269947671577546949142941369822426025000000 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS002G015082P00LogArgument / pow2z q11EdgeS002G015082P00LogK) = N3.frac (116725218908687883360438425455508414545061041) (101079790686310187796571765479289704100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (101079790686310187796571765479289704100000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (1269697281458 : Int) * 101079790686310187796571765479289704100000000 ≤ (116725218908687883360438425455508414545061041 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 49635439727060332350823445525823113391074816 rfl
  have hInt18 : (116725218908687883360438425455508414545061041 : Int) * 1099511627776 < ((1269697281458 : Int)+1) * 101079790686310187796571765479289704100000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 51444350959249855445748319953466590708925183 rfl
  have hBridge19 : (rdn (q11EdgeS002G015082P00LogArgument / pow2z q11EdgeS002G015082P00LogK)) = N3.frac (1269697281458) 1099511627776 := root129_rdn_cert (1269697281458 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS002G015082P00LogDown = N3.frac (634848640729) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1269697281458 : Int) * 549755813888 = (634848640729 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS002G015082P00LogArgument / pow2z q11EdgeS002G015082P00LogK)) = q11EdgeS002G015082P00LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS002G015082P00LogUp_exact : rup (q11EdgeS002G015082P00LogArgument / pow2z q11EdgeS002G015082P00LogK) = q11EdgeS002G015082P00LogUp := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS002G015082P00LogK = pow2z (2 : Int) := by simp only [q11EdgeS002G015082P00LogK]
  have hBridge8 : pow2z q11EdgeS002G015082P00LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G015082P00LogArgument = N3.frac (116725218908687883360438425455508414545061041) (25269947671577546949142941369822426025000000) := rfl
  have hInt10 : (25269947671577546949142941369822426025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (101079790686310187796571765479289704100000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (116725218908687883360438425455508414545061041 : Int) * 1 * (101079790686310187796571765479289704100000000 : Int) = (116725218908687883360438425455508414545061041 : Int) * 25269947671577546949142941369822426025000000 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS002G015082P00LogArgument / pow2z q11EdgeS002G015082P00LogK) = N3.frac (116725218908687883360438425455508414545061041) (101079790686310187796571765479289704100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (101079790686310187796571765479289704100000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((1269697281459 : Int)-1) * 101079790686310187796571765479289704100000000 < (116725218908687883360438425455508414545061041 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 49635439727060332350823445525823113391074815 rfl
  have hInt18 : (116725218908687883360438425455508414545061041 : Int) * 1099511627776 ≤ (1269697281459 : Int) * 101079790686310187796571765479289704100000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 51444350959249855445748319953466590708925184 rfl
  have hBridge19 : (rup (q11EdgeS002G015082P00LogArgument / pow2z q11EdgeS002G015082P00LogK)) = N3.frac (1269697281459) 1099511627776 := root129_rup_cert (1269697281459 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS002G015082P00LogUp = N3.frac (1269697281459) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1269697281459 : Int) * 1099511627776 = (1269697281459 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS002G015082P00LogArgument / pow2z q11EdgeS002G015082P00LogK)) = q11EdgeS002G015082P00LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS002G015082P00LogY_exact : logCoordinate q11EdgeS002G015082P00LogDown = q11EdgeS002G015082P00LogY := by
  have hBridge1 : q11EdgeS002G015082P00LogDown = N3.frac (634848640729) (549755813888) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((634848640729 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (85092826841 : Int) * 549755813888 * 1 := rfl
  have hBridge7 : (q11EdgeS002G015082P00LogDown - (1 : Rat)) = N3.frac (85092826841) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((634848640729 : Int) * 1 + (1 : Int) * 549755813888) * (549755813888 : Int) = (1184604454617 : Int) * 549755813888 * 1 := rfl
  have hBridge13 : (q11EdgeS002G015082P00LogDown + (1 : Rat)) = N3.frac (1184604454617) (549755813888) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1184604454617 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1184604454617 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (85092826841 : Int) * 549755813888 * (1184604454617 : Int) = (85092826841 : Int) * 549755813888 * (1184604454617 : Int) := rfl
  have hBridge19 : ((q11EdgeS002G015082P00LogDown - (1 : Rat)) / (q11EdgeS002G015082P00LogDown + (1 : Rat))) = N3.frac (85092826841) (1184604454617) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS002G015082P00LogDown = ((q11EdgeS002G015082P00LogDown - (1 : Rat)) / (q11EdgeS002G015082P00LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS002G015082P00LogDown = N3.frac (85092826841) (1184604454617) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS002G015082P00LogY = N3.frac (85092826841) (1184604454617) := rfl
  have hInt23 : (1184604454617 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1184604454617 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (85092826841 : Int) * 1184604454617 = (85092826841 : Int) * 1184604454617 := rfl
  have hBridge26 : logCoordinate q11EdgeS002G015082P00LogDown = q11EdgeS002G015082P00LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS002G015082P00LogH0 : Rat := ((63595889771751834758135496203423929087500453368529440194786780675171941108251963461632332625867758653482274895298651450316 : Rat) / 63486356576843953781396239668173608794760878609702518996621543915505536068638084112740003287292193446362626716002277061905)
def q11EdgeS002G015082P00LogH1 : Rat := ((15127245413188682427620002431835102068951286901091650267127218663695006901616699057993065754554731 : Rat) / 45241154716928309744792577683386761012124357498980168750283608600262948691528156338300743493178145)
def q11EdgeS002G015082P00LogH2 : Rat := ((6471740356243320567921758222301407685877047717453864339606749870365795936 : Rat) / 32239400565437105265972477268945019497634813196484161107622913549727392305)
def q11EdgeS002G015082P00LogH3 : Rat := ((659050900763377189784973789337973873588476747895 : Rat) / 4594838285282723405555422109362110675501963086349)
def q11EdgeS002G015082P00LogH4 : Rat := ((52193036887208659357364 : Rat) / 467762571299480004205563)
def q11EdgeS002G015082P00LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS002G015082P00LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS002G015082P00LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS002G015082P00LogP1 : Rat := ((7240789179792410039281 : Rat) / 1403287713898440012616689)
def q11EdgeS002G015082P00LogP2 : Rat := ((52429027946198842117141573150951315962996961 : Rat) / 1969216407978310030952323761155190289500841322721)
def q11EdgeS002G015082P00LogP3 : Rat := ((379627538259870458278440224519126093364661826843442083208493625041 : Rat) / 2763377191323180451369069480195287385511555416841499523510535447119490769)
def q11EdgeS002G015082P00LogP4 : Rat := ((2748802971383299176748954226926808985317998223781250914875571402479847135270576895235521 : Rat) / 3877813261450997978125078087147436658182087785626871607167166451451109887845270543282920870843841)
def q11EdgeS002G015082P00LogP5 : Rat := ((19903502812573418410853005785452962706725275108664320812297676808325799624907718349379410271344369217356500401 : Rat) / 5441687706586624609833963400129166468122361023688787342567560907043331663026121495377714567482188009688225147085909462449)
def q11EdgeS002G015082P00LogP6 : Rat := ((144117067805249408617884616914572686891514624969428666612801734358880694938104555486385035421383585386704253569073592488737102251681 : Rat) / 7636253501525189456885188253078882256881221583524684409346177174892504590943801044561546859129391439755670533799842662998304729341855529876211361)
theorem q11EdgeS002G015082P00LogH6_exact : hsum (q11EdgeS002G015082P00LogY ^ 2) 6 0 = q11EdgeS002G015082P00LogH6 := by
  have hBridge1 : q11EdgeS002G015082P00LogY = N3.frac (85092826841) (1184604454617) := rfl
  have hInt2 : (1184604454617 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1184604454617 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1403287713898440012616689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (85092826841 : Int) * (85092826841 : Int) * (1403287713898440012616689 : Int) = (7240789179792410039281 : Int) * 1184604454617 * 1184604454617 := rfl
  have hBridge6 : (q11EdgeS002G015082P00LogY * q11EdgeS002G015082P00LogY) = N3.frac (7240789179792410039281) (1403287713898440012616689) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G015082P00LogY ^ 2) = (q11EdgeS002G015082P00LogY * q11EdgeS002G015082P00LogY) := pow_two q11EdgeS002G015082P00LogY
  have hBridge8 : (q11EdgeS002G015082P00LogY ^ 2) = N3.frac (7240789179792410039281) (1403287713898440012616689) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G015082P00LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS002G015082P00LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS002G015082P00LogH5_exact : hsum (q11EdgeS002G015082P00LogY ^ 2) 5 1 = q11EdgeS002G015082P00LogH5 := by
  have hBridge1 : q11EdgeS002G015082P00LogY = N3.frac (85092826841) (1184604454617) := rfl
  have hInt2 : (1184604454617 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1184604454617 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1403287713898440012616689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (85092826841 : Int) * (85092826841 : Int) * (1403287713898440012616689 : Int) = (7240789179792410039281 : Int) * 1184604454617 * 1184604454617 := rfl
  have hBridge6 : (q11EdgeS002G015082P00LogY * q11EdgeS002G015082P00LogY) = N3.frac (7240789179792410039281) (1403287713898440012616689) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G015082P00LogY ^ 2) = (q11EdgeS002G015082P00LogY * q11EdgeS002G015082P00LogY) := pow_two q11EdgeS002G015082P00LogY
  have hBridge8 : (q11EdgeS002G015082P00LogY ^ 2) = N3.frac (7240789179792410039281) (1403287713898440012616689) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G015082P00LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G015082P00LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (1403287713898440012616689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (7240789179792410039281 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 1403287713898440012616689 * 1 := rfl
  have hBridge23 : ((q11EdgeS002G015082P00LogY ^ 2) * q11EdgeS002G015082P00LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS002G015082P00LogY ^ 2) * q11EdgeS002G015082P00LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS002G015082P00LogY ^ 2) * q11EdgeS002G015082P00LogH6)) = q11EdgeS002G015082P00LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G015082P00LogY ^ 2) 5 0 q11EdgeS002G015082P00LogH6 q11EdgeS002G015082P00LogH5 q11EdgeS002G015082P00LogH6_exact hBridge32
theorem q11EdgeS002G015082P00LogH4_exact : hsum (q11EdgeS002G015082P00LogY ^ 2) 4 2 = q11EdgeS002G015082P00LogH4 := by
  have hBridge1 : q11EdgeS002G015082P00LogY = N3.frac (85092826841) (1184604454617) := rfl
  have hInt2 : (1184604454617 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1184604454617 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1403287713898440012616689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (85092826841 : Int) * (85092826841 : Int) * (1403287713898440012616689 : Int) = (7240789179792410039281 : Int) * 1184604454617 * 1184604454617 := rfl
  have hBridge6 : (q11EdgeS002G015082P00LogY * q11EdgeS002G015082P00LogY) = N3.frac (7240789179792410039281) (1403287713898440012616689) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G015082P00LogY ^ 2) = (q11EdgeS002G015082P00LogY * q11EdgeS002G015082P00LogY) := pow_two q11EdgeS002G015082P00LogY
  have hBridge8 : (q11EdgeS002G015082P00LogY ^ 2) = N3.frac (7240789179792410039281) (1403287713898440012616689) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G015082P00LogH4 = N3.frac (52193036887208659357364) (467762571299480004205563) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G015082P00LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (1403287713898440012616689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1403287713898440012616689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (7240789179792410039281 : Int) * (1 : Int) * (1403287713898440012616689 : Int) = (658253561799310003571 : Int) * 1403287713898440012616689 * 11 := rfl
  have hBridge23 : ((q11EdgeS002G015082P00LogY ^ 2) * q11EdgeS002G015082P00LogH5) = N3.frac (658253561799310003571) (1403287713898440012616689) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1403287713898440012616689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (467762571299480004205563 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1403287713898440012616689 + (658253561799310003571 : Int) * 9) * (467762571299480004205563 : Int) = (52193036887208659357364 : Int) * 9 * 1403287713898440012616689 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS002G015082P00LogY ^ 2) * q11EdgeS002G015082P00LogH5)) = N3.frac (52193036887208659357364) (467762571299480004205563) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (467762571299480004205563 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (467762571299480004205563 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (52193036887208659357364 : Int) * 467762571299480004205563 = (52193036887208659357364 : Int) * 467762571299480004205563 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS002G015082P00LogY ^ 2) * q11EdgeS002G015082P00LogH5)) = q11EdgeS002G015082P00LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G015082P00LogY ^ 2) 4 1 q11EdgeS002G015082P00LogH5 q11EdgeS002G015082P00LogH4 q11EdgeS002G015082P00LogH5_exact hBridge32
theorem q11EdgeS002G015082P00LogH3_exact : hsum (q11EdgeS002G015082P00LogY ^ 2) 3 3 = q11EdgeS002G015082P00LogH3 := by
  have hBridge1 : q11EdgeS002G015082P00LogY = N3.frac (85092826841) (1184604454617) := rfl
  have hInt2 : (1184604454617 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1184604454617 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1403287713898440012616689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (85092826841 : Int) * (85092826841 : Int) * (1403287713898440012616689 : Int) = (7240789179792410039281 : Int) * 1184604454617 * 1184604454617 := rfl
  have hBridge6 : (q11EdgeS002G015082P00LogY * q11EdgeS002G015082P00LogY) = N3.frac (7240789179792410039281) (1403287713898440012616689) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G015082P00LogY ^ 2) = (q11EdgeS002G015082P00LogY * q11EdgeS002G015082P00LogY) := pow_two q11EdgeS002G015082P00LogY
  have hBridge8 : (q11EdgeS002G015082P00LogY ^ 2) = N3.frac (7240789179792410039281) (1403287713898440012616689) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G015082P00LogH3 = N3.frac (659050900763377189784973789337973873588476747895) (4594838285282723405555422109362110675501963086349) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G015082P00LogH4 = N3.frac (52193036887208659357364) (467762571299480004205563) := rfl
  have hInt19 : (1403287713898440012616689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (467762571299480004205563 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (656405469326103343650774587051730096500280440907 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (7240789179792410039281 : Int) * (52193036887208659357364 : Int) * (656405469326103343650774587051730096500280440907 : Int) = (377918776753406590599886040891968155456615284 : Int) * 1403287713898440012616689 * 467762571299480004205563 := rfl
  have hBridge23 : ((q11EdgeS002G015082P00LogY ^ 2) * q11EdgeS002G015082P00LogH4) = N3.frac (377918776753406590599886040891968155456615284) (656405469326103343650774587051730096500280440907) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (656405469326103343650774587051730096500280440907 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (4594838285282723405555422109362110675501963086349 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 656405469326103343650774587051730096500280440907 + (377918776753406590599886040891968155456615284 : Int) * 7) * (4594838285282723405555422109362110675501963086349 : Int) = (659050900763377189784973789337973873588476747895 : Int) * 7 * 656405469326103343650774587051730096500280440907 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS002G015082P00LogY ^ 2) * q11EdgeS002G015082P00LogH4)) = N3.frac (659050900763377189784973789337973873588476747895) (4594838285282723405555422109362110675501963086349) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (4594838285282723405555422109362110675501963086349 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (4594838285282723405555422109362110675501963086349 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (659050900763377189784973789337973873588476747895 : Int) * 4594838285282723405555422109362110675501963086349 = (659050900763377189784973789337973873588476747895 : Int) * 4594838285282723405555422109362110675501963086349 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS002G015082P00LogY ^ 2) * q11EdgeS002G015082P00LogH4)) = q11EdgeS002G015082P00LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G015082P00LogY ^ 2) 3 2 q11EdgeS002G015082P00LogH4 q11EdgeS002G015082P00LogH3 q11EdgeS002G015082P00LogH4_exact hBridge32
theorem q11EdgeS002G015082P00LogH2_exact : hsum (q11EdgeS002G015082P00LogY ^ 2) 2 4 = q11EdgeS002G015082P00LogH2 := by
  have hBridge1 : q11EdgeS002G015082P00LogY = N3.frac (85092826841) (1184604454617) := rfl
  have hInt2 : (1184604454617 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1184604454617 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1403287713898440012616689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (85092826841 : Int) * (85092826841 : Int) * (1403287713898440012616689 : Int) = (7240789179792410039281 : Int) * 1184604454617 * 1184604454617 := rfl
  have hBridge6 : (q11EdgeS002G015082P00LogY * q11EdgeS002G015082P00LogY) = N3.frac (7240789179792410039281) (1403287713898440012616689) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G015082P00LogY ^ 2) = (q11EdgeS002G015082P00LogY * q11EdgeS002G015082P00LogY) := pow_two q11EdgeS002G015082P00LogY
  have hBridge8 : (q11EdgeS002G015082P00LogY ^ 2) = N3.frac (7240789179792410039281) (1403287713898440012616689) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G015082P00LogH2 = N3.frac (6471740356243320567921758222301407685877047717453864339606749870365795936) (32239400565437105265972477268945019497634813196484161107622913549727392305) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G015082P00LogH3 = N3.frac (659050900763377189784973789337973873588476747895) (4594838285282723405555422109362110675501963086349) := rfl
  have hInt19 : (1403287713898440012616689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (4594838285282723405555422109362110675501963086349 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (6447880113087421053194495453789003899526962639296832221524582709945478461 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (7240789179792410039281 : Int) * (659050900763377189784973789337973873588476747895 : Int) * (6447880113087421053194495453789003899526962639296832221524582709945478461 : Int) = (4772048631179902945452553702480757270017015631406423616433432084063495 : Int) * 1403287713898440012616689 * 4594838285282723405555422109362110675501963086349 := rfl
  have hBridge23 : ((q11EdgeS002G015082P00LogY ^ 2) * q11EdgeS002G015082P00LogH3) = N3.frac (4772048631179902945452553702480757270017015631406423616433432084063495) (6447880113087421053194495453789003899526962639296832221524582709945478461) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (6447880113087421053194495453789003899526962639296832221524582709945478461 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (32239400565437105265972477268945019497634813196484161107622913549727392305 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 6447880113087421053194495453789003899526962639296832221524582709945478461 + (4772048631179902945452553702480757270017015631406423616433432084063495 : Int) * 5) * (32239400565437105265972477268945019497634813196484161107622913549727392305 : Int) = (6471740356243320567921758222301407685877047717453864339606749870365795936 : Int) * 5 * 6447880113087421053194495453789003899526962639296832221524582709945478461 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS002G015082P00LogY ^ 2) * q11EdgeS002G015082P00LogH3)) = N3.frac (6471740356243320567921758222301407685877047717453864339606749870365795936) (32239400565437105265972477268945019497634813196484161107622913549727392305) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (32239400565437105265972477268945019497634813196484161107622913549727392305 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (32239400565437105265972477268945019497634813196484161107622913549727392305 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (6471740356243320567921758222301407685877047717453864339606749870365795936 : Int) * 32239400565437105265972477268945019497634813196484161107622913549727392305 = (6471740356243320567921758222301407685877047717453864339606749870365795936 : Int) * 32239400565437105265972477268945019497634813196484161107622913549727392305 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS002G015082P00LogY ^ 2) * q11EdgeS002G015082P00LogH3)) = q11EdgeS002G015082P00LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G015082P00LogY ^ 2) 2 3 q11EdgeS002G015082P00LogH3 q11EdgeS002G015082P00LogH2 q11EdgeS002G015082P00LogH3_exact hBridge32
theorem q11EdgeS002G015082P00LogH1_exact : hsum (q11EdgeS002G015082P00LogY ^ 2) 1 5 = q11EdgeS002G015082P00LogH1 := by
  have hBridge1 : q11EdgeS002G015082P00LogY = N3.frac (85092826841) (1184604454617) := rfl
  have hInt2 : (1184604454617 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1184604454617 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1403287713898440012616689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (85092826841 : Int) * (85092826841 : Int) * (1403287713898440012616689 : Int) = (7240789179792410039281 : Int) * 1184604454617 * 1184604454617 := rfl
  have hBridge6 : (q11EdgeS002G015082P00LogY * q11EdgeS002G015082P00LogY) = N3.frac (7240789179792410039281) (1403287713898440012616689) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G015082P00LogY ^ 2) = (q11EdgeS002G015082P00LogY * q11EdgeS002G015082P00LogY) := pow_two q11EdgeS002G015082P00LogY
  have hBridge8 : (q11EdgeS002G015082P00LogY ^ 2) = N3.frac (7240789179792410039281) (1403287713898440012616689) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G015082P00LogH1 = N3.frac (15127245413188682427620002431835102068951286901091650267127218663695006901616699057993065754554731) (45241154716928309744792577683386761012124357498980168750283608600262948691528156338300743493178145) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G015082P00LogH2 = N3.frac (6471740356243320567921758222301407685877047717453864339606749870365795936) (32239400565437105265972477268945019497634813196484161107622913549727392305) := rfl
  have hInt19 : (1403287713898440012616689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (32239400565437105265972477268945019497634813196484161107622913549727392305 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (45241154716928309744792577683386761012124357498980168750283608600262948691528156338300743493178145 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (7240789179792410039281 : Int) * (6471740356243320567921758222301407685877047717453864339606749870365795936 : Int) * (45241154716928309744792577683386761012124357498980168750283608600262948691528156338300743493178145 : Int) = (46860507545912512689143204039515064909834401431594017032682463607357337773980278559484590162016 : Int) * 1403287713898440012616689 * 32239400565437105265972477268945019497634813196484161107622913549727392305 := rfl
  have hBridge23 : ((q11EdgeS002G015082P00LogY ^ 2) * q11EdgeS002G015082P00LogH2) = N3.frac (46860507545912512689143204039515064909834401431594017032682463607357337773980278559484590162016) (45241154716928309744792577683386761012124357498980168750283608600262948691528156338300743493178145) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (45241154716928309744792577683386761012124357498980168750283608600262948691528156338300743493178145 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (45241154716928309744792577683386761012124357498980168750283608600262948691528156338300743493178145 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 45241154716928309744792577683386761012124357498980168750283608600262948691528156338300743493178145 + (46860507545912512689143204039515064909834401431594017032682463607357337773980278559484590162016 : Int) * 3) * (45241154716928309744792577683386761012124357498980168750283608600262948691528156338300743493178145 : Int) = (15127245413188682427620002431835102068951286901091650267127218663695006901616699057993065754554731 : Int) * 3 * 45241154716928309744792577683386761012124357498980168750283608600262948691528156338300743493178145 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS002G015082P00LogY ^ 2) * q11EdgeS002G015082P00LogH2)) = N3.frac (15127245413188682427620002431835102068951286901091650267127218663695006901616699057993065754554731) (45241154716928309744792577683386761012124357498980168750283608600262948691528156338300743493178145) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (45241154716928309744792577683386761012124357498980168750283608600262948691528156338300743493178145 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (45241154716928309744792577683386761012124357498980168750283608600262948691528156338300743493178145 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (15127245413188682427620002431835102068951286901091650267127218663695006901616699057993065754554731 : Int) * 45241154716928309744792577683386761012124357498980168750283608600262948691528156338300743493178145 = (15127245413188682427620002431835102068951286901091650267127218663695006901616699057993065754554731 : Int) * 45241154716928309744792577683386761012124357498980168750283608600262948691528156338300743493178145 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS002G015082P00LogY ^ 2) * q11EdgeS002G015082P00LogH2)) = q11EdgeS002G015082P00LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G015082P00LogY ^ 2) 1 4 q11EdgeS002G015082P00LogH2 q11EdgeS002G015082P00LogH1 q11EdgeS002G015082P00LogH2_exact hBridge32
theorem q11EdgeS002G015082P00LogH0_exact : hsum (q11EdgeS002G015082P00LogY ^ 2) 0 6 = q11EdgeS002G015082P00LogH0 := by
  have hBridge1 : q11EdgeS002G015082P00LogY = N3.frac (85092826841) (1184604454617) := rfl
  have hInt2 : (1184604454617 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1184604454617 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1403287713898440012616689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (85092826841 : Int) * (85092826841 : Int) * (1403287713898440012616689 : Int) = (7240789179792410039281 : Int) * 1184604454617 * 1184604454617 := rfl
  have hBridge6 : (q11EdgeS002G015082P00LogY * q11EdgeS002G015082P00LogY) = N3.frac (7240789179792410039281) (1403287713898440012616689) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G015082P00LogY ^ 2) = (q11EdgeS002G015082P00LogY * q11EdgeS002G015082P00LogY) := pow_two q11EdgeS002G015082P00LogY
  have hBridge8 : (q11EdgeS002G015082P00LogY ^ 2) = N3.frac (7240789179792410039281) (1403287713898440012616689) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G015082P00LogH0 = N3.frac (63595889771751834758135496203423929087500453368529440194786780675171941108251963461632332625867758653482274895298651450316) (63486356576843953781396239668173608794760878609702518996621543915505536068638084112740003287292193446362626716002277061905) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G015082P00LogH1 = N3.frac (15127245413188682427620002431835102068951286901091650267127218663695006901616699057993065754554731) (45241154716928309744792577683386761012124357498980168750283608600262948691528156338300743493178145) := rfl
  have hInt19 : (1403287713898440012616689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (45241154716928309744792577683386761012124357498980168750283608600262948691528156338300743493178145 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (63486356576843953781396239668173608794760878609702518996621543915505536068638084112740003287292193446362626716002277061905 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (7240789179792410039281 : Int) * (15127245413188682427620002431835102068951286901091650267127218663695006901616699057993065754554731 : Int) * (63486356576843953781396239668173608794760878609702518996621543915505536068638084112740003287292193446362626716002277061905 : Int) = (109533194907880976739256535250320292739574758826921198165236759666405039613879348892329338575565207119648179296374388411 : Int) * 1403287713898440012616689 * 45241154716928309744792577683386761012124357498980168750283608600262948691528156338300743493178145 := rfl
  have hBridge23 : ((q11EdgeS002G015082P00LogY ^ 2) * q11EdgeS002G015082P00LogH1) = N3.frac (109533194907880976739256535250320292739574758826921198165236759666405039613879348892329338575565207119648179296374388411) (63486356576843953781396239668173608794760878609702518996621543915505536068638084112740003287292193446362626716002277061905) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (63486356576843953781396239668173608794760878609702518996621543915505536068638084112740003287292193446362626716002277061905 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (63486356576843953781396239668173608794760878609702518996621543915505536068638084112740003287292193446362626716002277061905 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 63486356576843953781396239668173608794760878609702518996621543915505536068638084112740003287292193446362626716002277061905 + (109533194907880976739256535250320292739574758826921198165236759666405039613879348892329338575565207119648179296374388411 : Int) * 1) * (63486356576843953781396239668173608794760878609702518996621543915505536068638084112740003287292193446362626716002277061905 : Int) = (63595889771751834758135496203423929087500453368529440194786780675171941108251963461632332625867758653482274895298651450316 : Int) * 1 * 63486356576843953781396239668173608794760878609702518996621543915505536068638084112740003287292193446362626716002277061905 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS002G015082P00LogY ^ 2) * q11EdgeS002G015082P00LogH1)) = N3.frac (63595889771751834758135496203423929087500453368529440194786780675171941108251963461632332625867758653482274895298651450316) (63486356576843953781396239668173608794760878609702518996621543915505536068638084112740003287292193446362626716002277061905) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (63486356576843953781396239668173608794760878609702518996621543915505536068638084112740003287292193446362626716002277061905 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (63486356576843953781396239668173608794760878609702518996621543915505536068638084112740003287292193446362626716002277061905 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (63595889771751834758135496203423929087500453368529440194786780675171941108251963461632332625867758653482274895298651450316 : Int) * 63486356576843953781396239668173608794760878609702518996621543915505536068638084112740003287292193446362626716002277061905 = (63595889771751834758135496203423929087500453368529440194786780675171941108251963461632332625867758653482274895298651450316 : Int) * 63486356576843953781396239668173608794760878609702518996621543915505536068638084112740003287292193446362626716002277061905 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS002G015082P00LogY ^ 2) * q11EdgeS002G015082P00LogH1)) = q11EdgeS002G015082P00LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G015082P00LogY ^ 2) 0 5 q11EdgeS002G015082P00LogH1 q11EdgeS002G015082P00LogH0 q11EdgeS002G015082P00LogH1_exact hBridge32
theorem q11EdgeS002G015082P00LogP0_exact : (q11EdgeS002G015082P00LogY ^ 2) ^ (0 : Nat) = q11EdgeS002G015082P00LogP0 := by
  have hBridge1 : q11EdgeS002G015082P00LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS002G015082P00LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS002G015082P00LogP1_exact : (q11EdgeS002G015082P00LogY ^ 2) ^ (1 : Nat) = q11EdgeS002G015082P00LogP1 := by
  have hBridge1 : q11EdgeS002G015082P00LogP1 = N3.frac (7240789179792410039281) (1403287713898440012616689) := rfl
  have hBridge2 : q11EdgeS002G015082P00LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS002G015082P00LogY = N3.frac (85092826841) (1184604454617) := rfl
  have hInt4 : (1184604454617 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1184604454617 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1403287713898440012616689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (85092826841 : Int) * (85092826841 : Int) * (1403287713898440012616689 : Int) = (7240789179792410039281 : Int) * 1184604454617 * 1184604454617 := rfl
  have hBridge8 : (q11EdgeS002G015082P00LogY * q11EdgeS002G015082P00LogY) = N3.frac (7240789179792410039281) (1403287713898440012616689) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G015082P00LogY ^ 2) = (q11EdgeS002G015082P00LogY * q11EdgeS002G015082P00LogY) := pow_two q11EdgeS002G015082P00LogY
  have hBridge10 : (q11EdgeS002G015082P00LogY ^ 2) = N3.frac (7240789179792410039281) (1403287713898440012616689) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1403287713898440012616689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1403287713898440012616689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (7240789179792410039281 : Int) * (1403287713898440012616689 : Int) = (7240789179792410039281 : Int) * 1 * 1403287713898440012616689 := rfl
  have hBridge15 : (q11EdgeS002G015082P00LogP0 * (q11EdgeS002G015082P00LogY ^ 2)) = N3.frac (7240789179792410039281) (1403287713898440012616689) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1403287713898440012616689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1403287713898440012616689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (7240789179792410039281 : Int) * 1403287713898440012616689 = (7240789179792410039281 : Int) * 1403287713898440012616689 := rfl
  have hBridge19 : (q11EdgeS002G015082P00LogP0 * (q11EdgeS002G015082P00LogY ^ 2)) = q11EdgeS002G015082P00LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G015082P00LogY ^ 2) 0 q11EdgeS002G015082P00LogP0 q11EdgeS002G015082P00LogP1 q11EdgeS002G015082P00LogP0_exact hBridge19
theorem q11EdgeS002G015082P00LogP2_exact : (q11EdgeS002G015082P00LogY ^ 2) ^ (2 : Nat) = q11EdgeS002G015082P00LogP2 := by
  have hBridge1 : q11EdgeS002G015082P00LogP2 = N3.frac (52429027946198842117141573150951315962996961) (1969216407978310030952323761155190289500841322721) := rfl
  have hBridge2 : q11EdgeS002G015082P00LogP1 = N3.frac (7240789179792410039281) (1403287713898440012616689) := rfl
  have hBridge3 : q11EdgeS002G015082P00LogY = N3.frac (85092826841) (1184604454617) := rfl
  have hInt4 : (1184604454617 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1184604454617 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1403287713898440012616689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (85092826841 : Int) * (85092826841 : Int) * (1403287713898440012616689 : Int) = (7240789179792410039281 : Int) * 1184604454617 * 1184604454617 := rfl
  have hBridge8 : (q11EdgeS002G015082P00LogY * q11EdgeS002G015082P00LogY) = N3.frac (7240789179792410039281) (1403287713898440012616689) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G015082P00LogY ^ 2) = (q11EdgeS002G015082P00LogY * q11EdgeS002G015082P00LogY) := pow_two q11EdgeS002G015082P00LogY
  have hBridge10 : (q11EdgeS002G015082P00LogY ^ 2) = N3.frac (7240789179792410039281) (1403287713898440012616689) := hBridge9.trans hBridge8
  have hInt11 : (1403287713898440012616689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1403287713898440012616689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1969216407978310030952323761155190289500841322721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7240789179792410039281 : Int) * (7240789179792410039281 : Int) * (1969216407978310030952323761155190289500841322721 : Int) = (52429027946198842117141573150951315962996961 : Int) * 1403287713898440012616689 * 1403287713898440012616689 := rfl
  have hBridge15 : (q11EdgeS002G015082P00LogP1 * (q11EdgeS002G015082P00LogY ^ 2)) = N3.frac (52429027946198842117141573150951315962996961) (1969216407978310030952323761155190289500841322721) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1969216407978310030952323761155190289500841322721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1969216407978310030952323761155190289500841322721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (52429027946198842117141573150951315962996961 : Int) * 1969216407978310030952323761155190289500841322721 = (52429027946198842117141573150951315962996961 : Int) * 1969216407978310030952323761155190289500841322721 := rfl
  have hBridge19 : (q11EdgeS002G015082P00LogP1 * (q11EdgeS002G015082P00LogY ^ 2)) = q11EdgeS002G015082P00LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G015082P00LogY ^ 2) 1 q11EdgeS002G015082P00LogP1 q11EdgeS002G015082P00LogP2 q11EdgeS002G015082P00LogP1_exact hBridge19
theorem q11EdgeS002G015082P00LogP3_exact : (q11EdgeS002G015082P00LogY ^ 2) ^ (3 : Nat) = q11EdgeS002G015082P00LogP3 := by
  have hBridge1 : q11EdgeS002G015082P00LogP3 = N3.frac (379627538259870458278440224519126093364661826843442083208493625041) (2763377191323180451369069480195287385511555416841499523510535447119490769) := rfl
  have hBridge2 : q11EdgeS002G015082P00LogP2 = N3.frac (52429027946198842117141573150951315962996961) (1969216407978310030952323761155190289500841322721) := rfl
  have hBridge3 : q11EdgeS002G015082P00LogY = N3.frac (85092826841) (1184604454617) := rfl
  have hInt4 : (1184604454617 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1184604454617 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1403287713898440012616689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (85092826841 : Int) * (85092826841 : Int) * (1403287713898440012616689 : Int) = (7240789179792410039281 : Int) * 1184604454617 * 1184604454617 := rfl
  have hBridge8 : (q11EdgeS002G015082P00LogY * q11EdgeS002G015082P00LogY) = N3.frac (7240789179792410039281) (1403287713898440012616689) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G015082P00LogY ^ 2) = (q11EdgeS002G015082P00LogY * q11EdgeS002G015082P00LogY) := pow_two q11EdgeS002G015082P00LogY
  have hBridge10 : (q11EdgeS002G015082P00LogY ^ 2) = N3.frac (7240789179792410039281) (1403287713898440012616689) := hBridge9.trans hBridge8
  have hInt11 : (1969216407978310030952323761155190289500841322721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1403287713898440012616689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2763377191323180451369069480195287385511555416841499523510535447119490769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (52429027946198842117141573150951315962996961 : Int) * (7240789179792410039281 : Int) * (2763377191323180451369069480195287385511555416841499523510535447119490769 : Int) = (379627538259870458278440224519126093364661826843442083208493625041 : Int) * 1969216407978310030952323761155190289500841322721 * 1403287713898440012616689 := rfl
  have hBridge15 : (q11EdgeS002G015082P00LogP2 * (q11EdgeS002G015082P00LogY ^ 2)) = N3.frac (379627538259870458278440224519126093364661826843442083208493625041) (2763377191323180451369069480195287385511555416841499523510535447119490769) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (2763377191323180451369069480195287385511555416841499523510535447119490769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2763377191323180451369069480195287385511555416841499523510535447119490769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (379627538259870458278440224519126093364661826843442083208493625041 : Int) * 2763377191323180451369069480195287385511555416841499523510535447119490769 = (379627538259870458278440224519126093364661826843442083208493625041 : Int) * 2763377191323180451369069480195287385511555416841499523510535447119490769 := rfl
  have hBridge19 : (q11EdgeS002G015082P00LogP2 * (q11EdgeS002G015082P00LogY ^ 2)) = q11EdgeS002G015082P00LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G015082P00LogY ^ 2) 2 q11EdgeS002G015082P00LogP2 q11EdgeS002G015082P00LogP3 q11EdgeS002G015082P00LogP2_exact hBridge19
theorem q11EdgeS002G015082P00LogP4_exact : (q11EdgeS002G015082P00LogY ^ 2) ^ (4 : Nat) = q11EdgeS002G015082P00LogP4 := by
  have hBridge1 : q11EdgeS002G015082P00LogP4 = N3.frac (2748802971383299176748954226926808985317998223781250914875571402479847135270576895235521) (3877813261450997978125078087147436658182087785626871607167166451451109887845270543282920870843841) := rfl
  have hBridge2 : q11EdgeS002G015082P00LogP3 = N3.frac (379627538259870458278440224519126093364661826843442083208493625041) (2763377191323180451369069480195287385511555416841499523510535447119490769) := rfl
  have hBridge3 : q11EdgeS002G015082P00LogY = N3.frac (85092826841) (1184604454617) := rfl
  have hInt4 : (1184604454617 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1184604454617 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1403287713898440012616689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (85092826841 : Int) * (85092826841 : Int) * (1403287713898440012616689 : Int) = (7240789179792410039281 : Int) * 1184604454617 * 1184604454617 := rfl
  have hBridge8 : (q11EdgeS002G015082P00LogY * q11EdgeS002G015082P00LogY) = N3.frac (7240789179792410039281) (1403287713898440012616689) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G015082P00LogY ^ 2) = (q11EdgeS002G015082P00LogY * q11EdgeS002G015082P00LogY) := pow_two q11EdgeS002G015082P00LogY
  have hBridge10 : (q11EdgeS002G015082P00LogY ^ 2) = N3.frac (7240789179792410039281) (1403287713898440012616689) := hBridge9.trans hBridge8
  have hInt11 : (2763377191323180451369069480195287385511555416841499523510535447119490769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1403287713898440012616689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (3877813261450997978125078087147436658182087785626871607167166451451109887845270543282920870843841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (379627538259870458278440224519126093364661826843442083208493625041 : Int) * (7240789179792410039281 : Int) * (3877813261450997978125078087147436658182087785626871607167166451451109887845270543282920870843841 : Int) = (2748802971383299176748954226926808985317998223781250914875571402479847135270576895235521 : Int) * 2763377191323180451369069480195287385511555416841499523510535447119490769 * 1403287713898440012616689 := rfl
  have hBridge15 : (q11EdgeS002G015082P00LogP3 * (q11EdgeS002G015082P00LogY ^ 2)) = N3.frac (2748802971383299176748954226926808985317998223781250914875571402479847135270576895235521) (3877813261450997978125078087147436658182087785626871607167166451451109887845270543282920870843841) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (3877813261450997978125078087147436658182087785626871607167166451451109887845270543282920870843841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (3877813261450997978125078087147436658182087785626871607167166451451109887845270543282920870843841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (2748802971383299176748954226926808985317998223781250914875571402479847135270576895235521 : Int) * 3877813261450997978125078087147436658182087785626871607167166451451109887845270543282920870843841 = (2748802971383299176748954226926808985317998223781250914875571402479847135270576895235521 : Int) * 3877813261450997978125078087147436658182087785626871607167166451451109887845270543282920870843841 := rfl
  have hBridge19 : (q11EdgeS002G015082P00LogP3 * (q11EdgeS002G015082P00LogY ^ 2)) = q11EdgeS002G015082P00LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G015082P00LogY ^ 2) 3 q11EdgeS002G015082P00LogP3 q11EdgeS002G015082P00LogP4 q11EdgeS002G015082P00LogP3_exact hBridge19
theorem q11EdgeS002G015082P00LogP5_exact : (q11EdgeS002G015082P00LogY ^ 2) ^ (5 : Nat) = q11EdgeS002G015082P00LogP5 := by
  have hBridge1 : q11EdgeS002G015082P00LogP5 = N3.frac (19903502812573418410853005785452962706725275108664320812297676808325799624907718349379410271344369217356500401) (5441687706586624609833963400129166468122361023688787342567560907043331663026121495377714567482188009688225147085909462449) := rfl
  have hBridge2 : q11EdgeS002G015082P00LogP4 = N3.frac (2748802971383299176748954226926808985317998223781250914875571402479847135270576895235521) (3877813261450997978125078087147436658182087785626871607167166451451109887845270543282920870843841) := rfl
  have hBridge3 : q11EdgeS002G015082P00LogY = N3.frac (85092826841) (1184604454617) := rfl
  have hInt4 : (1184604454617 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1184604454617 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1403287713898440012616689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (85092826841 : Int) * (85092826841 : Int) * (1403287713898440012616689 : Int) = (7240789179792410039281 : Int) * 1184604454617 * 1184604454617 := rfl
  have hBridge8 : (q11EdgeS002G015082P00LogY * q11EdgeS002G015082P00LogY) = N3.frac (7240789179792410039281) (1403287713898440012616689) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G015082P00LogY ^ 2) = (q11EdgeS002G015082P00LogY * q11EdgeS002G015082P00LogY) := pow_two q11EdgeS002G015082P00LogY
  have hBridge10 : (q11EdgeS002G015082P00LogY ^ 2) = N3.frac (7240789179792410039281) (1403287713898440012616689) := hBridge9.trans hBridge8
  have hInt11 : (3877813261450997978125078087147436658182087785626871607167166451451109887845270543282920870843841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1403287713898440012616689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (5441687706586624609833963400129166468122361023688787342567560907043331663026121495377714567482188009688225147085909462449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (2748802971383299176748954226926808985317998223781250914875571402479847135270576895235521 : Int) * (7240789179792410039281 : Int) * (5441687706586624609833963400129166468122361023688787342567560907043331663026121495377714567482188009688225147085909462449 : Int) = (19903502812573418410853005785452962706725275108664320812297676808325799624907718349379410271344369217356500401 : Int) * 3877813261450997978125078087147436658182087785626871607167166451451109887845270543282920870843841 * 1403287713898440012616689 := rfl
  have hBridge15 : (q11EdgeS002G015082P00LogP4 * (q11EdgeS002G015082P00LogY ^ 2)) = N3.frac (19903502812573418410853005785452962706725275108664320812297676808325799624907718349379410271344369217356500401) (5441687706586624609833963400129166468122361023688787342567560907043331663026121495377714567482188009688225147085909462449) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (5441687706586624609833963400129166468122361023688787342567560907043331663026121495377714567482188009688225147085909462449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (5441687706586624609833963400129166468122361023688787342567560907043331663026121495377714567482188009688225147085909462449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (19903502812573418410853005785452962706725275108664320812297676808325799624907718349379410271344369217356500401 : Int) * 5441687706586624609833963400129166468122361023688787342567560907043331663026121495377714567482188009688225147085909462449 = (19903502812573418410853005785452962706725275108664320812297676808325799624907718349379410271344369217356500401 : Int) * 5441687706586624609833963400129166468122361023688787342567560907043331663026121495377714567482188009688225147085909462449 := rfl
  have hBridge19 : (q11EdgeS002G015082P00LogP4 * (q11EdgeS002G015082P00LogY ^ 2)) = q11EdgeS002G015082P00LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G015082P00LogY ^ 2) 4 q11EdgeS002G015082P00LogP4 q11EdgeS002G015082P00LogP5 q11EdgeS002G015082P00LogP4_exact hBridge19
theorem q11EdgeS002G015082P00LogP6_exact : (q11EdgeS002G015082P00LogY ^ 2) ^ (6 : Nat) = q11EdgeS002G015082P00LogP6 := by
  have hBridge1 : q11EdgeS002G015082P00LogP6 = N3.frac (144117067805249408617884616914572686891514624969428666612801734358880694938104555486385035421383585386704253569073592488737102251681) (7636253501525189456885188253078882256881221583524684409346177174892504590943801044561546859129391439755670533799842662998304729341855529876211361) := rfl
  have hBridge2 : q11EdgeS002G015082P00LogP5 = N3.frac (19903502812573418410853005785452962706725275108664320812297676808325799624907718349379410271344369217356500401) (5441687706586624609833963400129166468122361023688787342567560907043331663026121495377714567482188009688225147085909462449) := rfl
  have hBridge3 : q11EdgeS002G015082P00LogY = N3.frac (85092826841) (1184604454617) := rfl
  have hInt4 : (1184604454617 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1184604454617 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1403287713898440012616689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (85092826841 : Int) * (85092826841 : Int) * (1403287713898440012616689 : Int) = (7240789179792410039281 : Int) * 1184604454617 * 1184604454617 := rfl
  have hBridge8 : (q11EdgeS002G015082P00LogY * q11EdgeS002G015082P00LogY) = N3.frac (7240789179792410039281) (1403287713898440012616689) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G015082P00LogY ^ 2) = (q11EdgeS002G015082P00LogY * q11EdgeS002G015082P00LogY) := pow_two q11EdgeS002G015082P00LogY
  have hBridge10 : (q11EdgeS002G015082P00LogY ^ 2) = N3.frac (7240789179792410039281) (1403287713898440012616689) := hBridge9.trans hBridge8
  have hInt11 : (5441687706586624609833963400129166468122361023688787342567560907043331663026121495377714567482188009688225147085909462449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1403287713898440012616689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (7636253501525189456885188253078882256881221583524684409346177174892504590943801044561546859129391439755670533799842662998304729341855529876211361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (19903502812573418410853005785452962706725275108664320812297676808325799624907718349379410271344369217356500401 : Int) * (7240789179792410039281 : Int) * (7636253501525189456885188253078882256881221583524684409346177174892504590943801044561546859129391439755670533799842662998304729341855529876211361 : Int) = (144117067805249408617884616914572686891514624969428666612801734358880694938104555486385035421383585386704253569073592488737102251681 : Int) * 5441687706586624609833963400129166468122361023688787342567560907043331663026121495377714567482188009688225147085909462449 * 1403287713898440012616689 := rfl
  have hBridge15 : (q11EdgeS002G015082P00LogP5 * (q11EdgeS002G015082P00LogY ^ 2)) = N3.frac (144117067805249408617884616914572686891514624969428666612801734358880694938104555486385035421383585386704253569073592488737102251681) (7636253501525189456885188253078882256881221583524684409346177174892504590943801044561546859129391439755670533799842662998304729341855529876211361) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (7636253501525189456885188253078882256881221583524684409346177174892504590943801044561546859129391439755670533799842662998304729341855529876211361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (7636253501525189456885188253078882256881221583524684409346177174892504590943801044561546859129391439755670533799842662998304729341855529876211361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (144117067805249408617884616914572686891514624969428666612801734358880694938104555486385035421383585386704253569073592488737102251681 : Int) * 7636253501525189456885188253078882256881221583524684409346177174892504590943801044561546859129391439755670533799842662998304729341855529876211361 = (144117067805249408617884616914572686891514624969428666612801734358880694938104555486385035421383585386704253569073592488737102251681 : Int) * 7636253501525189456885188253078882256881221583524684409346177174892504590943801044561546859129391439755670533799842662998304729341855529876211361 := rfl
  have hBridge19 : (q11EdgeS002G015082P00LogP5 * (q11EdgeS002G015082P00LogY ^ 2)) = q11EdgeS002G015082P00LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G015082P00LogY ^ 2) 5 q11EdgeS002G015082P00LogP5 q11EdgeS002G015082P00LogP6 q11EdgeS002G015082P00LogP5_exact hBridge19
def q11EdgeS002G015082P00LogPositive : QI := ⟨((1682480131735 : Rat) / 1099511627776), ((1682480131737 : Rat) / 1099511627776)⟩
theorem q11EdgeS002G015082P00LogPositive_exact : logPos q11EdgeS002G015082P00LogArgument q11EdgeS002G015082P00LogK = q11EdgeS002G015082P00LogPositive := by
  refine q11LogPos082_exact q11EdgeS002G015082P00LogArgument q11EdgeS002G015082P00LogK q11EdgeS002G015082P00LogDown q11EdgeS002G015082P00LogUp q11EdgeS002G015082P00LogY q11EdgeS002G015082P00LogH0 q11EdgeS002G015082P00LogP6 q11EdgeS002G015082P00LogPositive
    q11EdgeS002G015082P00LogDown_exact q11EdgeS002G015082P00LogUp_exact q11EdgeS002G015082P00LogY_exact q11EdgeS002G015082P00LogH0_exact q11EdgeS002G015082P00LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G015082P00LogDown = N3.frac (634848640729) (549755813888) := rfl
  have hBridge5 : q11EdgeS002G015082P00LogUp = N3.frac (1269697281459) (1099511627776) := rfl
  have hBridge6 : q11EdgeS002G015082P00LogY = N3.frac (85092826841) (1184604454617) := rfl
  have hBridge7 : q11EdgeS002G015082P00LogH0 = N3.frac (63595889771751834758135496203423929087500453368529440194786780675171941108251963461632332625867758653482274895298651450316) (63486356576843953781396239668173608794760878609702518996621543915505536068638084112740003287292193446362626716002277061905) := rfl
  have hBridge8 : q11EdgeS002G015082P00LogP6 = N3.frac (144117067805249408617884616914572686891514624969428666612801734358880694938104555486385035421383585386704253569073592488737102251681) (7636253501525189456885188253078882256881221583524684409346177174892504590943801044561546859129391439755670533799842662998304729341855529876211361) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (549755813888 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 549755813887 rfl
  have hInt11 : (0 : Int) * 549755813888 < (634848640729 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 634848640728 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS002G015082P00LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt14 : 0 < (1184604454617 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1184604454616 rfl
  have hInt15 : (0 : Int) * 1184604454617 ≤ (85092826841 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 85092826841 rfl
  have hBridge16 : (0 : Rat) ≤ q11EdgeS002G015082P00LogY := by simpa only [hBridge1, hBridge6] using N3.le hInt13 hInt14 hInt15
  have hInt17 : (1184604454617 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (63486356576843953781396239668173608794760878609702518996621543915505536068638084112740003287292193446362626716002277061905 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (75206220808332622920324847332891418898790425292374393720603946095579950284433239908328143935661555984250061063321431165448101672065385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (85092826841 : Int) * (63595889771751834758135496203423929087500453368529440194786780675171941108251963461632332625867758653482274895298651450316 : Int) * (75206220808332622920324847332891418898790425292374393720603946095579950284433239908328143935661555984250061063321431165448101672065385 : Int) = (5411554036147001888298068894453565309158539215997270813305656838908251052626333963038939027339880024465546539328409552842552902731756 : Int) * 1184604454617 * 63486356576843953781396239668173608794760878609702518996621543915505536068638084112740003287292193446362626716002277061905 := rfl
  have hBridge21 : (q11EdgeS002G015082P00LogY * q11EdgeS002G015082P00LogH0) = N3.frac (5411554036147001888298068894453565309158539215997270813305656838908251052626333963038939027339880024465546539328409552842552902731756) (75206220808332622920324847332891418898790425292374393720603946095579950284433239908328143935661555984250061063321431165448101672065385) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (75206220808332622920324847332891418898790425292374393720603946095579950284433239908328143935661555984250061063321431165448101672065385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (75206220808332622920324847332891418898790425292374393720603946095579950284433239908328143935661555984250061063321431165448101672065385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2 : Int) * (5411554036147001888298068894453565309158539215997270813305656838908251052626333963038939027339880024465546539328409552842552902731756 : Int) * (75206220808332622920324847332891418898790425292374393720603946095579950284433239908328143935661555984250061063321431165448101672065385 : Int) = (10823108072294003776596137788907130618317078431994541626611313677816502105252667926077878054679760048931093078656819105685105805463512 : Int) * 1 * 75206220808332622920324847332891418898790425292374393720603946095579950284433239908328143935661555984250061063321431165448101672065385 := rfl
  have hBridge26 : ((2 : Rat) * (q11EdgeS002G015082P00LogY * q11EdgeS002G015082P00LogH0)) = N3.frac (10823108072294003776596137788907130618317078431994541626611313677816502105252667926077878054679760048931093078656819105685105805463512) (75206220808332622920324847332891418898790425292374393720603946095579950284433239908328143935661555984250061063321431165448101672065385) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge21).trans (N3.mul hInt22 hInt23 hInt24 hInt25)
  have hInt27 : (1184604454617 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (7636253501525189456885188253078882256881221583524684409346177174892504590943801044561546859129391439755670533799842662998304729341855529876211361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (9045939914491403634261076866123884286992737589299987887290570989817389226556150113689786130948862073926874504425099882441515699897580567319814908819624303737 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (85092826841 : Int) * (144117067805249408617884616914572686891514624969428666612801734358880694938104555486385035421383585386704253569073592488737102251681 : Int) * (9045939914491403634261076866123884286992737589299987887290570989817389226556150113689786130948862073926874504425099882441515699897580567319814908819624303737 : Int) = (12263328695584743838339308842829353335167764534742648446784655975664715124945876152756238352165444899950563072631335438429904484674402534169721 : Int) * 1184604454617 * 7636253501525189456885188253078882256881221583524684409346177174892504590943801044561546859129391439755670533799842662998304729341855529876211361 := rfl
  have hBridge31 : (q11EdgeS002G015082P00LogY * q11EdgeS002G015082P00LogP6) = N3.frac (12263328695584743838339308842829353335167764534742648446784655975664715124945876152756238352165444899950563072631335438429904484674402534169721) (9045939914491403634261076866123884286992737589299987887290570989817389226556150113689786130948862073926874504425099882441515699897580567319814908819624303737) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge8).trans (N3.mul hInt27 hInt28 hInt29 hInt30)
  have hInt32 : (1184604454617 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (1184604454617 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1403287713898440012616689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (85092826841 : Int) * (85092826841 : Int) * (1403287713898440012616689 : Int) = (7240789179792410039281 : Int) * 1184604454617 * 1184604454617 := rfl
  have hBridge36 : (q11EdgeS002G015082P00LogY * q11EdgeS002G015082P00LogY) = N3.frac (7240789179792410039281) (1403287713898440012616689) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt32 hInt33 hInt34 hInt35)
  have hBridge37 : (q11EdgeS002G015082P00LogY ^ 2) = (q11EdgeS002G015082P00LogY * q11EdgeS002G015082P00LogY) := pow_two q11EdgeS002G015082P00LogY
  have hBridge38 : (q11EdgeS002G015082P00LogY ^ 2) = N3.frac (7240789179792410039281) (1403287713898440012616689) := hBridge37.trans hBridge36
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1403287713898440012616689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1403287713898440012616689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((1 : Int) * 1403287713898440012616689 - (7240789179792410039281 : Int) * 1) * (1403287713898440012616689 : Int) = (1396046924718647602577408 : Int) * 1 * 1403287713898440012616689 := rfl
  have hBridge43 : ((1 : Rat) - (q11EdgeS002G015082P00LogY ^ 2)) = N3.frac (1396046924718647602577408) (1403287713898440012616689) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge38).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (9045939914491403634261076866123884286992737589299987887290570989817389226556150113689786130948862073926874504425099882441515699897580567319814908819624303737 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (1403287713898440012616689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (8999263995358656178250298413521035523853938621444668107181586559119834060577848031633086375461798668085261138817249463234137143568609877536009440661774270464 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (1396046924718647602577408 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (12263328695584743838339308842829353335167764534742648446784655975664715124945876152756238352165444899950563072631335438429904484674402534169721 : Int) * 1403287713898440012616689 * (8999263995358656178250298413521035523853938621444668107181586559119834060577848031633086375461798668085261138817249463234137143568609877536009440661774270464 : Int) = (12263328695584743838339308842829353335167764534742648446784655975664715124945876152756238352165444899950563072631335438429904484674402534169721 : Int) * 9045939914491403634261076866123884286992737589299987887290570989817389226556150113689786130948862073926874504425099882441515699897580567319814908819624303737 * (1396046924718647602577408 : Int) := rfl
  have hBridge49 : ((q11EdgeS002G015082P00LogY * q11EdgeS002G015082P00LogP6) / ((1 : Rat) - (q11EdgeS002G015082P00LogY ^ 2))) = N3.frac (12263328695584743838339308842829353335167764534742648446784655975664715124945876152756238352165444899950563072631335438429904484674402534169721) (8999263995358656178250298413521035523853938621444668107181586559119834060577848031633086375461798668085261138817249463234137143568609877536009440661774270464) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge31 hBridge43).trans (N3.div hInt44 hInt47 hInt45 hInt46 hInt48)
  have hInt50 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (8999263995358656178250298413521035523853938621444668107181586559119834060577848031633086375461798668085261138817249463234137143568609877536009440661774270464 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (4499631997679328089125149206760517761926969310722334053590793279559917030288924015816543187730899334042630569408624731617068571784304938768004720330887135232 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (2 : Int) * (12263328695584743838339308842829353335167764534742648446784655975664715124945876152756238352165444899950563072631335438429904484674402534169721 : Int) * (4499631997679328089125149206760517761926969310722334053590793279559917030288924015816543187730899334042630569408624731617068571784304938768004720330887135232 : Int) = (12263328695584743838339308842829353335167764534742648446784655975664715124945876152756238352165444899950563072631335438429904484674402534169721 : Int) * 1 * 8999263995358656178250298413521035523853938621444668107181586559119834060577848031633086375461798668085261138817249463234137143568609877536009440661774270464 := rfl
  have hBridge54 : ((2 : Rat) * ((q11EdgeS002G015082P00LogY * q11EdgeS002G015082P00LogP6) / ((1 : Rat) - (q11EdgeS002G015082P00LogY ^ 2)))) = N3.frac (12263328695584743838339308842829353335167764534742648446784655975664715124945876152756238352165444899950563072631335438429904484674402534169721) (4499631997679328089125149206760517761926969310722334053590793279559917030288924015816543187730899334042630569408624731617068571784304938768004720330887135232) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge49).trans (N3.mul hInt50 hInt51 hInt52 hInt53)
  have hInt55 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge56 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt55
  have hBridge57 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge58 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge60 : (q11EdgeS002G015082P00LogK : Rat) = (2 : Rat) := by simp only [q11EdgeS002G015082P00LogK, Int.cast_ofNat]
  have hBridge61 : (q11EdgeS002G015082P00LogK : Rat) = N3.frac (2) (1) := hBridge60.trans hBridge59
  have hInt62 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : (0 : Int) * 1 ≤ (2 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hBridge65 : (0 : Rat) ≤ (q11EdgeS002G015082P00LogK : Rat) := by simpa only [hBridge1, hBridge61] using N3.le hInt62 hInt63 hInt64
  have hInt66 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt67 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : ((1269697281459 : Int) * 549755813888 - (634848640729 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := rfl
  have hBridge70 : (q11EdgeS002G015082P00LogUp - q11EdgeS002G015082P00LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt66 hInt67 hInt68 hInt69)
  have hInt71 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt72 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1269697281458 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (634848640729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (1 : Int) * 549755813888 * (1269697281458 : Int) = (1 : Int) * 1099511627776 * (634848640729 : Int) := rfl
  have hBridge76 : ((q11EdgeS002G015082P00LogUp - q11EdgeS002G015082P00LogDown) / q11EdgeS002G015082P00LogDown) = N3.frac (1) (1269697281458) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge70 hBridge4).trans (N3.div hInt71 hInt74 hInt72 hInt73 hInt75)
  have hInt77 : (75206220808332622920324847332891418898790425292374393720603946095579950284433239908328143935661555984250061063321431165448101672065385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt78 : (4499631997679328089125149206760517761926969310722334053590793279559917030288924015816543187730899334042630569408624731617068571784304938768004720330887135232 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (157487119918776483119380222236618121667443925875281691875677764784597096060112340553579011570581476691492069929301865606597400012450672856880165211581049733120 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : ((10823108072294003776596137788907130618317078431994541626611313677816502105252667926077878054679760048931093078656819105685105805463512 : Int) * 4499631997679328089125149206760517761926969310722334053590793279559917030288924015816543187730899334042630569408624731617068571784304938768004720330887135232 - (12263328695584743838339308842829353335167764534742648446784655975664715124945876152756238352165444899950563072631335438429904484674402534169721 : Int) * 75206220808332622920324847332891418898790425292374393720603946095579950284433239908328143935661555984250061063321431165448101672065385) * (157487119918776483119380222236618121667443925875281691875677764784597096060112340553579011570581476691492069929301865606597400012450672856880165211581049733120 : Int) = (22664350110334992180323203017946941071886935597069804912462343073048401116013641549535026843510696980367401953397710668289729747171666126680753851240253365109 : Int) * 75206220808332622920324847332891418898790425292374393720603946095579950284433239908328143935661555984250061063321431165448101672065385 * 4499631997679328089125149206760517761926969310722334053590793279559917030288924015816543187730899334042630569408624731617068571784304938768004720330887135232 := rfl
  have hBridge81 : (((2 : Rat) * (q11EdgeS002G015082P00LogY * q11EdgeS002G015082P00LogH0)) - ((2 : Rat) * ((q11EdgeS002G015082P00LogY * q11EdgeS002G015082P00LogP6) / ((1 : Rat) - (q11EdgeS002G015082P00LogY ^ 2))))) = N3.frac (22664350110334992180323203017946941071886935597069804912462343073048401116013641549535026843510696980367401953397710668289729747171666126680753851240253365109) (157487119918776483119380222236618121667443925875281691875677764784597096060112340553579011570581476691492069929301865606597400012450672856880165211581049733120) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge26 hBridge54).trans (N3.sub hInt77 hInt78 hInt79 hInt80)
  have hInt82 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt83 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (2 : Int) * (693147180559945309417 : Int) * (500000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge86 : ((q11EdgeS002G015082P00LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge57).trans (N3.mul hInt82 hInt83 hInt84 hInt85)
  have hInt87 : (157487119918776483119380222236618121667443925875281691875677764784597096060112340553579011570581476691492069929301865606597400012450672856880165211581049733120 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (15019142143132828056276342605268299261803047740486306369369293669185361486445650153501416356142184895657736771516977844867458344693248067558304330022912000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : ((22664350110334992180323203017946941071886935597069804912462343073048401116013641549535026843510696980367401953397710668289729747171666126680753851240253365109 : Int) * 500000000000000000000 + (693147180559945309417 : Int) * 157487119918776483119380222236618121667443925875281691875677764784597096060112340553579011570581476691492069929301865606597400012450672856880165211581049733120) * (15019142143132828056276342605268299261803047740486306369369293669185361486445650153501416356142184895657736771516977844867458344693248067558304330022912000000000000000000000 : Int) = (22982392921709712697370355157547578849064346456882797228854740962034726376945680126522010872296361297564206569897373847210231120954420736257327786494682715071718362080677733 : Int) * 157487119918776483119380222236618121667443925875281691875677764784597096060112340553579011570581476691492069929301865606597400012450672856880165211581049733120 * 500000000000000000000 := rfl
  have hBridge91 : ((((2 : Rat) * (q11EdgeS002G015082P00LogY * q11EdgeS002G015082P00LogH0)) - ((2 : Rat) * ((q11EdgeS002G015082P00LogY * q11EdgeS002G015082P00LogP6) / ((1 : Rat) - (q11EdgeS002G015082P00LogY ^ 2))))) + ((q11EdgeS002G015082P00LogK : Rat) * L2.lo)) = N3.frac (22982392921709712697370355157547578849064346456882797228854740962034726376945680126522010872296361297564206569897373847210231120954420736257327786494682715071718362080677733) (15019142143132828056276342605268299261803047740486306369369293669185361486445650153501416356142184895657736771516977844867458344693248067558304330022912000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge81 hBridge86).trans (N3.add hInt87 hInt88 hInt89 hInt90)
  have hInt92 : (75206220808332622920324847332891418898790425292374393720603946095579950284433239908328143935661555984250061063321431165448101672065385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (4499631997679328089125149206760517761926969310722334053590793279559917030288924015816543187730899334042630569408624731617068571784304938768004720330887135232 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (157487119918776483119380222236618121667443925875281691875677764784597096060112340553579011570581476691492069929301865606597400012450672856880165211581049733120 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : ((10823108072294003776596137788907130618317078431994541626611313677816502105252667926077878054679760048931093078656819105685105805463512 : Int) * 4499631997679328089125149206760517761926969310722334053590793279559917030288924015816543187730899334042630569408624731617068571784304938768004720330887135232 + (12263328695584743838339308842829353335167764534742648446784655975664715124945876152756238352165444899950563072631335438429904484674402534169721 : Int) * 75206220808332622920324847332891418898790425292374393720603946095579950284433239908328143935661555984250061063321431165448101672065385) * (157487119918776483119380222236618121667443925875281691875677764784597096060112340553579011570581476691492069929301865606597400012450672856880165211581049733120 : Int) = (22664350110335850613331893950015624823505933651803266655979775058439676041931938079593773054841389917052053534540707207704813940652356219994681059417645245579 : Int) * 75206220808332622920324847332891418898790425292374393720603946095579950284433239908328143935661555984250061063321431165448101672065385 * 4499631997679328089125149206760517761926969310722334053590793279559917030288924015816543187730899334042630569408624731617068571784304938768004720330887135232 := rfl
  have hBridge96 : (((2 : Rat) * (q11EdgeS002G015082P00LogY * q11EdgeS002G015082P00LogH0)) + ((2 : Rat) * ((q11EdgeS002G015082P00LogY * q11EdgeS002G015082P00LogP6) / ((1 : Rat) - (q11EdgeS002G015082P00LogY ^ 2))))) = N3.frac (22664350110335850613331893950015624823505933651803266655979775058439676041931938079593773054841389917052053534540707207704813940652356219994681059417645245579) (157487119918776483119380222236618121667443925875281691875677764784597096060112340553579011570581476691492069929301865606597400012450672856880165211581049733120) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge26 hBridge54).trans (N3.add hInt92 hInt93 hInt94 hInt95)
  have hInt97 : (157487119918776483119380222236618121667443925875281691875677764784597096060112340553579011570581476691492069929301865606597400012450672856880165211581049733120 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1269697281458 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (157487119918776483119380222236618121667443925875281691875677764784597096060112340553579011570581476691492069929301865606597400012450672856880165211581049733120 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : ((22664350110335850613331893950015624823505933651803266655979775058439676041931938079593773054841389917052053534540707207704813940652356219994681059417645245579 : Int) * 1269697281458 + (1 : Int) * 157487119918776483119380222236618121667443925875281691875677764784597096060112340553579011570581476691492069929301865606597400012450672856880165211581049733120) * (157487119918776483119380222236618121667443925875281691875677764784597096060112340553579011570581476691492069929301865606597400012450672856880165211581049733120 : Int) = (22664350110459885784721670577112979792974462856010373680845827893979319578513978185817752573549201020888231625194208815392353856937097888551533697631526446219 : Int) * 157487119918776483119380222236618121667443925875281691875677764784597096060112340553579011570581476691492069929301865606597400012450672856880165211581049733120 * 1269697281458 := rfl
  have hBridge101 : ((((2 : Rat) * (q11EdgeS002G015082P00LogY * q11EdgeS002G015082P00LogH0)) + ((2 : Rat) * ((q11EdgeS002G015082P00LogY * q11EdgeS002G015082P00LogP6) / ((1 : Rat) - (q11EdgeS002G015082P00LogY ^ 2))))) + ((q11EdgeS002G015082P00LogUp - q11EdgeS002G015082P00LogDown) / q11EdgeS002G015082P00LogDown)) = N3.frac (22664350110459885784721670577112979792974462856010373680845827893979319578513978185817752573549201020888231625194208815392353856937097888551533697631526446219) (157487119918776483119380222236618121667443925875281691875677764784597096060112340553579011570581476691492069929301865606597400012450672856880165211581049733120) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge96 hBridge76).trans (N3.add hInt97 hInt98 hInt99 hInt100)
  have hInt102 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (2 : Int) * (693147180559945309418 : Int) * (250000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge106 : ((q11EdgeS002G015082P00LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (250000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge58).trans (N3.mul hInt102 hInt103 hInt104 hInt105)
  have hInt107 : (157487119918776483119380222236618121667443925875281691875677764784597096060112340553579011570581476691492069929301865606597400012450672856880165211581049733120 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (15019142143132828056276342605268299261803047740486306369369293669185361486445650153501416356142184895657736771516977844867458344693248067558304330022912000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : ((22664350110459885784721670577112979792974462856010373680845827893979319578513978185817752573549201020888231625194208815392353856937097888551533697631526446219 : Int) * 250000000000000000000 + (346573590279972654709 : Int) * 157487119918776483119380222236618121667443925875281691875677764784597096060112340553579011570581476691492069929301865606597400012450672856880165211581049733120) * (15019142143132828056276342605268299261803047740486306369369293669185361486445650153501416356142184895657736771516977844867458344693248067558304330022912000000000000000000000 : Int) = (22982392921721623479680215558606118400544285698617664802756715894961045675332415295537124695439245430104717481356119908581615574692064502000962453549447884866159616736817307 : Int) * 157487119918776483119380222236618121667443925875281691875677764784597096060112340553579011570581476691492069929301865606597400012450672856880165211581049733120 * 250000000000000000000 := rfl
  have hBridge111 : (((((2 : Rat) * (q11EdgeS002G015082P00LogY * q11EdgeS002G015082P00LogH0)) + ((2 : Rat) * ((q11EdgeS002G015082P00LogY * q11EdgeS002G015082P00LogP6) / ((1 : Rat) - (q11EdgeS002G015082P00LogY ^ 2))))) + ((q11EdgeS002G015082P00LogUp - q11EdgeS002G015082P00LogDown) / q11EdgeS002G015082P00LogDown)) + ((q11EdgeS002G015082P00LogK : Rat) * L2.hi)) = N3.frac (22982392921721623479680215558606118400544285698617664802756715894961045675332415295537124695439245430104717481356119908581615574692064502000962453549447884866159616736817307) (15019142143132828056276342605268299261803047740486306369369293669185361486445650153501416356142184895657736771516977844867458344693248067558304330022912000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge101 hBridge106).trans (N3.add hInt107 hInt108 hInt109 hInt110)
  have hInt112 : 0 < (15019142143132828056276342605268299261803047740486306369369293669185361486445650153501416356142184895657736771516977844867458344693248067558304330022912000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt113 : (1682480131735 : Int) * 15019142143132828056276342605268299261803047740486306369369293669185361486445650153501416356142184895657736771516977844867458344693248067558304330022912000000000000000000000 ≤ (22982392921709712697370355157547578849064346456882797228854740962034726376945680126522010872296361297564206569897373847210231120954420736257327786494682715071718362080677733 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 11855963108049973926574105484653171334927746650199450026737711905634827862843841300154953729672076727936559792055026887647239554932807566593683888843944872754528448107511808 rfl
  have hInt114 : (22982392921709712697370355157547578849064346456882797228854740962034726376945680126522010872296361297564206569897373847210231120954420736257327786494682715071718362080677733 : Int) * 1099511627776 < ((1682480131735 : Int)+1) * 15019142143132828056276342605268299261803047740486306369369293669185361486445650153501416356142184895657736771516977844867458344693248067558304330022912000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3163179035082854129702237120615127926875301090286856342631581763550533623601808853346462626470108167721176979461950957220218789760440500964620441178967127245471551892488191 rfl
  have hBridge115 : (rdn ((((2 : Rat) * (q11EdgeS002G015082P00LogY * q11EdgeS002G015082P00LogH0)) - ((2 : Rat) * ((q11EdgeS002G015082P00LogY * q11EdgeS002G015082P00LogP6) / ((1 : Rat) - (q11EdgeS002G015082P00LogY ^ 2))))) + ((q11EdgeS002G015082P00LogK : Rat) * L2.lo))) = N3.frac (1682480131735) 1099511627776 := root129_rdn_cert (1682480131735 : Int) hInt112 hBridge91 hInt113 hInt114
  have hInt116 : 0 < (15019142143132828056276342605268299261803047740486306369369293669185361486445650153501416356142184895657736771516977844867458344693248067558304330022912000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt117 : ((1682480131737 : Int)-1) * 15019142143132828056276342605268299261803047740486306369369293669185361486445650153501416356142184895657736771516977844867458344693248067558304330022912000000000000000000000 < (22982392921721623479680215558606118400544285698617664802756715894961045675332415295537124695439245430104717481356119908581615574692064502000962453549447884866159616736817307 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 9932864610517340653496778592369817562608099306473578020334169077970902826432469576404650174508774352974115630817764638557045329841739383084031136936164096134290609098719231 rfl
  have hInt118 : (22982392921721623479680215558606118400544285698617664802756715894961045675332415295537124695439245430104717481356119908581615574692064502000962453549447884866159616736817307 : Int) * 1099511627776 ≤ (1682480131737 : Int) * 15019142143132828056276342605268299261803047740486306369369293669185361486445650153501416356142184895657736771516977844867458344693248067558304330022912000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5086277532615487402779564012898481699194948434012728349035124591214458660013180577096766181633410542683621140699213206310413014851508684474273193086747903865709390901280768 rfl
  have hBridge119 : (rup (((((2 : Rat) * (q11EdgeS002G015082P00LogY * q11EdgeS002G015082P00LogH0)) + ((2 : Rat) * ((q11EdgeS002G015082P00LogY * q11EdgeS002G015082P00LogP6) / ((1 : Rat) - (q11EdgeS002G015082P00LogY ^ 2))))) + ((q11EdgeS002G015082P00LogUp - q11EdgeS002G015082P00LogDown) / q11EdgeS002G015082P00LogDown)) + ((q11EdgeS002G015082P00LogK : Rat) * L2.hi))) = N3.frac (1682480131737) 1099511627776 := root129_rup_cert (1682480131737 : Int) hInt116 hBridge111 hInt117 hInt118
  have hBridge120 : q11EdgeS002G015082P00LogPositive.lo = N3.frac (1682480131735) (1099511627776) := rfl
  have hBridge121 : q11EdgeS002G015082P00LogPositive.hi = N3.frac (1682480131737) (1099511627776) := rfl
  have hInt122 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (1682480131735 : Int) * 1099511627776 = (1682480131735 : Int) * 1099511627776 := rfl
  have hBridge125 : (rdn ((((2 : Rat) * (q11EdgeS002G015082P00LogY * q11EdgeS002G015082P00LogH0)) - ((2 : Rat) * ((q11EdgeS002G015082P00LogY * q11EdgeS002G015082P00LogP6) / ((1 : Rat) - (q11EdgeS002G015082P00LogY ^ 2))))) + ((q11EdgeS002G015082P00LogK : Rat) * L2.lo))) = q11EdgeS002G015082P00LogPositive.lo := by simpa only [hBridge115, hBridge120] using N3.eq hInt122 hInt123 hInt124
  have hInt126 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (1682480131737 : Int) * 1099511627776 = (1682480131737 : Int) * 1099511627776 := rfl
  have hBridge129 : (rup (((((2 : Rat) * (q11EdgeS002G015082P00LogY * q11EdgeS002G015082P00LogH0)) + ((2 : Rat) * ((q11EdgeS002G015082P00LogY * q11EdgeS002G015082P00LogP6) / ((1 : Rat) - (q11EdgeS002G015082P00LogY ^ 2))))) + ((q11EdgeS002G015082P00LogUp - q11EdgeS002G015082P00LogDown) / q11EdgeS002G015082P00LogDown)) + ((q11EdgeS002G015082P00LogK : Rat) * L2.hi))) = q11EdgeS002G015082P00LogPositive.hi := by simpa only [hBridge119, hBridge121] using N3.eq hInt126 hInt127 hInt128
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge65, abs_of_nonneg hBridge16]
  exact ⟨hBridge125, hBridge129⟩
def q11EdgeS002G015082P00LogValue : QI := ⟨((1682480131735 : Rat) / 1099511627776), ((1682480131737 : Rat) / 1099511627776)⟩
theorem q11EdgeS002G015082P00LogValue_exact : logI q11EdgeS002G015082P00LogArgument = q11EdgeS002G015082P00LogValue := by
  refine q11LogI082_exact q11EdgeS002G015082P00LogArgument q11EdgeS002G015082P00LogK q11EdgeS002G015082P00LogPositive q11EdgeS002G015082P00LogValue q11EdgeS002G015082P00LogK_exact q11EdgeS002G015082P00LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G015082P00LogArgument = N3.frac (116725218908687883360438425455508414545061041) (25269947671577546949142941369822426025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (25269947671577546949142941369822426025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 25269947671577546949142941369822426024999999 rfl
  have hInt7 : (0 : Int) * 25269947671577546949142941369822426025000000 < (116725218908687883360438425455508414545061041 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 116725218908687883360438425455508414545061040 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS002G015082P00LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS002G015082P00LogPositive.lo = N3.frac (1682480131735) (1099511627776) := rfl
  have hBridge10 : q11EdgeS002G015082P00LogPositive.hi = N3.frac (1682480131737) (1099511627776) := rfl
  have hBridge11 : q11EdgeS002G015082P00LogValue.lo = N3.frac (1682480131735) (1099511627776) := rfl
  have hBridge12 : q11EdgeS002G015082P00LogValue.hi = N3.frac (1682480131737) (1099511627776) := rfl
  have hInt13 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1682480131735 : Int) * 1099511627776 = (1682480131735 : Int) * 1099511627776 := rfl
  have hBridge16 : q11EdgeS002G015082P00LogPositive.lo = q11EdgeS002G015082P00LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1682480131737 : Int) * 1099511627776 = (1682480131737 : Int) * 1099511627776 := rfl
  have hBridge20 : q11EdgeS002G015082P00LogPositive.hi = q11EdgeS002G015082P00LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS002G015082P00AtanMagnitude : Rat := ((10771225701059443700679 : Rat) / 840187958450000000000)
def q11EdgeS002G015082P00AtanReduced : Rat := ((840187958450000000000 : Rat) / 10771225701059443700679)
def q11EdgeS002G015082P00AtanRatio : Rat := ((840187958450000000000 : Rat) / 10771225701059443700679)
def q11EdgeS002G015082P00AtanDown : Rat := ((85765209593 : Rat) / 1099511627776)
def q11EdgeS002G015082P00AtanUp : Rat := ((42882604797 : Rat) / 549755813888)
def q11EdgeS002G015082P00AtanIndex : Nat := 0
theorem q11EdgeS002G015082P00AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS002G015082P00AtanArgument = q11EdgeS002G015082P00AtanMagnitude := by
  have hBridge1 : q11EdgeS002G015082P00AtanArgument = N3.frac (10771225701059443700679) (840187958450000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (840187958450000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 840187958449999999999 rfl
  have hInt5 : (0 : Int) * 840187958450000000000 ≤ (10771225701059443700679 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 10771225701059443700679 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS002G015082P00AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS002G015082P00AtanMagnitude = N3.frac (10771225701059443700679) (840187958450000000000) := rfl
  have hInt8 : (840187958450000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (840187958450000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (10771225701059443700679 : Int) * 840187958450000000000 = (10771225701059443700679 : Int) * 840187958450000000000 := rfl
  have hBridge11 : q11EdgeS002G015082P00AtanArgument = q11EdgeS002G015082P00AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS002G015082P00AtanReduced_exact : q11AtanPArg082 q11EdgeS002G015082P00AtanMagnitude = q11EdgeS002G015082P00AtanReduced := by
  have hBridge1 : q11EdgeS002G015082P00AtanMagnitude = N3.frac (10771225701059443700679) (840187958450000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (840187958450000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 840187958449999999999 rfl
  have hInt5 : (1 : Int) * 840187958450000000000 < (10771225701059443700679 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 9931037742609443700678 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS002G015082P00AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (840187958450000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (10771225701059443700679 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (10771225701059443700679 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 840187958450000000000 * (10771225701059443700679 : Int) = (840187958450000000000 : Int) * 1 * (10771225701059443700679 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS002G015082P00AtanMagnitude) = N3.frac (840187958450000000000) (10771225701059443700679) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS002G015082P00AtanReduced = N3.frac (840187958450000000000) (10771225701059443700679) := rfl
  have hInt14 : (10771225701059443700679 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (10771225701059443700679 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (840187958450000000000 : Int) * 10771225701059443700679 = (840187958450000000000 : Int) * 10771225701059443700679 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS002G015082P00AtanMagnitude) = q11EdgeS002G015082P00AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS002G015082P00AtanIndex_exact : atIdx q11EdgeS002G015082P00AtanReduced = q11EdgeS002G015082P00AtanIndex := by
  have hBridge1 : q11EdgeS002G015082P00AtanReduced = N3.frac (840187958450000000000) (10771225701059443700679) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (10771225701059443700679 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 10771225701059443700678 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (840187958450000000000 : Int) * 8 < (1 : Int) * 10771225701059443700679 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4049722033459443700678 rfl
  have hBridge13 : q11EdgeS002G015082P00AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS002G015082P00AtanIndex]
theorem q11EdgeS002G015082P00AtanRatio_exact : (q11EdgeS002G015082P00AtanReduced - (q11EdgeS002G015082P00AtanIndex : Rat) / 4) / (1 + q11EdgeS002G015082P00AtanReduced * ((q11EdgeS002G015082P00AtanIndex : Rat) / 4)) = q11EdgeS002G015082P00AtanRatio := by
  have hBridge1 : q11EdgeS002G015082P00AtanReduced = N3.frac (840187958450000000000) (10771225701059443700679) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS002G015082P00AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS002G015082P00AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS002G015082P00AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS002G015082P00AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (10771225701059443700679 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (10771225701059443700679 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((840187958450000000000 : Int) * 1 - (0 : Int) * 10771225701059443700679) * (10771225701059443700679 : Int) = (840187958450000000000 : Int) * 10771225701059443700679 * 1 := rfl
  have hBridge16 : (q11EdgeS002G015082P00AtanReduced - ((q11EdgeS002G015082P00AtanIndex : Rat) / (4 : Rat))) = N3.frac (840187958450000000000) (10771225701059443700679) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (10771225701059443700679 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (840187958450000000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 10771225701059443700679 * 1 := rfl
  have hBridge22 : (q11EdgeS002G015082P00AtanReduced * ((q11EdgeS002G015082P00AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS002G015082P00AtanReduced * ((q11EdgeS002G015082P00AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (10771225701059443700679 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (10771225701059443700679 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (840187958450000000000 : Int) * 1 * (10771225701059443700679 : Int) = (840187958450000000000 : Int) * 10771225701059443700679 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS002G015082P00AtanReduced - ((q11EdgeS002G015082P00AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS002G015082P00AtanReduced * ((q11EdgeS002G015082P00AtanIndex : Rat) / (4 : Rat))))) = N3.frac (840187958450000000000) (10771225701059443700679) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS002G015082P00AtanRatio = N3.frac (840187958450000000000) (10771225701059443700679) := rfl
  have hInt35 : (10771225701059443700679 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (10771225701059443700679 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (840187958450000000000 : Int) * 10771225701059443700679 = (840187958450000000000 : Int) * 10771225701059443700679 := rfl
  have hBridge38 : ((q11EdgeS002G015082P00AtanReduced - ((q11EdgeS002G015082P00AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS002G015082P00AtanReduced * ((q11EdgeS002G015082P00AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS002G015082P00AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS002G015082P00AtanDown_exact : rdn q11EdgeS002G015082P00AtanRatio = q11EdgeS002G015082P00AtanDown := by
  have hBridge1 : q11EdgeS002G015082P00AtanRatio = N3.frac (840187958450000000000) (10771225701059443700679) := rfl
  have hInt2 : 0 < (10771225701059443700679 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (85765209593 : Int) * 10771225701059443700679 ≤ (840187958450000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 8282202766482008586353 rfl
  have hInt4 : (840187958450000000000 : Int) * 1099511627776 < ((85765209593 : Int)+1) * 10771225701059443700679 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2489022934577435114325 rfl
  have hBridge5 : (rdn q11EdgeS002G015082P00AtanRatio) = N3.frac (85765209593) 1099511627776 := root129_rdn_cert (85765209593 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS002G015082P00AtanDown = N3.frac (85765209593) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (85765209593 : Int) * 1099511627776 = (85765209593 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS002G015082P00AtanRatio) = q11EdgeS002G015082P00AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS002G015082P00AtanUp_exact : rup q11EdgeS002G015082P00AtanRatio = q11EdgeS002G015082P00AtanUp := by
  have hBridge1 : q11EdgeS002G015082P00AtanRatio = N3.frac (840187958450000000000) (10771225701059443700679) := rfl
  have hInt2 : 0 < (10771225701059443700679 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((85765209594 : Int)-1) * 10771225701059443700679 < (840187958450000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 8282202766482008586352 rfl
  have hInt4 : (840187958450000000000 : Int) * 1099511627776 ≤ (85765209594 : Int) * 10771225701059443700679 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2489022934577435114326 rfl
  have hBridge5 : (rup q11EdgeS002G015082P00AtanRatio) = N3.frac (85765209594) 1099511627776 := root129_rup_cert (85765209594 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS002G015082P00AtanUp = N3.frac (42882604797) (549755813888) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (85765209594 : Int) * 549755813888 = (42882604797 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS002G015082P00AtanRatio) = q11EdgeS002G015082P00AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS002G015082P00AtanH0 : Rat := ((1275630695788110700151990389314278355090166175328719919381453021992561404504023189975510659145198684189957840461543854016419 : Rat) / (495 * 2 ^ 400))
def q11EdgeS002G015082P00AtanH1 : Rat := ((351156788132437649713733933512747804804418487019014032004545753859599704283996103714484059512967149 : Rat) / (495 * 2 ^ 320))
def q11EdgeS002G015082P00AtanH2 : Rat := ((174161237468018660618117811161445456881951475763643591639115420317858755459 : Rat) / (495 * 2 ^ 240))
def q11EdgeS002G015082P00AtanH3 : Rat := ((144007351285307610281701551600225378258807649507039 : Rat) / (693 * 2 ^ 160))
def q11EdgeS002G015082P00AtanH4 : Rat := ((13231982975172139948737095 : Rat) / (99 * 2 ^ 80))
def q11EdgeS002G015082P00AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS002G015082P00AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS002G015082P00AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS002G015082P00AtanP1 : Rat := ((7355671176531219225649 : Rat) / (1 * 2 ^ 80))
def q11EdgeS002G015082P00AtanP2 : Rat := ((54105898457252170868768972252147123179471201 : Rat) / (1 * 2 ^ 160))
def q11EdgeS002G015082P00AtanP3 : Rat := ((397985197762334754904335729735494087120220950470824086248516034449 : Rat) / (1 * 2 ^ 240))
def q11EdgeS002G015082P00AtanP4 : Rat := ((2927448247866482843687918560680901392171454604679986277863645320434167019219357988382401 : Rat) / (1 * 2 ^ 320))
def q11EdgeS002G015082P00AtanP5 : Rat := ((21533346697618308141172890928800952909315323741369695953897200463779557565971090256801811752432997397319403249 : Rat) / (1 * 2 ^ 400))
def q11EdgeS002G015082P00AtanP6 : Rat := ((158392217637924704802251821640892373250212447336041351284625617749780962840164167293282506450887993821133078713350096606256554733601 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS002G015082P00AtanH6_exact : hsum (-q11EdgeS002G015082P00AtanDown ^ 2) 6 0 = q11EdgeS002G015082P00AtanH6 := by
  have hBridge1 : q11EdgeS002G015082P00AtanDown = N3.frac (85765209593) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (85765209593 : Int) * (85765209593 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (7355671176531219225649 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G015082P00AtanDown * q11EdgeS002G015082P00AtanDown) = N3.frac (7355671176531219225649) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G015082P00AtanDown ^ 2) = (q11EdgeS002G015082P00AtanDown * q11EdgeS002G015082P00AtanDown) := pow_two q11EdgeS002G015082P00AtanDown
  have hBridge8 : (q11EdgeS002G015082P00AtanDown ^ 2) = N3.frac (7355671176531219225649) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G015082P00AtanDown ^ 2)) = N3.frac (-7355671176531219225649) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (7355671176531219225649) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G015082P00AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS002G015082P00AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS002G015082P00AtanH5_exact : hsum (-q11EdgeS002G015082P00AtanDown ^ 2) 5 1 = q11EdgeS002G015082P00AtanH5 := by
  have hBridge1 : q11EdgeS002G015082P00AtanDown = N3.frac (85765209593) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (85765209593 : Int) * (85765209593 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (7355671176531219225649 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G015082P00AtanDown * q11EdgeS002G015082P00AtanDown) = N3.frac (7355671176531219225649) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G015082P00AtanDown ^ 2) = (q11EdgeS002G015082P00AtanDown * q11EdgeS002G015082P00AtanDown) := pow_two q11EdgeS002G015082P00AtanDown
  have hBridge8 : (q11EdgeS002G015082P00AtanDown ^ 2) = N3.frac (7355671176531219225649) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G015082P00AtanDown ^ 2)) = N3.frac (-7355671176531219225649) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (7355671176531219225649) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G015082P00AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G015082P00AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-7355671176531219225649 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS002G015082P00AtanDown ^ 2)) * q11EdgeS002G015082P00AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS002G015082P00AtanDown ^ 2)) * q11EdgeS002G015082P00AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS002G015082P00AtanDown ^ 2)) * q11EdgeS002G015082P00AtanH6)) = q11EdgeS002G015082P00AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G015082P00AtanDown ^ 2) 5 0 q11EdgeS002G015082P00AtanH6 q11EdgeS002G015082P00AtanH5 q11EdgeS002G015082P00AtanH6_exact hBridge33
private theorem root158SharedFracBridge_23938568b602c7ed : q11EdgeS002G015082P00AtanH4 = N3.frac (13231982975172139948737095) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS002G015082P00AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G015082P00AtanH4_exact : hsum (-q11EdgeS002G015082P00AtanDown ^ 2) 4 2 = q11EdgeS002G015082P00AtanH4 := by
  have hBridge1 : q11EdgeS002G015082P00AtanDown = N3.frac (85765209593) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (85765209593 : Int) * (85765209593 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (7355671176531219225649 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G015082P00AtanDown * q11EdgeS002G015082P00AtanDown) = N3.frac (7355671176531219225649) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G015082P00AtanDown ^ 2) = (q11EdgeS002G015082P00AtanDown * q11EdgeS002G015082P00AtanDown) := pow_two q11EdgeS002G015082P00AtanDown
  have hBridge8 : (q11EdgeS002G015082P00AtanDown ^ 2) = N3.frac (7355671176531219225649) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G015082P00AtanDown ^ 2)) = N3.frac (-7355671176531219225649) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (7355671176531219225649) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G015082P00AtanH4 = N3.frac (13231982975172139948737095) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_23938568b602c7ed
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G015082P00AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-7355671176531219225649 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-7355671176531219225649 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS002G015082P00AtanDown ^ 2)) * q11EdgeS002G015082P00AtanH5) = N3.frac (-7355671176531219225649) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-7355671176531219225649 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13231982975172139948737095 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS002G015082P00AtanDown ^ 2)) * q11EdgeS002G015082P00AtanH5)) = N3.frac (13231982975172139948737095) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (13231982975172139948737095 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13231982975172139948737095 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS002G015082P00AtanDown ^ 2)) * q11EdgeS002G015082P00AtanH5)) = q11EdgeS002G015082P00AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G015082P00AtanDown ^ 2) 4 1 q11EdgeS002G015082P00AtanH5 q11EdgeS002G015082P00AtanH4 q11EdgeS002G015082P00AtanH5_exact hBridge33
private theorem root158SharedFracBridge_f8fcda9609977530 : q11EdgeS002G015082P00AtanH3 = N3.frac (144007351285307610281701551600225378258807649507039) (((693 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS002G015082P00AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G015082P00AtanH3_exact : hsum (-q11EdgeS002G015082P00AtanDown ^ 2) 3 3 = q11EdgeS002G015082P00AtanH3 := by
  have hBridge1 : q11EdgeS002G015082P00AtanDown = N3.frac (85765209593) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (85765209593 : Int) * (85765209593 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (7355671176531219225649 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G015082P00AtanDown * q11EdgeS002G015082P00AtanDown) = N3.frac (7355671176531219225649) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G015082P00AtanDown ^ 2) = (q11EdgeS002G015082P00AtanDown * q11EdgeS002G015082P00AtanDown) := pow_two q11EdgeS002G015082P00AtanDown
  have hBridge8 : (q11EdgeS002G015082P00AtanDown ^ 2) = N3.frac (7355671176531219225649) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G015082P00AtanDown ^ 2)) = N3.frac (-7355671176531219225649) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (7355671176531219225649) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G015082P00AtanH3 = N3.frac (144007351285307610281701551600225378258807649507039) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_f8fcda9609977530
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G015082P00AtanH4 = N3.frac (13231982975172139948737095) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_23938568b602c7ed
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-7355671176531219225649 : Int) * (13231982975172139948737095 : Int) * (((99 * 2 ^ 160 : Nat) : Int) : Int) = (-97330115778825517209035262669520098161381749655 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G015082P00AtanDown ^ 2)) * q11EdgeS002G015082P00AtanH4) = N3.frac (-97330115778825517209035262669520098161381749655) (((99 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 160 : Nat) : Int) + (-97330115778825517209035262669520098161381749655 : Int) * 7) * (((693 * 2 ^ 160 : Nat) : Int) : Int) = (144007351285307610281701551600225378258807649507039 : Int) * 7 * ((99 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS002G015082P00AtanDown ^ 2)) * q11EdgeS002G015082P00AtanH4)) = N3.frac (144007351285307610281701551600225378258807649507039) (((693 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (144007351285307610281701551600225378258807649507039 : Int) * ((693 * 2 ^ 160 : Nat) : Int) = (144007351285307610281701551600225378258807649507039 : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS002G015082P00AtanDown ^ 2)) * q11EdgeS002G015082P00AtanH4)) = q11EdgeS002G015082P00AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G015082P00AtanDown ^ 2) 3 2 q11EdgeS002G015082P00AtanH4 q11EdgeS002G015082P00AtanH3 q11EdgeS002G015082P00AtanH4_exact hBridge33
private theorem root158SharedFracBridge_fdf2bf0153b99b8a : q11EdgeS002G015082P00AtanH2 = N3.frac (174161237468018660618117811161445456881951475763643591639115420317858755459) (((495 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS002G015082P00AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G015082P00AtanH2_exact : hsum (-q11EdgeS002G015082P00AtanDown ^ 2) 2 4 = q11EdgeS002G015082P00AtanH2 := by
  have hBridge1 : q11EdgeS002G015082P00AtanDown = N3.frac (85765209593) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (85765209593 : Int) * (85765209593 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (7355671176531219225649 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G015082P00AtanDown * q11EdgeS002G015082P00AtanDown) = N3.frac (7355671176531219225649) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G015082P00AtanDown ^ 2) = (q11EdgeS002G015082P00AtanDown * q11EdgeS002G015082P00AtanDown) := pow_two q11EdgeS002G015082P00AtanDown
  have hBridge8 : (q11EdgeS002G015082P00AtanDown ^ 2) = N3.frac (7355671176531219225649) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G015082P00AtanDown ^ 2)) = N3.frac (-7355671176531219225649) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (7355671176531219225649) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G015082P00AtanH2 = N3.frac (174161237468018660618117811161445456881951475763643591639115420317858755459) (((495 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_fdf2bf0153b99b8a
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G015082P00AtanH3 = N3.frac (144007351285307610281701551600225378258807649507039) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_f8fcda9609977530
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((99 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-7355671176531219225649 : Int) * (144007351285307610281701551600225378258807649507039 : Int) * (((99 * 2 ^ 240 : Nat) : Int) : Int) = (-151324389008277602125728282420695236993886005408537042984718722022120473 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G015082P00AtanDown ^ 2)) * q11EdgeS002G015082P00AtanH3) = N3.frac (-151324389008277602125728282420695236993886005408537042984718722022120473) (((99 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((495 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 240 : Nat) : Int) + (-151324389008277602125728282420695236993886005408537042984718722022120473 : Int) * 5) * (((495 * 2 ^ 240 : Nat) : Int) : Int) = (174161237468018660618117811161445456881951475763643591639115420317858755459 : Int) * 5 * ((99 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS002G015082P00AtanDown ^ 2)) * q11EdgeS002G015082P00AtanH3)) = N3.frac (174161237468018660618117811161445456881951475763643591639115420317858755459) (((495 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((495 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt31 : (((495 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt32 : (174161237468018660618117811161445456881951475763643591639115420317858755459 : Int) * ((495 * 2 ^ 240 : Nat) : Int) = (174161237468018660618117811161445456881951475763643591639115420317858755459 : Int) * ((495 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS002G015082P00AtanDown ^ 2)) * q11EdgeS002G015082P00AtanH3)) = q11EdgeS002G015082P00AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G015082P00AtanDown ^ 2) 2 3 q11EdgeS002G015082P00AtanH3 q11EdgeS002G015082P00AtanH2 q11EdgeS002G015082P00AtanH3_exact hBridge33
private theorem root158SharedFracBridge_17b089c7c7a8e756 : q11EdgeS002G015082P00AtanH1 = N3.frac (351156788132437649713733933512747804804418487019014032004545753859599704283996103714484059512967149) (((495 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS002G015082P00AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G015082P00AtanH1_exact : hsum (-q11EdgeS002G015082P00AtanDown ^ 2) 1 5 = q11EdgeS002G015082P00AtanH1 := by
  have hBridge1 : q11EdgeS002G015082P00AtanDown = N3.frac (85765209593) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (85765209593 : Int) * (85765209593 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (7355671176531219225649 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G015082P00AtanDown * q11EdgeS002G015082P00AtanDown) = N3.frac (7355671176531219225649) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G015082P00AtanDown ^ 2) = (q11EdgeS002G015082P00AtanDown * q11EdgeS002G015082P00AtanDown) := pow_two q11EdgeS002G015082P00AtanDown
  have hBridge8 : (q11EdgeS002G015082P00AtanDown ^ 2) = N3.frac (7355671176531219225649) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G015082P00AtanDown ^ 2)) = N3.frac (-7355671176531219225649) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (7355671176531219225649) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G015082P00AtanH1 = N3.frac (351156788132437649713733933512747804804418487019014032004545753859599704283996103714484059512967149) (((495 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_17b089c7c7a8e756
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G015082P00AtanH2 = N3.frac (174161237468018660618117811161445456881951475763643591639115420317858755459) (((495 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_fdf2bf0153b99b8a
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((495 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt22 : (((495 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt23 : (-7355671176531219225649 : Int) * (174161237468018660618117811161445456881951475763643591639115420317858755459 : Int) * (((495 * 2 ^ 320 : Nat) : Int) : Int) = (-1281072794512513881444648005228294105027759169833675036716111431066550469809587039304684831567891 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((495 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G015082P00AtanDown ^ 2)) * q11EdgeS002G015082P00AtanH2) = N3.frac (-1281072794512513881444648005228294105027759169833675036716111431066550469809587039304684831567891) (((495 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((495 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt27 : (((495 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt28 : ((1 : Int) * ((495 * 2 ^ 320 : Nat) : Int) + (-1281072794512513881444648005228294105027759169833675036716111431066550469809587039304684831567891 : Int) * 3) * (((495 * 2 ^ 320 : Nat) : Int) : Int) = (351156788132437649713733933512747804804418487019014032004545753859599704283996103714484059512967149 : Int) * 3 * ((495 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS002G015082P00AtanDown ^ 2)) * q11EdgeS002G015082P00AtanH2)) = N3.frac (351156788132437649713733933512747804804418487019014032004545753859599704283996103714484059512967149) (((495 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((495 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt31 : (((495 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt32 : (351156788132437649713733933512747804804418487019014032004545753859599704283996103714484059512967149 : Int) * ((495 * 2 ^ 320 : Nat) : Int) = (351156788132437649713733933512747804804418487019014032004545753859599704283996103714484059512967149 : Int) * ((495 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS002G015082P00AtanDown ^ 2)) * q11EdgeS002G015082P00AtanH2)) = q11EdgeS002G015082P00AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G015082P00AtanDown ^ 2) 1 4 q11EdgeS002G015082P00AtanH2 q11EdgeS002G015082P00AtanH1 q11EdgeS002G015082P00AtanH2_exact hBridge33
private theorem root158SharedFracBridge_6f8a7621476d7872 : q11EdgeS002G015082P00AtanH0 = N3.frac (1275630695788110700151990389314278355090166175328719919381453021992561404504023189975510659145198684189957840461543854016419) (((495 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS002G015082P00AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G015082P00AtanH0_exact : hsum (-q11EdgeS002G015082P00AtanDown ^ 2) 0 6 = q11EdgeS002G015082P00AtanH0 := by
  have hBridge1 : q11EdgeS002G015082P00AtanDown = N3.frac (85765209593) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (85765209593 : Int) * (85765209593 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (7355671176531219225649 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G015082P00AtanDown * q11EdgeS002G015082P00AtanDown) = N3.frac (7355671176531219225649) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G015082P00AtanDown ^ 2) = (q11EdgeS002G015082P00AtanDown * q11EdgeS002G015082P00AtanDown) := pow_two q11EdgeS002G015082P00AtanDown
  have hBridge8 : (q11EdgeS002G015082P00AtanDown ^ 2) = N3.frac (7355671176531219225649) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G015082P00AtanDown ^ 2)) = N3.frac (-7355671176531219225649) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (7355671176531219225649) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G015082P00AtanH0 = N3.frac (1275630695788110700151990389314278355090166175328719919381453021992561404504023189975510659145198684189957840461543854016419) (((495 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_6f8a7621476d7872
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G015082P00AtanH1 = N3.frac (351156788132437649713733933512747804804418487019014032004545753859599704283996103714484059512967149) (((495 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_17b089c7c7a8e756
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((495 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt22 : (((495 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt23 : (-7355671176531219225649 : Int) * (351156788132437649713733933512747804804418487019014032004545753859599704283996103714484059512967149 : Int) * (((495 * 2 ^ 400 : Nat) : Int) : Int) = (-2582993864909051727689600827212522703038192121745719469723359495059168394313201366163790728469542370814229664966155204701 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((495 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G015082P00AtanDown ^ 2)) * q11EdgeS002G015082P00AtanH1) = N3.frac (-2582993864909051727689600827212522703038192121745719469723359495059168394313201366163790728469542370814229664966155204701) (((495 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((495 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt27 : (((495 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt28 : ((1 : Int) * ((495 * 2 ^ 400 : Nat) : Int) + (-2582993864909051727689600827212522703038192121745719469723359495059168394313201366163790728469542370814229664966155204701 : Int) * 1) * (((495 * 2 ^ 400 : Nat) : Int) : Int) = (1275630695788110700151990389314278355090166175328719919381453021992561404504023189975510659145198684189957840461543854016419 : Int) * 1 * ((495 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS002G015082P00AtanDown ^ 2)) * q11EdgeS002G015082P00AtanH1)) = N3.frac (1275630695788110700151990389314278355090166175328719919381453021992561404504023189975510659145198684189957840461543854016419) (((495 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((495 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt31 : (((495 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt32 : (1275630695788110700151990389314278355090166175328719919381453021992561404504023189975510659145198684189957840461543854016419 : Int) * ((495 * 2 ^ 400 : Nat) : Int) = (1275630695788110700151990389314278355090166175328719919381453021992561404504023189975510659145198684189957840461543854016419 : Int) * ((495 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS002G015082P00AtanDown ^ 2)) * q11EdgeS002G015082P00AtanH1)) = q11EdgeS002G015082P00AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G015082P00AtanDown ^ 2) 0 5 q11EdgeS002G015082P00AtanH1 q11EdgeS002G015082P00AtanH0 q11EdgeS002G015082P00AtanH1_exact hBridge33
theorem q11EdgeS002G015082P00AtanP0_exact : (q11EdgeS002G015082P00AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS002G015082P00AtanP0 := by
  have hBridge1 : q11EdgeS002G015082P00AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS002G015082P00AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_bb2a8067d27ac8cd : q11EdgeS002G015082P00AtanP1 = N3.frac (7355671176531219225649) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS002G015082P00AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G015082P00AtanP1_exact : (q11EdgeS002G015082P00AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS002G015082P00AtanP1 := by
  have hBridge1 : q11EdgeS002G015082P00AtanP1 = N3.frac (7355671176531219225649) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_bb2a8067d27ac8cd
  have hBridge2 : q11EdgeS002G015082P00AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS002G015082P00AtanDown = N3.frac (85765209593) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (85765209593 : Int) * (85765209593 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (7355671176531219225649 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G015082P00AtanDown * q11EdgeS002G015082P00AtanDown) = N3.frac (7355671176531219225649) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G015082P00AtanDown ^ 2) = (q11EdgeS002G015082P00AtanDown * q11EdgeS002G015082P00AtanDown) := pow_two q11EdgeS002G015082P00AtanDown
  have hBridge10 : (q11EdgeS002G015082P00AtanDown ^ 2) = N3.frac (7355671176531219225649) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (7355671176531219225649 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (7355671176531219225649 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G015082P00AtanP0 * (q11EdgeS002G015082P00AtanDown ^ 2)) = N3.frac (7355671176531219225649) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (7355671176531219225649 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (7355671176531219225649 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G015082P00AtanP0 * (q11EdgeS002G015082P00AtanDown ^ 2)) = q11EdgeS002G015082P00AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G015082P00AtanDown ^ 2) 0 q11EdgeS002G015082P00AtanP0 q11EdgeS002G015082P00AtanP1 q11EdgeS002G015082P00AtanP0_exact hBridge19
private theorem root158SharedFracBridge_4723332ce2768636 : q11EdgeS002G015082P00AtanP2 = N3.frac (54105898457252170868768972252147123179471201) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS002G015082P00AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G015082P00AtanP2_exact : (q11EdgeS002G015082P00AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS002G015082P00AtanP2 := by
  have hBridge1 : q11EdgeS002G015082P00AtanP2 = N3.frac (54105898457252170868768972252147123179471201) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_4723332ce2768636
  have hBridge2 : q11EdgeS002G015082P00AtanP1 = N3.frac (7355671176531219225649) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_bb2a8067d27ac8cd
  have hBridge3 : q11EdgeS002G015082P00AtanDown = N3.frac (85765209593) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (85765209593 : Int) * (85765209593 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (7355671176531219225649 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G015082P00AtanDown * q11EdgeS002G015082P00AtanDown) = N3.frac (7355671176531219225649) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G015082P00AtanDown ^ 2) = (q11EdgeS002G015082P00AtanDown * q11EdgeS002G015082P00AtanDown) := pow_two q11EdgeS002G015082P00AtanDown
  have hBridge10 : (q11EdgeS002G015082P00AtanDown ^ 2) = N3.frac (7355671176531219225649) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (7355671176531219225649 : Int) * (7355671176531219225649 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (54105898457252170868768972252147123179471201 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G015082P00AtanP1 * (q11EdgeS002G015082P00AtanDown ^ 2)) = N3.frac (54105898457252170868768972252147123179471201) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (54105898457252170868768972252147123179471201 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (54105898457252170868768972252147123179471201 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G015082P00AtanP1 * (q11EdgeS002G015082P00AtanDown ^ 2)) = q11EdgeS002G015082P00AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G015082P00AtanDown ^ 2) 1 q11EdgeS002G015082P00AtanP1 q11EdgeS002G015082P00AtanP2 q11EdgeS002G015082P00AtanP1_exact hBridge19
private theorem root158SharedFracBridge_87579807e2f6fffe : q11EdgeS002G015082P00AtanP3 = N3.frac (397985197762334754904335729735494087120220950470824086248516034449) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS002G015082P00AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G015082P00AtanP3_exact : (q11EdgeS002G015082P00AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS002G015082P00AtanP3 := by
  have hBridge1 : q11EdgeS002G015082P00AtanP3 = N3.frac (397985197762334754904335729735494087120220950470824086248516034449) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_87579807e2f6fffe
  have hBridge2 : q11EdgeS002G015082P00AtanP2 = N3.frac (54105898457252170868768972252147123179471201) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_4723332ce2768636
  have hBridge3 : q11EdgeS002G015082P00AtanDown = N3.frac (85765209593) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (85765209593 : Int) * (85765209593 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (7355671176531219225649 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G015082P00AtanDown * q11EdgeS002G015082P00AtanDown) = N3.frac (7355671176531219225649) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G015082P00AtanDown ^ 2) = (q11EdgeS002G015082P00AtanDown * q11EdgeS002G015082P00AtanDown) := pow_two q11EdgeS002G015082P00AtanDown
  have hBridge10 : (q11EdgeS002G015082P00AtanDown ^ 2) = N3.frac (7355671176531219225649) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (54105898457252170868768972252147123179471201 : Int) * (7355671176531219225649 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (397985197762334754904335729735494087120220950470824086248516034449 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G015082P00AtanP2 * (q11EdgeS002G015082P00AtanDown ^ 2)) = N3.frac (397985197762334754904335729735494087120220950470824086248516034449) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (397985197762334754904335729735494087120220950470824086248516034449 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (397985197762334754904335729735494087120220950470824086248516034449 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G015082P00AtanP2 * (q11EdgeS002G015082P00AtanDown ^ 2)) = q11EdgeS002G015082P00AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G015082P00AtanDown ^ 2) 2 q11EdgeS002G015082P00AtanP2 q11EdgeS002G015082P00AtanP3 q11EdgeS002G015082P00AtanP2_exact hBridge19
private theorem root158SharedFracBridge_727e6ff18de7a591 : q11EdgeS002G015082P00AtanP4 = N3.frac (2927448247866482843687918560680901392171454604679986277863645320434167019219357988382401) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS002G015082P00AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G015082P00AtanP4_exact : (q11EdgeS002G015082P00AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS002G015082P00AtanP4 := by
  have hBridge1 : q11EdgeS002G015082P00AtanP4 = N3.frac (2927448247866482843687918560680901392171454604679986277863645320434167019219357988382401) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_727e6ff18de7a591
  have hBridge2 : q11EdgeS002G015082P00AtanP3 = N3.frac (397985197762334754904335729735494087120220950470824086248516034449) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_87579807e2f6fffe
  have hBridge3 : q11EdgeS002G015082P00AtanDown = N3.frac (85765209593) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (85765209593 : Int) * (85765209593 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (7355671176531219225649 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G015082P00AtanDown * q11EdgeS002G015082P00AtanDown) = N3.frac (7355671176531219225649) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G015082P00AtanDown ^ 2) = (q11EdgeS002G015082P00AtanDown * q11EdgeS002G015082P00AtanDown) := pow_two q11EdgeS002G015082P00AtanDown
  have hBridge10 : (q11EdgeS002G015082P00AtanDown ^ 2) = N3.frac (7355671176531219225649) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (397985197762334754904335729735494087120220950470824086248516034449 : Int) * (7355671176531219225649 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (2927448247866482843687918560680901392171454604679986277863645320434167019219357988382401 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G015082P00AtanP3 * (q11EdgeS002G015082P00AtanDown ^ 2)) = N3.frac (2927448247866482843687918560680901392171454604679986277863645320434167019219357988382401) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (2927448247866482843687918560680901392171454604679986277863645320434167019219357988382401 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (2927448247866482843687918560680901392171454604679986277863645320434167019219357988382401 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G015082P00AtanP3 * (q11EdgeS002G015082P00AtanDown ^ 2)) = q11EdgeS002G015082P00AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G015082P00AtanDown ^ 2) 3 q11EdgeS002G015082P00AtanP3 q11EdgeS002G015082P00AtanP4 q11EdgeS002G015082P00AtanP3_exact hBridge19
private theorem root158SharedFracBridge_20765770a9b0baae : q11EdgeS002G015082P00AtanP5 = N3.frac (21533346697618308141172890928800952909315323741369695953897200463779557565971090256801811752432997397319403249) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS002G015082P00AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G015082P00AtanP5_exact : (q11EdgeS002G015082P00AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS002G015082P00AtanP5 := by
  have hBridge1 : q11EdgeS002G015082P00AtanP5 = N3.frac (21533346697618308141172890928800952909315323741369695953897200463779557565971090256801811752432997397319403249) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_20765770a9b0baae
  have hBridge2 : q11EdgeS002G015082P00AtanP4 = N3.frac (2927448247866482843687918560680901392171454604679986277863645320434167019219357988382401) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_727e6ff18de7a591
  have hBridge3 : q11EdgeS002G015082P00AtanDown = N3.frac (85765209593) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (85765209593 : Int) * (85765209593 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (7355671176531219225649 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G015082P00AtanDown * q11EdgeS002G015082P00AtanDown) = N3.frac (7355671176531219225649) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G015082P00AtanDown ^ 2) = (q11EdgeS002G015082P00AtanDown * q11EdgeS002G015082P00AtanDown) := pow_two q11EdgeS002G015082P00AtanDown
  have hBridge10 : (q11EdgeS002G015082P00AtanDown ^ 2) = N3.frac (7355671176531219225649) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (2927448247866482843687918560680901392171454604679986277863645320434167019219357988382401 : Int) * (7355671176531219225649 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (21533346697618308141172890928800952909315323741369695953897200463779557565971090256801811752432997397319403249 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G015082P00AtanP4 * (q11EdgeS002G015082P00AtanDown ^ 2)) = N3.frac (21533346697618308141172890928800952909315323741369695953897200463779557565971090256801811752432997397319403249) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (21533346697618308141172890928800952909315323741369695953897200463779557565971090256801811752432997397319403249 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (21533346697618308141172890928800952909315323741369695953897200463779557565971090256801811752432997397319403249 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G015082P00AtanP4 * (q11EdgeS002G015082P00AtanDown ^ 2)) = q11EdgeS002G015082P00AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G015082P00AtanDown ^ 2) 4 q11EdgeS002G015082P00AtanP4 q11EdgeS002G015082P00AtanP5 q11EdgeS002G015082P00AtanP4_exact hBridge19
private theorem root158SharedFracBridge_234d1ff1c6dcdbe9 : q11EdgeS002G015082P00AtanP6 = N3.frac (158392217637924704802251821640892373250212447336041351284625617749780962840164167293282506450887993821133078713350096606256554733601) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS002G015082P00AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G015082P00AtanP6_exact : (q11EdgeS002G015082P00AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS002G015082P00AtanP6 := by
  have hBridge1 : q11EdgeS002G015082P00AtanP6 = N3.frac (158392217637924704802251821640892373250212447336041351284625617749780962840164167293282506450887993821133078713350096606256554733601) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_234d1ff1c6dcdbe9
  have hBridge2 : q11EdgeS002G015082P00AtanP5 = N3.frac (21533346697618308141172890928800952909315323741369695953897200463779557565971090256801811752432997397319403249) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_20765770a9b0baae
  have hBridge3 : q11EdgeS002G015082P00AtanDown = N3.frac (85765209593) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (85765209593 : Int) * (85765209593 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (7355671176531219225649 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G015082P00AtanDown * q11EdgeS002G015082P00AtanDown) = N3.frac (7355671176531219225649) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G015082P00AtanDown ^ 2) = (q11EdgeS002G015082P00AtanDown * q11EdgeS002G015082P00AtanDown) := pow_two q11EdgeS002G015082P00AtanDown
  have hBridge10 : (q11EdgeS002G015082P00AtanDown ^ 2) = N3.frac (7355671176531219225649) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (21533346697618308141172890928800952909315323741369695953897200463779557565971090256801811752432997397319403249 : Int) * (7355671176531219225649 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (158392217637924704802251821640892373250212447336041351284625617749780962840164167293282506450887993821133078713350096606256554733601 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G015082P00AtanP5 * (q11EdgeS002G015082P00AtanDown ^ 2)) = N3.frac (158392217637924704802251821640892373250212447336041351284625617749780962840164167293282506450887993821133078713350096606256554733601) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (158392217637924704802251821640892373250212447336041351284625617749780962840164167293282506450887993821133078713350096606256554733601 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (158392217637924704802251821640892373250212447336041351284625617749780962840164167293282506450887993821133078713350096606256554733601 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G015082P00AtanP5 * (q11EdgeS002G015082P00AtanDown ^ 2)) = q11EdgeS002G015082P00AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G015082P00AtanDown ^ 2) 5 q11EdgeS002G015082P00AtanP5 q11EdgeS002G015082P00AtanP6 q11EdgeS002G015082P00AtanP5_exact hBridge19
def q11EdgeS002G015082P00AtanSeries : QI := ⟨((1719408700172757937957610946848679998105540956601906047421562184398695450042635299581944039716698494029381776823921494735020433082092572629029537384494519585961 : Rat) / (6435 * 2 ^ 520)), ((1719408700192859838575220537374476564882550364995093922530217051284860007525170365315903981226295436125365401233852507436560794579849376520023496292824684917591 : Rat) / (6435 * 2 ^ 520))⟩
def q11EdgeS002G015082P00AtanShifted : QI := ⟨((1719408700172757937957610946848679998105540956601906047421562184398695450042635299581944039716698494029381776823921494735020433082092572629029537384494519585961 : Rat) / (6435 * 2 ^ 520)), ((1719408700192859838575220537374476564882550364995093922530217051284860007525170365315903981226295436125365401233852507436560794579849376520023496292824684917591 : Rat) / (6435 * 2 ^ 520))⟩
def q11EdgeS002G015082P00AtanPositive : QI := ⟨((628958395334712223103133097397135447282939684372082249139856265070061389372655554209153006508880350226940096681699154748063985378374630467812205652544045154786386304393624901 : Rat) / (122737884521484375 * 2 ^ 520)), ((628958395335095636431838828271829274922839524488552772754577122829102603042550125449265451719766480251554531927767578264427846765766049920377707035186325863842568873518482107 : Rat) / (122737884521484375 * 2 ^ 520))⟩
def q11EdgeS002G015082P00AtanValue : QI := ⟨((820758464777 : Rat) / 549755813888), ((410379232389 : Rat) / 274877906944)⟩
private theorem root158SharedFracBridge_fcf5ce5c8dd01e78 : q11EdgeS002G015082P00AtanSeries.lo = N3.frac (1719408700172757937957610946848679998105540956601906047421562184398695450042635299581944039716698494029381776823921494735020433082092572629029537384494519585961) (((6435 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G015082P00AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_a7534262ba9a941e : q11EdgeS002G015082P00AtanSeries.hi = N3.frac (1719408700192859838575220537374476564882550364995093922530217051284860007525170365315903981226295436125365401233852507436560794579849376520023496292824684917591) (((6435 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G015082P00AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G015082P00AtanSeries_exact : atser q11EdgeS002G015082P00AtanRatio = q11EdgeS002G015082P00AtanSeries := by
  refine q11Atser082_exact q11EdgeS002G015082P00AtanRatio q11EdgeS002G015082P00AtanDown q11EdgeS002G015082P00AtanUp q11EdgeS002G015082P00AtanH0 q11EdgeS002G015082P00AtanP6 q11EdgeS002G015082P00AtanSeries
    q11EdgeS002G015082P00AtanDown_exact q11EdgeS002G015082P00AtanUp_exact q11EdgeS002G015082P00AtanH0_exact q11EdgeS002G015082P00AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G015082P00AtanDown = N3.frac (85765209593) (1099511627776) := rfl
  have hBridge5 : q11EdgeS002G015082P00AtanUp = N3.frac (42882604797) (549755813888) := rfl
  have hBridge6 : q11EdgeS002G015082P00AtanH0 = N3.frac (1275630695788110700151990389314278355090166175328719919381453021992561404504023189975510659145198684189957840461543854016419) (((495 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_6f8a7621476d7872
  have hBridge7 : q11EdgeS002G015082P00AtanP6 = N3.frac (158392217637924704802251821640892373250212447336041351284625617749780962840164167293282506450887993821133078713350096606256554733601) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_234d1ff1c6dcdbe9
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt10 : (0 : Int) * 1099511627776 ≤ (85765209593 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 85765209593 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS002G015082P00AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((495 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt14 : (((495 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt15 : (85765209593 : Int) * (1275630695788110700151990389314278355090166175328719919381453021992561404504023189975510659145198684189957840461543854016419 : Int) * (((495 * 2 ^ 440 : Nat) : Int) : Int) = (109404733987531736516021432695660750671851380440266849558144381348075267344210003099982128218793547369179549613017964496079170398307467 : Int) * 1099511627776 * ((495 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS002G015082P00AtanDown * q11EdgeS002G015082P00AtanH0) = N3.frac (109404733987531736516021432695660750671851380440266849558144381348075267344210003099982128218793547369179549613017964496079170398307467) (((495 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (85765209593 : Int) * (158392217637924704802251821640892373250212447336041351284625617749780962840164167293282506450887993821133078713350096606256554733601 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (13584541743616683692917781101397187571359657177553060995840855904847065307828024366436689666720783351036767448595837802622391411857366044634393 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS002G015082P00AtanDown * q11EdgeS002G015082P00AtanP6) = N3.frac (13584541743616683692917781101397187571359657177553060995840855904847065307828024366436689666720783351036767448595837802622391411857366044634393) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (13584541743616683692917781101397187571359657177553060995840855904847065307828024366436689666720783351036767448595837802622391411857366044634393 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (13584541743616683692917781101397187571359657177553060995840855904847065307828024366436689666720783351036767448595837802622391411857366044634393 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS002G015082P00AtanDown * q11EdgeS002G015082P00AtanP6) / (13 : Rat)) = N3.frac (13584541743616683692917781101397187571359657177553060995840855904847065307828024366436689666720783351036767448595837802622391411857366044634393) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((495 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt30 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt32 : ((109404733987531736516021432695660750671851380440266849558144381348075267344210003099982128218793547369179549613017964496079170398307467 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (13584541743616683692917781101397187571359657177553060995840855904847065307828024366436689666720783351036767448595837802622391411857366044634393 : Int) * ((495 * 2 ^ 440 : Nat) : Int)) * (((6435 * 2 ^ 520 : Nat) : Int) : Int) = (1719408700172757937957610946848679998105540956601906047421562184398695450042635299581944039716698494029381776823921494735020433082092572629029537384494519585961 : Int) * ((495 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS002G015082P00AtanDown * q11EdgeS002G015082P00AtanH0) - ((q11EdgeS002G015082P00AtanDown * q11EdgeS002G015082P00AtanP6) / (13 : Rat))) = N3.frac (1719408700172757937957610946848679998105540956601906047421562184398695450042635299581944039716698494029381776823921494735020433082092572629029537384494519585961) (((6435 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((495 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt35 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt37 : ((109404733987531736516021432695660750671851380440266849558144381348075267344210003099982128218793547369179549613017964496079170398307467 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (13584541743616683692917781101397187571359657177553060995840855904847065307828024366436689666720783351036767448595837802622391411857366044634393 : Int) * ((495 * 2 ^ 440 : Nat) : Int)) * (((6435 * 2 ^ 520 : Nat) : Int) : Int) = (1719408700172771386653937127365535986708831339817601693482167961929081332489981098176598789460821266352151830399439021134794542961517168796527276176878707635031 : Int) * ((495 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS002G015082P00AtanDown * q11EdgeS002G015082P00AtanH0) + ((q11EdgeS002G015082P00AtanDown * q11EdgeS002G015082P00AtanP6) / (13 : Rat))) = N3.frac (1719408700172771386653937127365535986708831339817601693482167961929081332489981098176598789460821266352151830399439021134794542961517168796527276176878707635031) (((6435 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((42882604797 : Int) * 1099511627776 - (85765209593 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := rfl
  have hBridge43 : (q11EdgeS002G015082P00AtanUp - q11EdgeS002G015082P00AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt47 : ((1719408700172771386653937127365535986708831339817601693482167961929081332489981098176598789460821266352151830399439021134794542961517168796527276176878707635031 : Int) * 1099511627776 + (1 : Int) * ((6435 * 2 ^ 520 : Nat) : Int)) * (((6435 * 2 ^ 520 : Nat) : Int) : Int) = (1719408700192859838575220537374476564882550364995093922530217051284860007525170365315903981226295436125365401233852507436560794579849376520023496292824684917591 : Int) * ((6435 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS002G015082P00AtanDown * q11EdgeS002G015082P00AtanH0) + ((q11EdgeS002G015082P00AtanDown * q11EdgeS002G015082P00AtanP6) / (13 : Rat))) + (q11EdgeS002G015082P00AtanUp - q11EdgeS002G015082P00AtanDown)) = N3.frac (1719408700192859838575220537374476564882550364995093922530217051284860007525170365315903981226295436125365401233852507436560794579849376520023496292824684917591) (((6435 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS002G015082P00AtanSeries.lo = N3.frac (1719408700172757937957610946848679998105540956601906047421562184398695450042635299581944039716698494029381776823921494735020433082092572629029537384494519585961) (((6435 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_fcf5ce5c8dd01e78
  have hBridge52 : q11EdgeS002G015082P00AtanSeries.hi = N3.frac (1719408700192859838575220537374476564882550364995093922530217051284860007525170365315903981226295436125365401233852507436560794579849376520023496292824684917591) (((6435 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_a7534262ba9a941e
  have hInt53 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt54 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt55 : (1719408700172757937957610946848679998105540956601906047421562184398695450042635299581944039716698494029381776823921494735020433082092572629029537384494519585961 : Int) * ((6435 * 2 ^ 520 : Nat) : Int) = (1719408700172757937957610946848679998105540956601906047421562184398695450042635299581944039716698494029381776823921494735020433082092572629029537384494519585961 : Int) * ((6435 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS002G015082P00AtanDown * q11EdgeS002G015082P00AtanH0) - ((q11EdgeS002G015082P00AtanDown * q11EdgeS002G015082P00AtanP6) / (13 : Rat))) = q11EdgeS002G015082P00AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt58 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt59 : (1719408700192859838575220537374476564882550364995093922530217051284860007525170365315903981226295436125365401233852507436560794579849376520023496292824684917591 : Int) * ((6435 * 2 ^ 520 : Nat) : Int) = (1719408700192859838575220537374476564882550364995093922530217051284860007525170365315903981226295436125365401233852507436560794579849376520023496292824684917591 : Int) * ((6435 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS002G015082P00AtanDown * q11EdgeS002G015082P00AtanH0) + ((q11EdgeS002G015082P00AtanDown * q11EdgeS002G015082P00AtanP6) / (13 : Rat))) + (q11EdgeS002G015082P00AtanUp - q11EdgeS002G015082P00AtanDown)) = q11EdgeS002G015082P00AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_72614aaf8b1e7c04 : q11EdgeS002G015082P00AtanShifted.lo = N3.frac (1719408700172757937957610946848679998105540956601906047421562184398695450042635299581944039716698494029381776823921494735020433082092572629029537384494519585961) (((6435 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G015082P00AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_d42a4bddad8cf8c7 : q11EdgeS002G015082P00AtanShifted.hi = N3.frac (1719408700192859838575220537374476564882550364995093922530217051284860007525170365315903981226295436125365401233852507436560794579849376520023496292824684917591) (((6435 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G015082P00AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G015082P00AtanShifted_exact : atanS q11EdgeS002G015082P00AtanReduced = q11EdgeS002G015082P00AtanShifted := by
  refine q11AtanS082_exact q11EdgeS002G015082P00AtanReduced q11EdgeS002G015082P00AtanRatio q11EdgeS002G015082P00AtanIndex q11EdgeS002G015082P00AtanSeries q11EdgeS002G015082P00AtanShifted
    q11EdgeS002G015082P00AtanIndex_exact q11EdgeS002G015082P00AtanRatio_exact q11EdgeS002G015082P00AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G015082P00AtanSeries.lo = N3.frac (1719408700172757937957610946848679998105540956601906047421562184398695450042635299581944039716698494029381776823921494735020433082092572629029537384494519585961) (((6435 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_fcf5ce5c8dd01e78
  have hBridge5 : q11EdgeS002G015082P00AtanSeries.hi = N3.frac (1719408700192859838575220537374476564882550364995093922530217051284860007525170365315903981226295436125365401233852507436560794579849376520023496292824684917591) (((6435 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_a7534262ba9a941e
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt8 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt9 : ((0 : Int) * ((6435 * 2 ^ 520 : Nat) : Int) + (1719408700172757937957610946848679998105540956601906047421562184398695450042635299581944039716698494029381776823921494735020433082092572629029537384494519585961 : Int) * 1) * (((6435 * 2 ^ 520 : Nat) : Int) : Int) = (1719408700172757937957610946848679998105540956601906047421562184398695450042635299581944039716698494029381776823921494735020433082092572629029537384494519585961 : Int) * 1 * ((6435 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS002G015082P00AtanSeries.lo) = N3.frac (1719408700172757937957610946848679998105540956601906047421562184398695450042635299581944039716698494029381776823921494735020433082092572629029537384494519585961) (((6435 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt13 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt14 : ((0 : Int) * ((6435 * 2 ^ 520 : Nat) : Int) + (1719408700192859838575220537374476564882550364995093922530217051284860007525170365315903981226295436125365401233852507436560794579849376520023496292824684917591 : Int) * 1) * (((6435 * 2 ^ 520 : Nat) : Int) : Int) = (1719408700192859838575220537374476564882550364995093922530217051284860007525170365315903981226295436125365401233852507436560794579849376520023496292824684917591 : Int) * 1 * ((6435 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS002G015082P00AtanSeries.hi) = N3.frac (1719408700192859838575220537374476564882550364995093922530217051284860007525170365315903981226295436125365401233852507436560794579849376520023496292824684917591) (((6435 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS002G015082P00AtanShifted.lo = N3.frac (1719408700172757937957610946848679998105540956601906047421562184398695450042635299581944039716698494029381776823921494735020433082092572629029537384494519585961) (((6435 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_72614aaf8b1e7c04
  have hBridge17 : q11EdgeS002G015082P00AtanShifted.hi = N3.frac (1719408700192859838575220537374476564882550364995093922530217051284860007525170365315903981226295436125365401233852507436560794579849376520023496292824684917591) (((6435 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_d42a4bddad8cf8c7
  have hInt18 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt19 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt20 : (1719408700172757937957610946848679998105540956601906047421562184398695450042635299581944039716698494029381776823921494735020433082092572629029537384494519585961 : Int) * ((6435 * 2 ^ 520 : Nat) : Int) = (1719408700172757937957610946848679998105540956601906047421562184398695450042635299581944039716698494029381776823921494735020433082092572629029537384494519585961 : Int) * ((6435 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS002G015082P00AtanSeries.lo) = q11EdgeS002G015082P00AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt23 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt24 : (1719408700192859838575220537374476564882550364995093922530217051284860007525170365315903981226295436125365401233852507436560794579849376520023496292824684917591 : Int) * ((6435 * 2 ^ 520 : Nat) : Int) = (1719408700192859838575220537374476564882550364995093922530217051284860007525170365315903981226295436125365401233852507436560794579849376520023496292824684917591 : Int) * ((6435 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS002G015082P00AtanSeries.hi) = q11EdgeS002G015082P00AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS002G015082P00AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_14cc318ede186283 : q11EdgeS002G015082P00AtanPositive.lo = N3.frac (628958395334712223103133097397135447282939684372082249139856265070061389372655554209153006508880350226940096681699154748063985378374630467812205652544045154786386304393624901) (((122737884521484375 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G015082P00AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_c206b43e65454c7e : q11EdgeS002G015082P00AtanPositive.hi = N3.frac (628958395335095636431838828271829274922839524488552772754577122829102603042550125449265451719766480251554531927767578264427846765766049920377707035186325863842568873518482107) (((122737884521484375 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G015082P00AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G015082P00AtanPositive_exact : atanP q11EdgeS002G015082P00AtanMagnitude = q11EdgeS002G015082P00AtanPositive := by
  refine q11AtanP082_exact q11EdgeS002G015082P00AtanMagnitude q11EdgeS002G015082P00AtanReduced q11EdgeS002G015082P00AtanShifted q11EdgeS002G015082P00AtanPositive
    q11EdgeS002G015082P00AtanReduced_exact q11EdgeS002G015082P00AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G015082P00AtanMagnitude = N3.frac (10771225701059443700679) (840187958450000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (840187958450000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 840187958449999999999 rfl
  have hInt7 : (1 : Int) * 840187958450000000000 < (10771225701059443700679 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 9931037742609443700678 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS002G015082P00AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS002G015082P00AtanShifted.lo = N3.frac (1719408700172757937957610946848679998105540956601906047421562184398695450042635299581944039716698494029381776823921494735020433082092572629029537384494519585961) (((6435 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_72614aaf8b1e7c04
  have hBridge24 : q11EdgeS002G015082P00AtanShifted.hi = N3.frac (1719408700192859838575220537374476564882550364995093922530217051284860007525170365315903981226295436125365401233852507436560794579849376520023496292824684917591) (((6435 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_d42a4bddad8cf8c7
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt32 : (((122737884521484375 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 122737884521484375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 122737884521484374)
  have hInt33 : ((157079632679489661923 : Int) * ((6435 * 2 ^ 520 : Nat) : Int) - (1719408700192859838575220537374476564882550364995093922530217051284860007525170365315903981226295436125365401233852507436560794579849376520023496292824684917591 : Int) * 100000000000000000000) * (((122737884521484375 * 2 ^ 520 : Nat) : Int) : Int) = (628958395334712223103133097397135447282939684372082249139856265070061389372655554209153006508880350226940096681699154748063985378374630467812205652544045154786386304393624901 : Int) * 100000000000000000000 * ((6435 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS002G015082P00AtanShifted.hi) = N3.frac (628958395334712223103133097397135447282939684372082249139856265070061389372655554209153006508880350226940096681699154748063985378374630467812205652544045154786386304393624901) (((122737884521484375 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt42 : (((122737884521484375 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 122737884521484375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 122737884521484374)
  have hInt43 : ((314159265358979323847 : Int) * ((6435 * 2 ^ 520 : Nat) : Int) - (1719408700172757937957610946848679998105540956601906047421562184398695450042635299581944039716698494029381776823921494735020433082092572629029537384494519585961 : Int) * 200000000000000000000) * (((122737884521484375 * 2 ^ 520 : Nat) : Int) : Int) = (628958395335095636431838828271829274922839524488552772754577122829102603042550125449265451719766480251554531927767578264427846765766049920377707035186325863842568873518482107 : Int) * 200000000000000000000 * ((6435 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS002G015082P00AtanShifted.lo) = N3.frac (628958395335095636431838828271829274922839524488552772754577122829102603042550125449265451719766480251554531927767578264427846765766049920377707035186325863842568873518482107) (((122737884521484375 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS002G015082P00AtanPositive.lo = N3.frac (628958395334712223103133097397135447282939684372082249139856265070061389372655554209153006508880350226940096681699154748063985378374630467812205652544045154786386304393624901) (((122737884521484375 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_14cc318ede186283
  have hBridge46 : q11EdgeS002G015082P00AtanPositive.hi = N3.frac (628958395335095636431838828271829274922839524488552772754577122829102603042550125449265451719766480251554531927767578264427846765766049920377707035186325863842568873518482107) (((122737884521484375 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_c206b43e65454c7e
  have hInt47 : (((122737884521484375 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 122737884521484375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 122737884521484374)
  have hInt48 : (((122737884521484375 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 122737884521484375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 122737884521484374)
  have hInt49 : (628958395334712223103133097397135447282939684372082249139856265070061389372655554209153006508880350226940096681699154748063985378374630467812205652544045154786386304393624901 : Int) * ((122737884521484375 * 2 ^ 520 : Nat) : Int) = (628958395334712223103133097397135447282939684372082249139856265070061389372655554209153006508880350226940096681699154748063985378374630467812205652544045154786386304393624901 : Int) * ((122737884521484375 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS002G015082P00AtanShifted.hi) = q11EdgeS002G015082P00AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((122737884521484375 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 122737884521484375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 122737884521484374)
  have hInt52 : (((122737884521484375 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 122737884521484375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 122737884521484374)
  have hInt53 : (628958395335095636431838828271829274922839524488552772754577122829102603042550125449265451719766480251554531927767578264427846765766049920377707035186325863842568873518482107 : Int) * ((122737884521484375 * 2 ^ 520 : Nat) : Int) = (628958395335095636431838828271829274922839524488552772754577122829102603042550125449265451719766480251554531927767578264427846765766049920377707035186325863842568873518482107 : Int) * ((122737884521484375 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS002G015082P00AtanShifted.lo) = q11EdgeS002G015082P00AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS002G015082P00AtanValue_exact : atanI q11EdgeS002G015082P00AtanArgument = q11EdgeS002G015082P00AtanValue := by
  refine q11AtanI082_exact q11EdgeS002G015082P00AtanArgument q11EdgeS002G015082P00AtanMagnitude q11EdgeS002G015082P00AtanPositive q11EdgeS002G015082P00AtanValue
    q11EdgeS002G015082P00AtanMagnitude_exact q11EdgeS002G015082P00AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G015082P00AtanArgument = N3.frac (10771225701059443700679) (840187958450000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (840187958450000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 840187958449999999999 rfl
  have hInt7 : (0 : Int) * 840187958450000000000 ≤ (10771225701059443700679 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 10771225701059443700679 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS002G015082P00AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS002G015082P00AtanPositive.lo = N3.frac (628958395334712223103133097397135447282939684372082249139856265070061389372655554209153006508880350226940096681699154748063985378374630467812205652544045154786386304393624901) (((122737884521484375 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_14cc318ede186283
  have hBridge10 : q11EdgeS002G015082P00AtanPositive.hi = N3.frac (628958395335095636431838828271829274922839524488552772754577122829102603042550125449265451719766480251554531927767578264427846765766049920377707035186325863842568873518482107) (((122737884521484375 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_c206b43e65454c7e
  have hInt11 : 0 < ((122737884521484375 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 122737884521484375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 122737884521484374)
  have hInt12 : (1641516929554 : Int) * ((122737884521484375 * 2 ^ 520 : Nat) : Int) ≤ (628958395334712223103133097397135447282939684372082249139856265070061389372655554209153006508880350226940096681699154748063985378374630467812205652544045154786386304393624901 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 131384511604404301944259336716407062830961509848351497015700978366801661992999628411844310073032538985439709853446695521371747112967255314889165148509758308587535535676850176 rfl
  have hInt13 : (628958395334712223103133097397135447282939684372082249139856265070061389372655554209153006508880350226940096681699154748063985378374630467812205652544045154786386304393624901 : Int) * 1099511627776 < ((1641516929554 : Int)+1) * ((122737884521484375 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 289900859631829156726438177265304948059320321477390941390798620707170757604281986801632550809311326039879406393770285617514513804488194771074216352242932891412464464323149823 rfl
  have hBridge14 : (rdn q11EdgeS002G015082P00AtanPositive.lo) = N3.frac (1641516929554) 1099511627776 := root129_rdn_cert (1641516929554 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((122737884521484375 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 122737884521484375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 122737884521484374)
  have hInt16 : ((1641516929556 : Int)-1) * ((122737884521484375 * 2 ^ 520 : Nat) : Int) < (628958395335095636431838828271829274922839524488552772754577122829102603042550125449265451719766480251554531927767578264427846765766049920377707035186325863842568873518482107 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 131666553524423544607952536700948624003330526067386849111565802549231992917347592295391867935693318151760038357616721134058810940997049719518477983243828323696921888300204031 rfl
  have hInt17 : (628958395335095636431838828271829274922839524488552772754577122829102603042550125449265451719766480251554531927767578264427846765766049920377707035186325863842568873518482107 : Int) * 1099511627776 ≤ (1641516929556 : Int) * ((122737884521484375 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 289618817711809914062744977280763386886951305258355589294933796524740426679934022918084992946650546873559077889600260004827449976458400366444903517508862876303078111699795968 rfl
  have hBridge18 : (rup q11EdgeS002G015082P00AtanPositive.hi) = N3.frac (1641516929556) 1099511627776 := root129_rup_cert (1641516929556 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS002G015082P00AtanValue.lo = N3.frac (820758464777) (549755813888) := rfl
  have hBridge20 : q11EdgeS002G015082P00AtanValue.hi = N3.frac (410379232389) (274877906944) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1641516929554 : Int) * 549755813888 = (820758464777 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS002G015082P00AtanPositive.lo) = q11EdgeS002G015082P00AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1641516929556 : Int) * 274877906944 = (410379232389 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS002G015082P00AtanPositive.hi) = q11EdgeS002G015082P00AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS002G015082P00 : EV := ⟨⟨((-139520610009 : Rat) / 549755813888), ((-279041220015 : Rat) / 1099511627776)⟩, ⟨((1682480131735 : Rat) / 2199023255552), ((1682480131737 : Rat) / 2199023255552)⟩, ⟨((820758464777 : Rat) / 549755813888), ((410379232389 : Rat) / 274877906944)⟩⟩
theorem q11EdgeS002G015082P00AtU_exact : edge q11EdgeS002G015082P00U q11EdgeS002G015082Y = q11EdgeS002G015082P00 := by
  refine q11Edge082_exact q11EdgeS002G015082P00U q11EdgeS002G015082Y q11EdgeS002G015082P00LogArgument q11EdgeS002G015082P00AtanArgument q11EdgeS002G015082P00LogValue q11EdgeS002G015082P00AtanValue q11EdgeS002G015082P00
    q11EdgeS002G015082P00LogArgument_exact q11EdgeS002G015082P00AtanArgument_exact q11EdgeS002G015082P00LogValue_exact q11EdgeS002G015082P00AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G015082P00U = N3.frac (10771225701059443700679) (5026922286208286605000) := rfl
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
  have hInt18 : (0 : Int) * 5026922286208286605000 ≤ (10771225701059443700679 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 10771225701059443700679 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS002G015082P00U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (1005384457241657321 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1005384457241657320 rfl
  have hInt22 : (0 : Int) * 1005384457241657321 ≤ (168037591690000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 168037591690000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS002G015082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS002G015082P00LogValue.lo = N3.frac (1682480131735) (1099511627776) := rfl
  have hBridge25 : q11EdgeS002G015082P00LogValue.hi = N3.frac (1682480131737) (1099511627776) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (1682480131735 : Int) * (2199023255552 : Int) = (1682480131735 : Int) * 2 * 1099511627776 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G015082P00LogValue.lo) = N3.frac (1682480131735) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (1682480131737 : Int) * (2199023255552 : Int) = (1682480131737 : Int) * 2 * 1099511627776 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G015082P00LogValue.hi) = N3.frac (1682480131737) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS002G015082P00AtanValue.lo = N3.frac (820758464777) (549755813888) := rfl
  have hBridge37 : q11EdgeS002G015082P00AtanValue.hi = N3.frac (410379232389) (274877906944) := rfl
  have hInt38 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((1682480131735 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-516543123817 : Int) * 2199023255552 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G015082P00LogValue.lo) - (1 : Rat)) = N3.frac (-516543123817) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (5026922286208286605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (11054319011224649120086973480960000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (10771225701059443700679 : Int) * (-516543123817 : Int) * (11054319011224649120086973480960000 : Int) = (-5563802570963200855556973383971743 : Int) * 5026922286208286605000 * 2199023255552 := rfl
  have hBridge47 : (q11EdgeS002G015082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G015082P00LogValue.lo) - (1 : Rat))) = N3.frac (-5563802570963200855556973383971743) (11054319011224649120086973480960000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (1005384457241657321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (4318093363759628562533974016 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (168037591690000000 : Int) * (820758464777 : Int) * (4318093363759628562533974016 : Int) = (1077486529533662288305703125 : Int) * 1005384457241657321 * 549755813888 := rfl
  have hBridge52 : (q11EdgeS002G015082Y * q11EdgeS002G015082P00AtanValue.lo) = N3.frac (1077486529533662288305703125) (4318093363759628562533974016) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (11054319011224649120086973480960000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (4318093363759628562533974016 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (11054319011224649120086973480960000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-5563802570963200855556973383971743 : Int) * 4318093363759628562533974016 + (1077486529533662288305703125 : Int) * 11054319011224649120086973480960000) * (11054319011224649120086973480960000 : Int) = (-2805437055357025397494373383971743 : Int) * 11054319011224649120086973480960000 * 4318093363759628562533974016 := rfl
  have hBridge57 : ((q11EdgeS002G015082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G015082P00LogValue.lo) - (1 : Rat))) + (q11EdgeS002G015082Y * q11EdgeS002G015082P00AtanValue.lo)) = N3.frac (-2805437055357025397494373383971743) (11054319011224649120086973480960000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((1682480131737 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-516543123815 : Int) * 2199023255552 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G015082P00LogValue.hi) - (1 : Rat)) = N3.frac (-516543123815) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (5026922286208286605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (2210863802244929824017394696192000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (10771225701059443700679 : Int) * (-516543123815 : Int) * (2210863802244929824017394696192000 : Int) = (-1112760514188331680830970899314077 : Int) * 5026922286208286605000 * 2199023255552 := rfl
  have hBridge67 : (q11EdgeS002G015082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G015082P00LogValue.hi) - (1 : Rat))) = N3.frac (-1112760514188331680830970899314077) (2210863802244929824017394696192000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (1005384457241657321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (2159046681879814281266987008 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (168037591690000000 : Int) * (410379232389 : Int) * (2159046681879814281266987008 : Int) = (538743264767487540995390625 : Int) * 1005384457241657321 * 274877906944 := rfl
  have hBridge72 : (q11EdgeS002G015082Y * q11EdgeS002G015082P00AtanValue.hi) = N3.frac (538743264767487540995390625) (2159046681879814281266987008) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (2210863802244929824017394696192000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (2159046681879814281266987008 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (2210863802244929824017394696192000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-1112760514188331680830970899314077 : Int) * 2159046681879814281266987008 + (538743264767487540995390625 : Int) * 2210863802244929824017394696192000) * (2210863802244929824017394696192000 : Int) = (-561087411066424438851690899314077 : Int) * 2210863802244929824017394696192000 * 2159046681879814281266987008 := rfl
  have hBridge77 : ((q11EdgeS002G015082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G015082P00LogValue.hi) - (1 : Rat))) + (q11EdgeS002G015082Y * q11EdgeS002G015082P00AtanValue.hi)) = N3.frac (-561087411066424438851690899314077) (2210863802244929824017394696192000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (11054319011224649120086973480960000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-279041220018 : Int) * 11054319011224649120086973480960000 ≤ (-2805437055357025397494373383971743 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1586311106627359184390079939346432 rfl
  have hInt80 : (-2805437055357025397494373383971743 : Int) * 1099511627776 < ((-279041220018 : Int)+1) * 11054319011224649120086973480960000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 9468007904597289935696893541613567 rfl
  have hBridge81 : (rdn ((q11EdgeS002G015082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G015082P00LogValue.lo) - (1 : Rat))) + (q11EdgeS002G015082Y * q11EdgeS002G015082P00AtanValue.lo))) = N3.frac (-279041220018) 1099511627776 := root129_rdn_cert (-279041220018 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (2210863802244929824017394696192000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-279041220015 : Int)-1) * 2210863802244929824017394696192000 < (-561087411066424438851690899314077 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1371806922187957476397225238069247 rfl
  have hInt84 : (-561087411066424438851690899314077 : Int) * 1099511627776 ≤ (-279041220015 : Int) * 2210863802244929824017394696192000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 839056880056972347620169458122752 rfl
  have hBridge85 : (rup ((q11EdgeS002G015082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G015082P00LogValue.hi) - (1 : Rat))) + (q11EdgeS002G015082Y * q11EdgeS002G015082P00AtanValue.hi))) = N3.frac (-279041220015) 1099511627776 := root129_rup_cert (-279041220015 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS002G015082P00.g.lo = N3.frac (-139520610009) (549755813888) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-279041220018 : Int) * 549755813888 = (-139520610009 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS002G015082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G015082P00LogValue.lo) - (1 : Rat))) + (q11EdgeS002G015082Y * q11EdgeS002G015082P00AtanValue.lo))) = q11EdgeS002G015082P00.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS002G015082P00.g.hi = N3.frac (-279041220015) (1099511627776) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-279041220015 : Int) * 1099511627776 = (-279041220015 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS002G015082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G015082P00LogValue.hi) - (1 : Rat))) + (q11EdgeS002G015082Y * q11EdgeS002G015082P00AtanValue.hi))) = q11EdgeS002G015082P00.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS002G015082P00.l.lo = N3.frac (1682480131735) (2199023255552) := rfl
  have hInt97 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (1682480131735 : Int) * 2199023255552 = (1682480131735 : Int) * 2199023255552 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G015082P00LogValue.lo) = q11EdgeS002G015082P00.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS002G015082P00.l.hi = N3.frac (1682480131737) (2199023255552) := rfl
  have hInt102 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1682480131737 : Int) * 2199023255552 = (1682480131737 : Int) * 2199023255552 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G015082P00LogValue.hi) = q11EdgeS002G015082P00.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS002G015082P00.a.lo = N3.frac (820758464777) (549755813888) := rfl
  have hInt107 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (820758464777 : Int) * 549755813888 = (820758464777 : Int) * 549755813888 := rfl
  have hBridge110 : q11EdgeS002G015082P00AtanValue.lo = q11EdgeS002G015082P00.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS002G015082P00.a.hi = N3.frac (410379232389) (274877906944) := rfl
  have hInt112 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (410379232389 : Int) * 274877906944 = (410379232389 : Int) * 274877906944 := rfl
  have hBridge115 : q11EdgeS002G015082P00AtanValue.hi = q11EdgeS002G015082P00.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS002G015082P00_exact : edge (q11EdgeS002G015082X - pinnedEdge 0) q11EdgeS002G015082Y = q11EdgeS002G015082P00 := by
  rw [q11EdgeS002G015082P00U_exact]
  exact q11EdgeS002G015082P00AtU_exact

end Li2Lean.P0.Q11Data
end
