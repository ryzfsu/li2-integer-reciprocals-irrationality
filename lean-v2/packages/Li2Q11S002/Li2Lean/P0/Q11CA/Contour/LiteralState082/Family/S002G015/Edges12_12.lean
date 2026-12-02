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
def q11EdgeS002G015082F03U : Rat := ((29622184274340518469429 : Rat) / 5026922286208286605000)
def q11EdgeS002G015082F03LogArgument : Rat := ((878179716988511087702770999947114268807586041 : Rat) / 25269947671577546949142941369822426025000000)
def q11EdgeS002G015082F03AtanArgument : Rat := ((29622184274340518469429 : Rat) / 840187958450000000000)
theorem q11EdgeS002G015082F03U_exact : q11EdgeS002G015082X + frequencyEdge 3 = q11EdgeS002G015082F03U := by
  have hBridge1 : q11EdgeS002G015082X = N3.frac (12027956272611515351929) (5026922286208286605000) := rfl
  have hBridge2 : frequencyEdge 3 = N3.frac (7) (2) := by simp only [frequencyEdge, frequencyEdge2Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (5026922286208286605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (5026922286208286605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((12027956272611515351929 : Int) * 2 + (7 : Int) * 5026922286208286605000) * (5026922286208286605000 : Int) = (29622184274340518469429 : Int) * 5026922286208286605000 * 2 := rfl
  have hBridge7 : (q11EdgeS002G015082X + frequencyEdge 3) = N3.frac (29622184274340518469429) (5026922286208286605000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge2).trans (N3.add hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS002G015082F03U = N3.frac (29622184274340518469429) (5026922286208286605000) := rfl
  have hInt9 : (5026922286208286605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (5026922286208286605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (29622184274340518469429 : Int) * 5026922286208286605000 = (29622184274340518469429 : Int) * 5026922286208286605000 := rfl
  have hBridge12 : (q11EdgeS002G015082X + frequencyEdge 3) = q11EdgeS002G015082F03U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS002G015082F03LogArgument_exact : q11EdgeS002G015082F03U ^ 2 + q11EdgeS002G015082Y ^ 2 = q11EdgeS002G015082F03LogArgument := by
  have hBridge1 : q11EdgeS002G015082F03U = N3.frac (29622184274340518469429) (5026922286208286605000) := rfl
  have hInt2 : (5026922286208286605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (5026922286208286605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (25269947671577546949142941369822426025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (29622184274340518469429 : Int) * (29622184274340518469429 : Int) * (25269947671577546949142941369822426025000000 : Int) = (877473801182986708776368499947114268807586041 : Int) * 5026922286208286605000 * 5026922286208286605000 := rfl
  have hBridge6 : (q11EdgeS002G015082F03U * q11EdgeS002G015082F03U) = N3.frac (877473801182986708776368499947114268807586041) (25269947671577546949142941369822426025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G015082F03U ^ 2) = (q11EdgeS002G015082F03U * q11EdgeS002G015082F03U) := pow_two q11EdgeS002G015082F03U
  have hBridge8 : (q11EdgeS002G015082F03U ^ 2) = N3.frac (877473801182986708776368499947114268807586041) (25269947671577546949142941369822426025000000) := hBridge7.trans hBridge6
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
  have hInt20 : ((877473801182986708776368499947114268807586041 : Int) * 1010797906863101877965717654792897041 + (28236632220975157056100000000000000 : Int) * 25269947671577546949142941369822426025000000) * (25269947671577546949142941369822426025000000 : Int) = (878179716988511087702770999947114268807586041 : Int) * 25269947671577546949142941369822426025000000 * 1010797906863101877965717654792897041 := rfl
  have hBridge21 : ((q11EdgeS002G015082F03U ^ 2) + (q11EdgeS002G015082Y ^ 2)) = N3.frac (878179716988511087702770999947114268807586041) (25269947671577546949142941369822426025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS002G015082F03LogArgument = N3.frac (878179716988511087702770999947114268807586041) (25269947671577546949142941369822426025000000) := rfl
  have hInt23 : (25269947671577546949142941369822426025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (25269947671577546949142941369822426025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (878179716988511087702770999947114268807586041 : Int) * 25269947671577546949142941369822426025000000 = (878179716988511087702770999947114268807586041 : Int) * 25269947671577546949142941369822426025000000 := rfl
  have hBridge26 : ((q11EdgeS002G015082F03U ^ 2) + (q11EdgeS002G015082Y ^ 2)) = q11EdgeS002G015082F03LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS002G015082F03AtanArgument_exact : q11EdgeS002G015082F03U / q11EdgeS002G015082Y = q11EdgeS002G015082F03AtanArgument := by
  have hBridge1 : q11EdgeS002G015082F03U = N3.frac (29622184274340518469429) (5026922286208286605000) := rfl
  have hBridge2 : q11EdgeS002G015082Y = N3.frac (168037591690000000) (1005384457241657321) := rfl
  have hInt3 : (5026922286208286605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1005384457241657321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (840187958450000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (168037591690000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (29622184274340518469429 : Int) * 1005384457241657321 * (840187958450000000000 : Int) = (29622184274340518469429 : Int) * 5026922286208286605000 * (168037591690000000 : Int) := rfl
  have hBridge8 : (q11EdgeS002G015082F03U / q11EdgeS002G015082Y) = N3.frac (29622184274340518469429) (840187958450000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS002G015082F03AtanArgument = N3.frac (29622184274340518469429) (840187958450000000000) := rfl
  have hInt10 : (840187958450000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (840187958450000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (29622184274340518469429 : Int) * 840187958450000000000 = (29622184274340518469429 : Int) * 840187958450000000000 := rfl
  have hBridge13 : (q11EdgeS002G015082F03U / q11EdgeS002G015082Y) = q11EdgeS002G015082F03AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS002G015082F03LogK : Int := 5
def q11EdgeS002G015082F03LogDown : Rat := ((298516895523 : Rat) / 274877906944)
def q11EdgeS002G015082F03LogUp : Rat := ((1194067582093 : Rat) / 1099511627776)
def q11EdgeS002G015082F03LogY : Rat := ((23638988579 : Rat) / 573394802467)
theorem q11EdgeS002G015082F03LogK_exact : logRed q11EdgeS002G015082F03LogArgument = q11EdgeS002G015082F03LogK := by
  have hBridge1 : q11EdgeS002G015082F03LogArgument = N3.frac (878179716988511087702770999947114268807586041) (25269947671577546949142941369822426025000000) := rfl
  have hInt2 : (25269947671577546949142941369822426025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (-6230035322482824039498631117806650115408439 : Int) * 878179716988511087702770999947114268807586041 + (216505816609981358638653781096563280843780094 : Int) * 25269947671577546949142941369822426025000000 = 1 := rfl
  have hBridge4 : q11EdgeS002G015082F03LogArgument.num = (878179716988511087702770999947114268807586041 : Int) ∧ q11EdgeS002G015082F03LogArgument.den = (25269947671577546949142941369822426025000000 : Nat) := N3.canonical hInt2 (-6230035322482824039498631117806650115408439) (216505816609981358638653781096563280843780094) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 149 ≤ 878179716988511087702770999947114268807586041 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (878179716988511087702770999947114268807586041 : Nat) < 2 ^ (149 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 878179716988511087702770999947114268807586041 = 149 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 144 ≤ 25269947671577546949142941369822426025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (25269947671577546949142941369822426025000000 : Nat) < 2 ^ (144 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 25269947671577546949142941369822426025000000 = 144 := N3.log2 hInt8 hInt9
  have hBridge11 : (32 : Rat) = N3.frac (32) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (32 : Int)
  have hInt12 : 0 ≤ (5 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5 rfl
  have hInt13 : ((2 : Int) ^ 5) = 32 := rfl
  have hBridge14 : pow2z (5 : Int) = (32 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (5 : Int) = (32 : Rat) := hBridge14
  have hBridge16 : pow2z (5 : Int) = N3.frac (32) (1) := hBridge15.trans hBridge11
  have hInt17 : (25269947671577546949142941369822426025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (808638325490481502372574123834317632800000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (878179716988511087702770999947114268807586041 : Int) * 1 * (808638325490481502372574123834317632800000000 : Int) = (878179716988511087702770999947114268807586041 : Int) * 25269947671577546949142941369822426025000000 * (32 : Int) := rfl
  have hBridge22 : (q11EdgeS002G015082F03LogArgument / pow2z (5 : Int)) = N3.frac (878179716988511087702770999947114268807586041) (808638325490481502372574123834317632800000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (808638325490481502372574123834317632800000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 808638325490481502372574123834317632799999999 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (878179716988511087702770999947114268807586041 : Int) * 3 ≤ (4 : Int) * 808638325490481502372574123834317632800000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 600014150996392746381983495495927724777241877 rfl
  have hBridge42 : (q11EdgeS002G015082F03LogArgument / pow2z (5 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (808638325490481502372574123834317632800000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 808638325490481502372574123834317632799999999 rfl
  have hInt45 : (2 : Int) * 808638325490481502372574123834317632800000000 ≤ (878179716988511087702770999947114268807586041 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1017262499984570258363164752172707540822758123 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS002G015082F03LogArgument / pow2z (5 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (149 : Int) - 144 = 5 := rfl
  have he : (Nat.log2 q11EdgeS002G015082F03LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS002G015082F03LogArgument.den : Int) = 5 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 878179716988511087702770999947114268807586041 : Int) - (Nat.log2 25269947671577546949142941369822426025000000 : Int)) = 5
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS002G015082F03LogArgument (5) he hBridge42 hBridge46
theorem q11EdgeS002G015082F03LogDown_exact : rdn (q11EdgeS002G015082F03LogArgument / pow2z q11EdgeS002G015082F03LogK) = q11EdgeS002G015082F03LogDown := by
  have hBridge1 : (32 : Rat) = N3.frac (32) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (32 : Int)
  have hInt2 : 0 ≤ (5 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5 rfl
  have hInt3 : ((2 : Int) ^ 5) = 32 := rfl
  have hBridge4 : pow2z (5 : Int) = (32 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (5 : Int) = (32 : Rat) := hBridge4
  have hBridge6 : pow2z (5 : Int) = N3.frac (32) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS002G015082F03LogK = pow2z (5 : Int) := by simp only [q11EdgeS002G015082F03LogK]
  have hBridge8 : pow2z q11EdgeS002G015082F03LogK = N3.frac (32) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G015082F03LogArgument = N3.frac (878179716988511087702770999947114268807586041) (25269947671577546949142941369822426025000000) := rfl
  have hInt10 : (25269947671577546949142941369822426025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (808638325490481502372574123834317632800000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (878179716988511087702770999947114268807586041 : Int) * 1 * (808638325490481502372574123834317632800000000 : Int) = (878179716988511087702770999947114268807586041 : Int) * 25269947671577546949142941369822426025000000 * (32 : Int) := rfl
  have hBridge15 : (q11EdgeS002G015082F03LogArgument / pow2z q11EdgeS002G015082F03LogK) = N3.frac (878179716988511087702770999947114268807586041) (808638325490481502372574123834317632800000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (808638325490481502372574123834317632800000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (1194067582092 : Int) * 808638325490481502372574123834317632800000000 ≤ (878179716988511087702770999947114268807586041 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 561889231826893236729775800287838659485474816 rfl
  have hInt18 : (878179716988511087702770999947114268807586041 : Int) * 1099511627776 < ((1194067582092 : Int)+1) * 808638325490481502372574123834317632800000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 246749093663588265642798323546478973314525183 rfl
  have hBridge19 : (rdn (q11EdgeS002G015082F03LogArgument / pow2z q11EdgeS002G015082F03LogK)) = N3.frac (1194067582092) 1099511627776 := root129_rdn_cert (1194067582092 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS002G015082F03LogDown = N3.frac (298516895523) (274877906944) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1194067582092 : Int) * 274877906944 = (298516895523 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS002G015082F03LogArgument / pow2z q11EdgeS002G015082F03LogK)) = q11EdgeS002G015082F03LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS002G015082F03LogUp_exact : rup (q11EdgeS002G015082F03LogArgument / pow2z q11EdgeS002G015082F03LogK) = q11EdgeS002G015082F03LogUp := by
  have hBridge1 : (32 : Rat) = N3.frac (32) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (32 : Int)
  have hInt2 : 0 ≤ (5 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5 rfl
  have hInt3 : ((2 : Int) ^ 5) = 32 := rfl
  have hBridge4 : pow2z (5 : Int) = (32 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (5 : Int) = (32 : Rat) := hBridge4
  have hBridge6 : pow2z (5 : Int) = N3.frac (32) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS002G015082F03LogK = pow2z (5 : Int) := by simp only [q11EdgeS002G015082F03LogK]
  have hBridge8 : pow2z q11EdgeS002G015082F03LogK = N3.frac (32) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G015082F03LogArgument = N3.frac (878179716988511087702770999947114268807586041) (25269947671577546949142941369822426025000000) := rfl
  have hInt10 : (25269947671577546949142941369822426025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (808638325490481502372574123834317632800000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (878179716988511087702770999947114268807586041 : Int) * 1 * (808638325490481502372574123834317632800000000 : Int) = (878179716988511087702770999947114268807586041 : Int) * 25269947671577546949142941369822426025000000 * (32 : Int) := rfl
  have hBridge15 : (q11EdgeS002G015082F03LogArgument / pow2z q11EdgeS002G015082F03LogK) = N3.frac (878179716988511087702770999947114268807586041) (808638325490481502372574123834317632800000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (808638325490481502372574123834317632800000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((1194067582093 : Int)-1) * 808638325490481502372574123834317632800000000 < (878179716988511087702770999947114268807586041 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 561889231826893236729775800287838659485474815 rfl
  have hInt18 : (878179716988511087702770999947114268807586041 : Int) * 1099511627776 ≤ (1194067582093 : Int) * 808638325490481502372574123834317632800000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 246749093663588265642798323546478973314525184 rfl
  have hBridge19 : (rup (q11EdgeS002G015082F03LogArgument / pow2z q11EdgeS002G015082F03LogK)) = N3.frac (1194067582093) 1099511627776 := root129_rup_cert (1194067582093 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS002G015082F03LogUp = N3.frac (1194067582093) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1194067582093 : Int) * 1099511627776 = (1194067582093 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS002G015082F03LogArgument / pow2z q11EdgeS002G015082F03LogK)) = q11EdgeS002G015082F03LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS002G015082F03LogY_exact : logCoordinate q11EdgeS002G015082F03LogDown = q11EdgeS002G015082F03LogY := by
  have hBridge1 : q11EdgeS002G015082F03LogDown = N3.frac (298516895523) (274877906944) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((298516895523 : Int) * 1 - (1 : Int) * 274877906944) * (274877906944 : Int) = (23638988579 : Int) * 274877906944 * 1 := rfl
  have hBridge7 : (q11EdgeS002G015082F03LogDown - (1 : Rat)) = N3.frac (23638988579) (274877906944) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((298516895523 : Int) * 1 + (1 : Int) * 274877906944) * (274877906944 : Int) = (573394802467 : Int) * 274877906944 * 1 := rfl
  have hBridge13 : (q11EdgeS002G015082F03LogDown + (1 : Rat)) = N3.frac (573394802467) (274877906944) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (573394802467 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (573394802467 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (23638988579 : Int) * 274877906944 * (573394802467 : Int) = (23638988579 : Int) * 274877906944 * (573394802467 : Int) := rfl
  have hBridge19 : ((q11EdgeS002G015082F03LogDown - (1 : Rat)) / (q11EdgeS002G015082F03LogDown + (1 : Rat))) = N3.frac (23638988579) (573394802467) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS002G015082F03LogDown = ((q11EdgeS002G015082F03LogDown - (1 : Rat)) / (q11EdgeS002G015082F03LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS002G015082F03LogDown = N3.frac (23638988579) (573394802467) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS002G015082F03LogY = N3.frac (23638988579) (573394802467) := rfl
  have hInt23 : (573394802467 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (573394802467 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (23638988579 : Int) * 573394802467 = (23638988579 : Int) * 573394802467 := rfl
  have hBridge26 : logCoordinate q11EdgeS002G015082F03LogDown = q11EdgeS002G015082F03LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS002G015082F03LogH0 : Rat := ((13319471237506831477453217547980316366264381578786670107378934126318267776023819236317433012205436538275095828603909852492 : Rat) / 13311921828176159687031482385706077355992697354166296435673223744943670097561071983763767389212884484323647711700833940785)
def q11EdgeS002G015082F03LogH1 : Rat := ((13509995112483655011412126628693026081228859499884151308020470848066352173961795750150758781644227 : Rat) / 40488646106033781415906722299472096284838393092860616288667324278520932915446806279923010619105065)
def q11EdgeS002G015082F03LogH2 : Rat := ((24659448615444792629342275721148642887070441875895179904085158996764317792 : Rat) / 123147542831104946766473107479763295759320141447784685515076744781173087585)
def q11EdgeS002G015082F03LogH3 : Rat := ((10715803077142419007244138699800486407195596429855 : Rat) / 74911456735911110596218481000737216201412858733253)
def q11EdgeS002G015082F03LogH4 : Rat := ((3621626810487212274100148 : Rat) / 32549378350120824979322811)
def q11EdgeS002G015082F03LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS002G015082F03LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS002G015082F03LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS002G015082F03LogP1 : Rat := ((558801781038092439241 : Rat) / 328781599496169949286089)
def q11EdgeS002G015082F03LogP2 : Rat := ((312259430491344206782461210369329276656081 : Rat) / 108097340167259899850243118327182130160768915921)
def q11EdgeS002G015082F03LogP3 : Rat := ((174491125904503571217492395891075111331292781921205245145674521 : Rat) / 35540416401473289110093248911908599064738857560688220927872076415922969)
def q11EdgeS002G015082F03LogP4 : Rat := ((97505951930778624128806072632759699703559984302568673571259900831324017885154278561 : Rat) / 11685034951236300552931232986860633848438208684808258669168058954840096079494027786413567278241)
def q11EdgeS002G015082F03LogP5 : Rat := ((54486499600733723429465458168249601019009723035718682079872173956670422038536959860531153812996081412201 : Rat) / 3841824481436121121798407614922388847328339784752177903513195885986629176785302159816383084909923372099176828773689449)
def q11EdgeS002G015082F03LogP6 : Rat := ((30447153019421317234642446021155485816344323170815445721931707029225374960647154422555116860707290049768092637346356068579441 : Rat) / 1263121197990111576902769599118076416315816381928739310048012749699940781178707634956088088196252331450167913855114483846753577219204141774961)
theorem q11EdgeS002G015082F03LogH6_exact : hsum (q11EdgeS002G015082F03LogY ^ 2) 6 0 = q11EdgeS002G015082F03LogH6 := by
  have hBridge1 : q11EdgeS002G015082F03LogY = N3.frac (23638988579) (573394802467) := rfl
  have hInt2 : (573394802467 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (573394802467 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (328781599496169949286089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (23638988579 : Int) * (23638988579 : Int) * (328781599496169949286089 : Int) = (558801781038092439241 : Int) * 573394802467 * 573394802467 := rfl
  have hBridge6 : (q11EdgeS002G015082F03LogY * q11EdgeS002G015082F03LogY) = N3.frac (558801781038092439241) (328781599496169949286089) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G015082F03LogY ^ 2) = (q11EdgeS002G015082F03LogY * q11EdgeS002G015082F03LogY) := pow_two q11EdgeS002G015082F03LogY
  have hBridge8 : (q11EdgeS002G015082F03LogY ^ 2) = N3.frac (558801781038092439241) (328781599496169949286089) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G015082F03LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS002G015082F03LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS002G015082F03LogH5_exact : hsum (q11EdgeS002G015082F03LogY ^ 2) 5 1 = q11EdgeS002G015082F03LogH5 := by
  have hBridge1 : q11EdgeS002G015082F03LogY = N3.frac (23638988579) (573394802467) := rfl
  have hInt2 : (573394802467 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (573394802467 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (328781599496169949286089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (23638988579 : Int) * (23638988579 : Int) * (328781599496169949286089 : Int) = (558801781038092439241 : Int) * 573394802467 * 573394802467 := rfl
  have hBridge6 : (q11EdgeS002G015082F03LogY * q11EdgeS002G015082F03LogY) = N3.frac (558801781038092439241) (328781599496169949286089) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G015082F03LogY ^ 2) = (q11EdgeS002G015082F03LogY * q11EdgeS002G015082F03LogY) := pow_two q11EdgeS002G015082F03LogY
  have hBridge8 : (q11EdgeS002G015082F03LogY ^ 2) = N3.frac (558801781038092439241) (328781599496169949286089) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G015082F03LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G015082F03LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (328781599496169949286089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (558801781038092439241 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 328781599496169949286089 * 1 := rfl
  have hBridge23 : ((q11EdgeS002G015082F03LogY ^ 2) * q11EdgeS002G015082F03LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS002G015082F03LogY ^ 2) * q11EdgeS002G015082F03LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS002G015082F03LogY ^ 2) * q11EdgeS002G015082F03LogH6)) = q11EdgeS002G015082F03LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G015082F03LogY ^ 2) 5 0 q11EdgeS002G015082F03LogH6 q11EdgeS002G015082F03LogH5 q11EdgeS002G015082F03LogH6_exact hBridge32
theorem q11EdgeS002G015082F03LogH4_exact : hsum (q11EdgeS002G015082F03LogY ^ 2) 4 2 = q11EdgeS002G015082F03LogH4 := by
  have hBridge1 : q11EdgeS002G015082F03LogY = N3.frac (23638988579) (573394802467) := rfl
  have hInt2 : (573394802467 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (573394802467 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (328781599496169949286089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (23638988579 : Int) * (23638988579 : Int) * (328781599496169949286089 : Int) = (558801781038092439241 : Int) * 573394802467 * 573394802467 := rfl
  have hBridge6 : (q11EdgeS002G015082F03LogY * q11EdgeS002G015082F03LogY) = N3.frac (558801781038092439241) (328781599496169949286089) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G015082F03LogY ^ 2) = (q11EdgeS002G015082F03LogY * q11EdgeS002G015082F03LogY) := pow_two q11EdgeS002G015082F03LogY
  have hBridge8 : (q11EdgeS002G015082F03LogY ^ 2) = N3.frac (558801781038092439241) (328781599496169949286089) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G015082F03LogH4 = N3.frac (3621626810487212274100148) (32549378350120824979322811) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G015082F03LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (328781599496169949286089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (3616597594457869442146979 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (558801781038092439241 : Int) * (1 : Int) * (3616597594457869442146979 : Int) = (558801781038092439241 : Int) * 328781599496169949286089 * 11 := rfl
  have hBridge23 : ((q11EdgeS002G015082F03LogY ^ 2) * q11EdgeS002G015082F03LogH5) = N3.frac (558801781038092439241) (3616597594457869442146979) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (3616597594457869442146979 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (32549378350120824979322811 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 3616597594457869442146979 + (558801781038092439241 : Int) * 9) * (32549378350120824979322811 : Int) = (3621626810487212274100148 : Int) * 9 * 3616597594457869442146979 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS002G015082F03LogY ^ 2) * q11EdgeS002G015082F03LogH5)) = N3.frac (3621626810487212274100148) (32549378350120824979322811) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (32549378350120824979322811 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (32549378350120824979322811 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (3621626810487212274100148 : Int) * 32549378350120824979322811 = (3621626810487212274100148 : Int) * 32549378350120824979322811 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS002G015082F03LogY ^ 2) * q11EdgeS002G015082F03LogH5)) = q11EdgeS002G015082F03LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G015082F03LogY ^ 2) 4 1 q11EdgeS002G015082F03LogH5 q11EdgeS002G015082F03LogH4 q11EdgeS002G015082F03LogH5_exact hBridge32
theorem q11EdgeS002G015082F03LogH3_exact : hsum (q11EdgeS002G015082F03LogY ^ 2) 3 3 = q11EdgeS002G015082F03LogH3 := by
  have hBridge1 : q11EdgeS002G015082F03LogY = N3.frac (23638988579) (573394802467) := rfl
  have hInt2 : (573394802467 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (573394802467 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (328781599496169949286089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (23638988579 : Int) * (23638988579 : Int) * (328781599496169949286089 : Int) = (558801781038092439241 : Int) * 573394802467 * 573394802467 := rfl
  have hBridge6 : (q11EdgeS002G015082F03LogY * q11EdgeS002G015082F03LogY) = N3.frac (558801781038092439241) (328781599496169949286089) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G015082F03LogY ^ 2) = (q11EdgeS002G015082F03LogY * q11EdgeS002G015082F03LogY) := pow_two q11EdgeS002G015082F03LogY
  have hBridge8 : (q11EdgeS002G015082F03LogY ^ 2) = N3.frac (558801781038092439241) (328781599496169949286089) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G015082F03LogH3 = N3.frac (10715803077142419007244138699800486407195596429855) (74911456735911110596218481000737216201412858733253) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G015082F03LogH4 = N3.frac (3621626810487212274100148) (32549378350120824979322811) := rfl
  have hInt19 : (328781599496169949286089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (32549378350120824979322811 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (10701636676558730085174068714391030885916122676179 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (558801781038092439241 : Int) * (3621626810487212274100148 : Int) * (10701636676558730085174068714391030885916122676179 : Int) = (2023771511955560295724283629922217325639107668 : Int) * 328781599496169949286089 * 32549378350120824979322811 := rfl
  have hBridge23 : ((q11EdgeS002G015082F03LogY ^ 2) * q11EdgeS002G015082F03LogH4) = N3.frac (2023771511955560295724283629922217325639107668) (10701636676558730085174068714391030885916122676179) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (10701636676558730085174068714391030885916122676179 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (74911456735911110596218481000737216201412858733253 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 10701636676558730085174068714391030885916122676179 + (2023771511955560295724283629922217325639107668 : Int) * 7) * (74911456735911110596218481000737216201412858733253 : Int) = (10715803077142419007244138699800486407195596429855 : Int) * 7 * 10701636676558730085174068714391030885916122676179 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS002G015082F03LogY ^ 2) * q11EdgeS002G015082F03LogH4)) = N3.frac (10715803077142419007244138699800486407195596429855) (74911456735911110596218481000737216201412858733253) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (74911456735911110596218481000737216201412858733253 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (74911456735911110596218481000737216201412858733253 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (10715803077142419007244138699800486407195596429855 : Int) * 74911456735911110596218481000737216201412858733253 = (10715803077142419007244138699800486407195596429855 : Int) * 74911456735911110596218481000737216201412858733253 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS002G015082F03LogY ^ 2) * q11EdgeS002G015082F03LogH4)) = q11EdgeS002G015082F03LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G015082F03LogY ^ 2) 3 2 q11EdgeS002G015082F03LogH4 q11EdgeS002G015082F03LogH3 q11EdgeS002G015082F03LogH4_exact hBridge32
theorem q11EdgeS002G015082F03LogH2_exact : hsum (q11EdgeS002G015082F03LogY ^ 2) 2 4 = q11EdgeS002G015082F03LogH2 := by
  have hBridge1 : q11EdgeS002G015082F03LogY = N3.frac (23638988579) (573394802467) := rfl
  have hInt2 : (573394802467 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (573394802467 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (328781599496169949286089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (23638988579 : Int) * (23638988579 : Int) * (328781599496169949286089 : Int) = (558801781038092439241 : Int) * 573394802467 * 573394802467 := rfl
  have hBridge6 : (q11EdgeS002G015082F03LogY * q11EdgeS002G015082F03LogY) = N3.frac (558801781038092439241) (328781599496169949286089) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G015082F03LogY ^ 2) = (q11EdgeS002G015082F03LogY * q11EdgeS002G015082F03LogY) := pow_two q11EdgeS002G015082F03LogY
  have hBridge8 : (q11EdgeS002G015082F03LogY ^ 2) = N3.frac (558801781038092439241) (328781599496169949286089) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G015082F03LogH2 = N3.frac (24659448615444792629342275721148642887070441875895179904085158996764317792) (123147542831104946766473107479763295759320141447784685515076744781173087585) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G015082F03LogH3 = N3.frac (10715803077142419007244138699800486407195596429855) (74911456735911110596218481000737216201412858733253) := rfl
  have hInt19 : (328781599496169949286089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (74911456735911110596218481000737216201412858733253 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (24629508566220989353294621495952659151864028289556937103015348956234617517 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (558801781038092439241 : Int) * (10715803077142419007244138699800486407195596429855 : Int) * (24629508566220989353294621495952659151864028289556937103015348956234617517 : Int) = (5988009844760655209530845039196747041282717267648560213962008105940055 : Int) * 328781599496169949286089 * 74911456735911110596218481000737216201412858733253 := rfl
  have hBridge23 : ((q11EdgeS002G015082F03LogY ^ 2) * q11EdgeS002G015082F03LogH3) = N3.frac (5988009844760655209530845039196747041282717267648560213962008105940055) (24629508566220989353294621495952659151864028289556937103015348956234617517) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (24629508566220989353294621495952659151864028289556937103015348956234617517 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (123147542831104946766473107479763295759320141447784685515076744781173087585 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 24629508566220989353294621495952659151864028289556937103015348956234617517 + (5988009844760655209530845039196747041282717267648560213962008105940055 : Int) * 5) * (123147542831104946766473107479763295759320141447784685515076744781173087585 : Int) = (24659448615444792629342275721148642887070441875895179904085158996764317792 : Int) * 5 * 24629508566220989353294621495952659151864028289556937103015348956234617517 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS002G015082F03LogY ^ 2) * q11EdgeS002G015082F03LogH3)) = N3.frac (24659448615444792629342275721148642887070441875895179904085158996764317792) (123147542831104946766473107479763295759320141447784685515076744781173087585) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (123147542831104946766473107479763295759320141447784685515076744781173087585 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (123147542831104946766473107479763295759320141447784685515076744781173087585 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (24659448615444792629342275721148642887070441875895179904085158996764317792 : Int) * 123147542831104946766473107479763295759320141447784685515076744781173087585 = (24659448615444792629342275721148642887070441875895179904085158996764317792 : Int) * 123147542831104946766473107479763295759320141447784685515076744781173087585 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS002G015082F03LogY ^ 2) * q11EdgeS002G015082F03LogH3)) = q11EdgeS002G015082F03LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G015082F03LogY ^ 2) 2 3 q11EdgeS002G015082F03LogH3 q11EdgeS002G015082F03LogH2 q11EdgeS002G015082F03LogH3_exact hBridge32
theorem q11EdgeS002G015082F03LogH1_exact : hsum (q11EdgeS002G015082F03LogY ^ 2) 1 5 = q11EdgeS002G015082F03LogH1 := by
  have hBridge1 : q11EdgeS002G015082F03LogY = N3.frac (23638988579) (573394802467) := rfl
  have hInt2 : (573394802467 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (573394802467 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (328781599496169949286089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (23638988579 : Int) * (23638988579 : Int) * (328781599496169949286089 : Int) = (558801781038092439241 : Int) * 573394802467 * 573394802467 := rfl
  have hBridge6 : (q11EdgeS002G015082F03LogY * q11EdgeS002G015082F03LogY) = N3.frac (558801781038092439241) (328781599496169949286089) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G015082F03LogY ^ 2) = (q11EdgeS002G015082F03LogY * q11EdgeS002G015082F03LogY) := pow_two q11EdgeS002G015082F03LogY
  have hBridge8 : (q11EdgeS002G015082F03LogY ^ 2) = N3.frac (558801781038092439241) (328781599496169949286089) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G015082F03LogH1 = N3.frac (13509995112483655011412126628693026081228859499884151308020470848066352173961795750150758781644227) (40488646106033781415906722299472096284838393092860616288667324278520932915446806279923010619105065) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G015082F03LogH2 = N3.frac (24659448615444792629342275721148642887070441875895179904085158996764317792) (123147542831104946766473107479763295759320141447784685515076744781173087585) := rfl
  have hInt19 : (328781599496169949286089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (123147542831104946766473107479763295759320141447784685515076744781173087585 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (40488646106033781415906722299472096284838393092860616288667324278520932915446806279923010619105065 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (558801781038092439241 : Int) * (24659448615444792629342275721148642887070441875895179904085158996764317792 : Int) * (40488646106033781415906722299472096284838393092860616288667324278520932915446806279923010619105065 : Int) = (13779743805727872776552528868993986282728468930612545131362755226041202146193656843088575275872 : Int) * 328781599496169949286089 * 123147542831104946766473107479763295759320141447784685515076744781173087585 := rfl
  have hBridge23 : ((q11EdgeS002G015082F03LogY ^ 2) * q11EdgeS002G015082F03LogH2) = N3.frac (13779743805727872776552528868993986282728468930612545131362755226041202146193656843088575275872) (40488646106033781415906722299472096284838393092860616288667324278520932915446806279923010619105065) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (40488646106033781415906722299472096284838393092860616288667324278520932915446806279923010619105065 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (40488646106033781415906722299472096284838393092860616288667324278520932915446806279923010619105065 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 40488646106033781415906722299472096284838393092860616288667324278520932915446806279923010619105065 + (13779743805727872776552528868993986282728468930612545131362755226041202146193656843088575275872 : Int) * 3) * (40488646106033781415906722299472096284838393092860616288667324278520932915446806279923010619105065 : Int) = (13509995112483655011412126628693026081228859499884151308020470848066352173961795750150758781644227 : Int) * 3 * 40488646106033781415906722299472096284838393092860616288667324278520932915446806279923010619105065 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS002G015082F03LogY ^ 2) * q11EdgeS002G015082F03LogH2)) = N3.frac (13509995112483655011412126628693026081228859499884151308020470848066352173961795750150758781644227) (40488646106033781415906722299472096284838393092860616288667324278520932915446806279923010619105065) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (40488646106033781415906722299472096284838393092860616288667324278520932915446806279923010619105065 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (40488646106033781415906722299472096284838393092860616288667324278520932915446806279923010619105065 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (13509995112483655011412126628693026081228859499884151308020470848066352173961795750150758781644227 : Int) * 40488646106033781415906722299472096284838393092860616288667324278520932915446806279923010619105065 = (13509995112483655011412126628693026081228859499884151308020470848066352173961795750150758781644227 : Int) * 40488646106033781415906722299472096284838393092860616288667324278520932915446806279923010619105065 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS002G015082F03LogY ^ 2) * q11EdgeS002G015082F03LogH2)) = q11EdgeS002G015082F03LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G015082F03LogY ^ 2) 1 4 q11EdgeS002G015082F03LogH2 q11EdgeS002G015082F03LogH1 q11EdgeS002G015082F03LogH2_exact hBridge32
theorem q11EdgeS002G015082F03LogH0_exact : hsum (q11EdgeS002G015082F03LogY ^ 2) 0 6 = q11EdgeS002G015082F03LogH0 := by
  have hBridge1 : q11EdgeS002G015082F03LogY = N3.frac (23638988579) (573394802467) := rfl
  have hInt2 : (573394802467 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (573394802467 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (328781599496169949286089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (23638988579 : Int) * (23638988579 : Int) * (328781599496169949286089 : Int) = (558801781038092439241 : Int) * 573394802467 * 573394802467 := rfl
  have hBridge6 : (q11EdgeS002G015082F03LogY * q11EdgeS002G015082F03LogY) = N3.frac (558801781038092439241) (328781599496169949286089) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G015082F03LogY ^ 2) = (q11EdgeS002G015082F03LogY * q11EdgeS002G015082F03LogY) := pow_two q11EdgeS002G015082F03LogY
  have hBridge8 : (q11EdgeS002G015082F03LogY ^ 2) = N3.frac (558801781038092439241) (328781599496169949286089) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G015082F03LogH0 = N3.frac (13319471237506831477453217547980316366264381578786670107378934126318267776023819236317433012205436538275095828603909852492) (13311921828176159687031482385706077355992697354166296435673223744943670097561071983763767389212884484323647711700833940785) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G015082F03LogH1 = N3.frac (13509995112483655011412126628693026081228859499884151308020470848066352173961795750150758781644227) (40488646106033781415906722299472096284838393092860616288667324278520932915446806279923010619105065) := rfl
  have hInt19 : (328781599496169949286089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (40488646106033781415906722299472096284838393092860616288667324278520932915446806279923010619105065 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (13311921828176159687031482385706077355992697354166296435673223744943670097561071983763767389212884484323647711700833940785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (558801781038092439241 : Int) * (13509995112483655011412126628693026081228859499884151308020470848066352173961795750150758781644227 : Int) * (13311921828176159687031482385706077355992697354166296435673223744943670097561071983763767389212884484323647711700833940785 : Int) = (7549409330671790421735162274239010271684224620373671705710381374597678462747252553665622992552053951448116903075911707 : Int) * 328781599496169949286089 * 40488646106033781415906722299472096284838393092860616288667324278520932915446806279923010619105065 := rfl
  have hBridge23 : ((q11EdgeS002G015082F03LogY ^ 2) * q11EdgeS002G015082F03LogH1) = N3.frac (7549409330671790421735162274239010271684224620373671705710381374597678462747252553665622992552053951448116903075911707) (13311921828176159687031482385706077355992697354166296435673223744943670097561071983763767389212884484323647711700833940785) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (13311921828176159687031482385706077355992697354166296435673223744943670097561071983763767389212884484323647711700833940785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (13311921828176159687031482385706077355992697354166296435673223744943670097561071983763767389212884484323647711700833940785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 13311921828176159687031482385706077355992697354166296435673223744943670097561071983763767389212884484323647711700833940785 + (7549409330671790421735162274239010271684224620373671705710381374597678462747252553665622992552053951448116903075911707 : Int) * 1) * (13311921828176159687031482385706077355992697354166296435673223744943670097561071983763767389212884484323647711700833940785 : Int) = (13319471237506831477453217547980316366264381578786670107378934126318267776023819236317433012205436538275095828603909852492 : Int) * 1 * 13311921828176159687031482385706077355992697354166296435673223744943670097561071983763767389212884484323647711700833940785 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS002G015082F03LogY ^ 2) * q11EdgeS002G015082F03LogH1)) = N3.frac (13319471237506831477453217547980316366264381578786670107378934126318267776023819236317433012205436538275095828603909852492) (13311921828176159687031482385706077355992697354166296435673223744943670097561071983763767389212884484323647711700833940785) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (13311921828176159687031482385706077355992697354166296435673223744943670097561071983763767389212884484323647711700833940785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (13311921828176159687031482385706077355992697354166296435673223744943670097561071983763767389212884484323647711700833940785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (13319471237506831477453217547980316366264381578786670107378934126318267776023819236317433012205436538275095828603909852492 : Int) * 13311921828176159687031482385706077355992697354166296435673223744943670097561071983763767389212884484323647711700833940785 = (13319471237506831477453217547980316366264381578786670107378934126318267776023819236317433012205436538275095828603909852492 : Int) * 13311921828176159687031482385706077355992697354166296435673223744943670097561071983763767389212884484323647711700833940785 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS002G015082F03LogY ^ 2) * q11EdgeS002G015082F03LogH1)) = q11EdgeS002G015082F03LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G015082F03LogY ^ 2) 0 5 q11EdgeS002G015082F03LogH1 q11EdgeS002G015082F03LogH0 q11EdgeS002G015082F03LogH1_exact hBridge32
theorem q11EdgeS002G015082F03LogP0_exact : (q11EdgeS002G015082F03LogY ^ 2) ^ (0 : Nat) = q11EdgeS002G015082F03LogP0 := by
  have hBridge1 : q11EdgeS002G015082F03LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS002G015082F03LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS002G015082F03LogP1_exact : (q11EdgeS002G015082F03LogY ^ 2) ^ (1 : Nat) = q11EdgeS002G015082F03LogP1 := by
  have hBridge1 : q11EdgeS002G015082F03LogP1 = N3.frac (558801781038092439241) (328781599496169949286089) := rfl
  have hBridge2 : q11EdgeS002G015082F03LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS002G015082F03LogY = N3.frac (23638988579) (573394802467) := rfl
  have hInt4 : (573394802467 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (573394802467 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (328781599496169949286089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (23638988579 : Int) * (23638988579 : Int) * (328781599496169949286089 : Int) = (558801781038092439241 : Int) * 573394802467 * 573394802467 := rfl
  have hBridge8 : (q11EdgeS002G015082F03LogY * q11EdgeS002G015082F03LogY) = N3.frac (558801781038092439241) (328781599496169949286089) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G015082F03LogY ^ 2) = (q11EdgeS002G015082F03LogY * q11EdgeS002G015082F03LogY) := pow_two q11EdgeS002G015082F03LogY
  have hBridge10 : (q11EdgeS002G015082F03LogY ^ 2) = N3.frac (558801781038092439241) (328781599496169949286089) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (328781599496169949286089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (328781599496169949286089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (558801781038092439241 : Int) * (328781599496169949286089 : Int) = (558801781038092439241 : Int) * 1 * 328781599496169949286089 := rfl
  have hBridge15 : (q11EdgeS002G015082F03LogP0 * (q11EdgeS002G015082F03LogY ^ 2)) = N3.frac (558801781038092439241) (328781599496169949286089) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (328781599496169949286089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (328781599496169949286089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (558801781038092439241 : Int) * 328781599496169949286089 = (558801781038092439241 : Int) * 328781599496169949286089 := rfl
  have hBridge19 : (q11EdgeS002G015082F03LogP0 * (q11EdgeS002G015082F03LogY ^ 2)) = q11EdgeS002G015082F03LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G015082F03LogY ^ 2) 0 q11EdgeS002G015082F03LogP0 q11EdgeS002G015082F03LogP1 q11EdgeS002G015082F03LogP0_exact hBridge19
theorem q11EdgeS002G015082F03LogP2_exact : (q11EdgeS002G015082F03LogY ^ 2) ^ (2 : Nat) = q11EdgeS002G015082F03LogP2 := by
  have hBridge1 : q11EdgeS002G015082F03LogP2 = N3.frac (312259430491344206782461210369329276656081) (108097340167259899850243118327182130160768915921) := rfl
  have hBridge2 : q11EdgeS002G015082F03LogP1 = N3.frac (558801781038092439241) (328781599496169949286089) := rfl
  have hBridge3 : q11EdgeS002G015082F03LogY = N3.frac (23638988579) (573394802467) := rfl
  have hInt4 : (573394802467 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (573394802467 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (328781599496169949286089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (23638988579 : Int) * (23638988579 : Int) * (328781599496169949286089 : Int) = (558801781038092439241 : Int) * 573394802467 * 573394802467 := rfl
  have hBridge8 : (q11EdgeS002G015082F03LogY * q11EdgeS002G015082F03LogY) = N3.frac (558801781038092439241) (328781599496169949286089) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G015082F03LogY ^ 2) = (q11EdgeS002G015082F03LogY * q11EdgeS002G015082F03LogY) := pow_two q11EdgeS002G015082F03LogY
  have hBridge10 : (q11EdgeS002G015082F03LogY ^ 2) = N3.frac (558801781038092439241) (328781599496169949286089) := hBridge9.trans hBridge8
  have hInt11 : (328781599496169949286089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (328781599496169949286089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (108097340167259899850243118327182130160768915921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (558801781038092439241 : Int) * (558801781038092439241 : Int) * (108097340167259899850243118327182130160768915921 : Int) = (312259430491344206782461210369329276656081 : Int) * 328781599496169949286089 * 328781599496169949286089 := rfl
  have hBridge15 : (q11EdgeS002G015082F03LogP1 * (q11EdgeS002G015082F03LogY ^ 2)) = N3.frac (312259430491344206782461210369329276656081) (108097340167259899850243118327182130160768915921) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (108097340167259899850243118327182130160768915921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (108097340167259899850243118327182130160768915921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (312259430491344206782461210369329276656081 : Int) * 108097340167259899850243118327182130160768915921 = (312259430491344206782461210369329276656081 : Int) * 108097340167259899850243118327182130160768915921 := rfl
  have hBridge19 : (q11EdgeS002G015082F03LogP1 * (q11EdgeS002G015082F03LogY ^ 2)) = q11EdgeS002G015082F03LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G015082F03LogY ^ 2) 1 q11EdgeS002G015082F03LogP1 q11EdgeS002G015082F03LogP2 q11EdgeS002G015082F03LogP1_exact hBridge19
theorem q11EdgeS002G015082F03LogP3_exact : (q11EdgeS002G015082F03LogY ^ 2) ^ (3 : Nat) = q11EdgeS002G015082F03LogP3 := by
  have hBridge1 : q11EdgeS002G015082F03LogP3 = N3.frac (174491125904503571217492395891075111331292781921205245145674521) (35540416401473289110093248911908599064738857560688220927872076415922969) := rfl
  have hBridge2 : q11EdgeS002G015082F03LogP2 = N3.frac (312259430491344206782461210369329276656081) (108097340167259899850243118327182130160768915921) := rfl
  have hBridge3 : q11EdgeS002G015082F03LogY = N3.frac (23638988579) (573394802467) := rfl
  have hInt4 : (573394802467 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (573394802467 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (328781599496169949286089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (23638988579 : Int) * (23638988579 : Int) * (328781599496169949286089 : Int) = (558801781038092439241 : Int) * 573394802467 * 573394802467 := rfl
  have hBridge8 : (q11EdgeS002G015082F03LogY * q11EdgeS002G015082F03LogY) = N3.frac (558801781038092439241) (328781599496169949286089) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G015082F03LogY ^ 2) = (q11EdgeS002G015082F03LogY * q11EdgeS002G015082F03LogY) := pow_two q11EdgeS002G015082F03LogY
  have hBridge10 : (q11EdgeS002G015082F03LogY ^ 2) = N3.frac (558801781038092439241) (328781599496169949286089) := hBridge9.trans hBridge8
  have hInt11 : (108097340167259899850243118327182130160768915921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (328781599496169949286089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (35540416401473289110093248911908599064738857560688220927872076415922969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (312259430491344206782461210369329276656081 : Int) * (558801781038092439241 : Int) * (35540416401473289110093248911908599064738857560688220927872076415922969 : Int) = (174491125904503571217492395891075111331292781921205245145674521 : Int) * 108097340167259899850243118327182130160768915921 * 328781599496169949286089 := rfl
  have hBridge15 : (q11EdgeS002G015082F03LogP2 * (q11EdgeS002G015082F03LogY ^ 2)) = N3.frac (174491125904503571217492395891075111331292781921205245145674521) (35540416401473289110093248911908599064738857560688220927872076415922969) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (35540416401473289110093248911908599064738857560688220927872076415922969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (35540416401473289110093248911908599064738857560688220927872076415922969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (174491125904503571217492395891075111331292781921205245145674521 : Int) * 35540416401473289110093248911908599064738857560688220927872076415922969 = (174491125904503571217492395891075111331292781921205245145674521 : Int) * 35540416401473289110093248911908599064738857560688220927872076415922969 := rfl
  have hBridge19 : (q11EdgeS002G015082F03LogP2 * (q11EdgeS002G015082F03LogY ^ 2)) = q11EdgeS002G015082F03LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G015082F03LogY ^ 2) 2 q11EdgeS002G015082F03LogP2 q11EdgeS002G015082F03LogP3 q11EdgeS002G015082F03LogP2_exact hBridge19
theorem q11EdgeS002G015082F03LogP4_exact : (q11EdgeS002G015082F03LogY ^ 2) ^ (4 : Nat) = q11EdgeS002G015082F03LogP4 := by
  have hBridge1 : q11EdgeS002G015082F03LogP4 = N3.frac (97505951930778624128806072632759699703559984302568673571259900831324017885154278561) (11685034951236300552931232986860633848438208684808258669168058954840096079494027786413567278241) := rfl
  have hBridge2 : q11EdgeS002G015082F03LogP3 = N3.frac (174491125904503571217492395891075111331292781921205245145674521) (35540416401473289110093248911908599064738857560688220927872076415922969) := rfl
  have hBridge3 : q11EdgeS002G015082F03LogY = N3.frac (23638988579) (573394802467) := rfl
  have hInt4 : (573394802467 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (573394802467 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (328781599496169949286089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (23638988579 : Int) * (23638988579 : Int) * (328781599496169949286089 : Int) = (558801781038092439241 : Int) * 573394802467 * 573394802467 := rfl
  have hBridge8 : (q11EdgeS002G015082F03LogY * q11EdgeS002G015082F03LogY) = N3.frac (558801781038092439241) (328781599496169949286089) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G015082F03LogY ^ 2) = (q11EdgeS002G015082F03LogY * q11EdgeS002G015082F03LogY) := pow_two q11EdgeS002G015082F03LogY
  have hBridge10 : (q11EdgeS002G015082F03LogY ^ 2) = N3.frac (558801781038092439241) (328781599496169949286089) := hBridge9.trans hBridge8
  have hInt11 : (35540416401473289110093248911908599064738857560688220927872076415922969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (328781599496169949286089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (11685034951236300552931232986860633848438208684808258669168058954840096079494027786413567278241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (174491125904503571217492395891075111331292781921205245145674521 : Int) * (558801781038092439241 : Int) * (11685034951236300552931232986860633848438208684808258669168058954840096079494027786413567278241 : Int) = (97505951930778624128806072632759699703559984302568673571259900831324017885154278561 : Int) * 35540416401473289110093248911908599064738857560688220927872076415922969 * 328781599496169949286089 := rfl
  have hBridge15 : (q11EdgeS002G015082F03LogP3 * (q11EdgeS002G015082F03LogY ^ 2)) = N3.frac (97505951930778624128806072632759699703559984302568673571259900831324017885154278561) (11685034951236300552931232986860633848438208684808258669168058954840096079494027786413567278241) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (11685034951236300552931232986860633848438208684808258669168058954840096079494027786413567278241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (11685034951236300552931232986860633848438208684808258669168058954840096079494027786413567278241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (97505951930778624128806072632759699703559984302568673571259900831324017885154278561 : Int) * 11685034951236300552931232986860633848438208684808258669168058954840096079494027786413567278241 = (97505951930778624128806072632759699703559984302568673571259900831324017885154278561 : Int) * 11685034951236300552931232986860633848438208684808258669168058954840096079494027786413567278241 := rfl
  have hBridge19 : (q11EdgeS002G015082F03LogP3 * (q11EdgeS002G015082F03LogY ^ 2)) = q11EdgeS002G015082F03LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G015082F03LogY ^ 2) 3 q11EdgeS002G015082F03LogP3 q11EdgeS002G015082F03LogP4 q11EdgeS002G015082F03LogP3_exact hBridge19
theorem q11EdgeS002G015082F03LogP5_exact : (q11EdgeS002G015082F03LogY ^ 2) ^ (5 : Nat) = q11EdgeS002G015082F03LogP5 := by
  have hBridge1 : q11EdgeS002G015082F03LogP5 = N3.frac (54486499600733723429465458168249601019009723035718682079872173956670422038536959860531153812996081412201) (3841824481436121121798407614922388847328339784752177903513195885986629176785302159816383084909923372099176828773689449) := rfl
  have hBridge2 : q11EdgeS002G015082F03LogP4 = N3.frac (97505951930778624128806072632759699703559984302568673571259900831324017885154278561) (11685034951236300552931232986860633848438208684808258669168058954840096079494027786413567278241) := rfl
  have hBridge3 : q11EdgeS002G015082F03LogY = N3.frac (23638988579) (573394802467) := rfl
  have hInt4 : (573394802467 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (573394802467 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (328781599496169949286089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (23638988579 : Int) * (23638988579 : Int) * (328781599496169949286089 : Int) = (558801781038092439241 : Int) * 573394802467 * 573394802467 := rfl
  have hBridge8 : (q11EdgeS002G015082F03LogY * q11EdgeS002G015082F03LogY) = N3.frac (558801781038092439241) (328781599496169949286089) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G015082F03LogY ^ 2) = (q11EdgeS002G015082F03LogY * q11EdgeS002G015082F03LogY) := pow_two q11EdgeS002G015082F03LogY
  have hBridge10 : (q11EdgeS002G015082F03LogY ^ 2) = N3.frac (558801781038092439241) (328781599496169949286089) := hBridge9.trans hBridge8
  have hInt11 : (11685034951236300552931232986860633848438208684808258669168058954840096079494027786413567278241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (328781599496169949286089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (3841824481436121121798407614922388847328339784752177903513195885986629176785302159816383084909923372099176828773689449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (97505951930778624128806072632759699703559984302568673571259900831324017885154278561 : Int) * (558801781038092439241 : Int) * (3841824481436121121798407614922388847328339784752177903513195885986629176785302159816383084909923372099176828773689449 : Int) = (54486499600733723429465458168249601019009723035718682079872173956670422038536959860531153812996081412201 : Int) * 11685034951236300552931232986860633848438208684808258669168058954840096079494027786413567278241 * 328781599496169949286089 := rfl
  have hBridge15 : (q11EdgeS002G015082F03LogP4 * (q11EdgeS002G015082F03LogY ^ 2)) = N3.frac (54486499600733723429465458168249601019009723035718682079872173956670422038536959860531153812996081412201) (3841824481436121121798407614922388847328339784752177903513195885986629176785302159816383084909923372099176828773689449) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (3841824481436121121798407614922388847328339784752177903513195885986629176785302159816383084909923372099176828773689449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (3841824481436121121798407614922388847328339784752177903513195885986629176785302159816383084909923372099176828773689449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (54486499600733723429465458168249601019009723035718682079872173956670422038536959860531153812996081412201 : Int) * 3841824481436121121798407614922388847328339784752177903513195885986629176785302159816383084909923372099176828773689449 = (54486499600733723429465458168249601019009723035718682079872173956670422038536959860531153812996081412201 : Int) * 3841824481436121121798407614922388847328339784752177903513195885986629176785302159816383084909923372099176828773689449 := rfl
  have hBridge19 : (q11EdgeS002G015082F03LogP4 * (q11EdgeS002G015082F03LogY ^ 2)) = q11EdgeS002G015082F03LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G015082F03LogY ^ 2) 4 q11EdgeS002G015082F03LogP4 q11EdgeS002G015082F03LogP5 q11EdgeS002G015082F03LogP4_exact hBridge19
theorem q11EdgeS002G015082F03LogP6_exact : (q11EdgeS002G015082F03LogY ^ 2) ^ (6 : Nat) = q11EdgeS002G015082F03LogP6 := by
  have hBridge1 : q11EdgeS002G015082F03LogP6 = N3.frac (30447153019421317234642446021155485816344323170815445721931707029225374960647154422555116860707290049768092637346356068579441) (1263121197990111576902769599118076416315816381928739310048012749699940781178707634956088088196252331450167913855114483846753577219204141774961) := rfl
  have hBridge2 : q11EdgeS002G015082F03LogP5 = N3.frac (54486499600733723429465458168249601019009723035718682079872173956670422038536959860531153812996081412201) (3841824481436121121798407614922388847328339784752177903513195885986629176785302159816383084909923372099176828773689449) := rfl
  have hBridge3 : q11EdgeS002G015082F03LogY = N3.frac (23638988579) (573394802467) := rfl
  have hInt4 : (573394802467 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (573394802467 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (328781599496169949286089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (23638988579 : Int) * (23638988579 : Int) * (328781599496169949286089 : Int) = (558801781038092439241 : Int) * 573394802467 * 573394802467 := rfl
  have hBridge8 : (q11EdgeS002G015082F03LogY * q11EdgeS002G015082F03LogY) = N3.frac (558801781038092439241) (328781599496169949286089) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G015082F03LogY ^ 2) = (q11EdgeS002G015082F03LogY * q11EdgeS002G015082F03LogY) := pow_two q11EdgeS002G015082F03LogY
  have hBridge10 : (q11EdgeS002G015082F03LogY ^ 2) = N3.frac (558801781038092439241) (328781599496169949286089) := hBridge9.trans hBridge8
  have hInt11 : (3841824481436121121798407614922388847328339784752177903513195885986629176785302159816383084909923372099176828773689449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (328781599496169949286089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1263121197990111576902769599118076416315816381928739310048012749699940781178707634956088088196252331450167913855114483846753577219204141774961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (54486499600733723429465458168249601019009723035718682079872173956670422038536959860531153812996081412201 : Int) * (558801781038092439241 : Int) * (1263121197990111576902769599118076416315816381928739310048012749699940781178707634956088088196252331450167913855114483846753577219204141774961 : Int) = (30447153019421317234642446021155485816344323170815445721931707029225374960647154422555116860707290049768092637346356068579441 : Int) * 3841824481436121121798407614922388847328339784752177903513195885986629176785302159816383084909923372099176828773689449 * 328781599496169949286089 := rfl
  have hBridge15 : (q11EdgeS002G015082F03LogP5 * (q11EdgeS002G015082F03LogY ^ 2)) = N3.frac (30447153019421317234642446021155485816344323170815445721931707029225374960647154422555116860707290049768092637346356068579441) (1263121197990111576902769599118076416315816381928739310048012749699940781178707634956088088196252331450167913855114483846753577219204141774961) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1263121197990111576902769599118076416315816381928739310048012749699940781178707634956088088196252331450167913855114483846753577219204141774961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1263121197990111576902769599118076416315816381928739310048012749699940781178707634956088088196252331450167913855114483846753577219204141774961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (30447153019421317234642446021155485816344323170815445721931707029225374960647154422555116860707290049768092637346356068579441 : Int) * 1263121197990111576902769599118076416315816381928739310048012749699940781178707634956088088196252331450167913855114483846753577219204141774961 = (30447153019421317234642446021155485816344323170815445721931707029225374960647154422555116860707290049768092637346356068579441 : Int) * 1263121197990111576902769599118076416315816381928739310048012749699940781178707634956088088196252331450167913855114483846753577219204141774961 := rfl
  have hBridge19 : (q11EdgeS002G015082F03LogP5 * (q11EdgeS002G015082F03LogY ^ 2)) = q11EdgeS002G015082F03LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G015082F03LogY ^ 2) 5 q11EdgeS002G015082F03LogP5 q11EdgeS002G015082F03LogP6 q11EdgeS002G015082F03LogP5_exact hBridge19
def q11EdgeS002G015082F03LogPositive : QI := ⟨((60958220197 : Rat) / 17179869184), ((1950663046305 : Rat) / 549755813888)⟩
theorem q11EdgeS002G015082F03LogPositive_exact : logPos q11EdgeS002G015082F03LogArgument q11EdgeS002G015082F03LogK = q11EdgeS002G015082F03LogPositive := by
  refine q11LogPos082_exact q11EdgeS002G015082F03LogArgument q11EdgeS002G015082F03LogK q11EdgeS002G015082F03LogDown q11EdgeS002G015082F03LogUp q11EdgeS002G015082F03LogY q11EdgeS002G015082F03LogH0 q11EdgeS002G015082F03LogP6 q11EdgeS002G015082F03LogPositive
    q11EdgeS002G015082F03LogDown_exact q11EdgeS002G015082F03LogUp_exact q11EdgeS002G015082F03LogY_exact q11EdgeS002G015082F03LogH0_exact q11EdgeS002G015082F03LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G015082F03LogDown = N3.frac (298516895523) (274877906944) := rfl
  have hBridge5 : q11EdgeS002G015082F03LogUp = N3.frac (1194067582093) (1099511627776) := rfl
  have hBridge6 : q11EdgeS002G015082F03LogY = N3.frac (23638988579) (573394802467) := rfl
  have hBridge7 : q11EdgeS002G015082F03LogH0 = N3.frac (13319471237506831477453217547980316366264381578786670107378934126318267776023819236317433012205436538275095828603909852492) (13311921828176159687031482385706077355992697354166296435673223744943670097561071983763767389212884484323647711700833940785) := rfl
  have hBridge8 : q11EdgeS002G015082F03LogP6 = N3.frac (30447153019421317234642446021155485816344323170815445721931707029225374960647154422555116860707290049768092637346356068579441) (1263121197990111576902769599118076416315816381928739310048012749699940781178707634956088088196252331450167913855114483846753577219204141774961) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (274877906944 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 274877906943 rfl
  have hInt11 : (0 : Int) * 274877906944 < (298516895523 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 298516895522 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS002G015082F03LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt14 : 0 < (573394802467 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 573394802466 rfl
  have hInt15 : (0 : Int) * 573394802467 ≤ (23638988579 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 23638988579 rfl
  have hBridge16 : (0 : Rat) ≤ q11EdgeS002G015082F03LogY := by simpa only [hBridge1, hBridge6] using N3.le hInt13 hInt14 hInt15
  have hInt17 : (573394802467 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (13311921828176159687031482385706077355992697354166296435673223744943670097561071983763767389212884484323647711700833940785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (7632986787123214598624065384162126129860854338086697084201814301393069705633045488598993233329458205500047137747596242075584249916595 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (23638988579 : Int) * (13319471237506831477453217547980316366264381578786670107378934126318267776023819236317433012205436538275095828603909852492 : Int) * (7632986787123214598624065384162126129860854338086697084201814301393069705633045488598993233329458205500047137747596242075584249916595 : Int) = (314858828461742985729994305623509083098930497035436083345771327437230875276490792959268300994121881929994286652498366517803962688868 : Int) * 573394802467 * 13311921828176159687031482385706077355992697354166296435673223744943670097561071983763767389212884484323647711700833940785 := rfl
  have hBridge21 : (q11EdgeS002G015082F03LogY * q11EdgeS002G015082F03LogH0) = N3.frac (314858828461742985729994305623509083098930497035436083345771327437230875276490792959268300994121881929994286652498366517803962688868) (7632986787123214598624065384162126129860854338086697084201814301393069705633045488598993233329458205500047137747596242075584249916595) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (7632986787123214598624065384162126129860854338086697084201814301393069705633045488598993233329458205500047137747596242075584249916595 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (7632986787123214598624065384162126129860854338086697084201814301393069705633045488598993233329458205500047137747596242075584249916595 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2 : Int) * (314858828461742985729994305623509083098930497035436083345771327437230875276490792959268300994121881929994286652498366517803962688868 : Int) * (7632986787123214598624065384162126129860854338086697084201814301393069705633045488598993233329458205500047137747596242075584249916595 : Int) = (629717656923485971459988611247018166197860994070872166691542654874461750552981585918536601988243763859988573304996733035607925377736 : Int) * 1 * 7632986787123214598624065384162126129860854338086697084201814301393069705633045488598993233329458205500047137747596242075584249916595 := rfl
  have hBridge26 : ((2 : Rat) * (q11EdgeS002G015082F03LogY * q11EdgeS002G015082F03LogH0)) = N3.frac (629717656923485971459988611247018166197860994070872166691542654874461750552981585918536601988243763859988573304996733035607925377736) (7632986787123214598624065384162126129860854338086697084201814301393069705633045488598993233329458205500047137747596242075584249916595) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge21).trans (N3.mul hInt22 hInt23 hInt24 hInt25)
  have hInt27 : (573394802467 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1263121197990111576902769599118076416315816381928739310048012749699940781178707634956088088196252331450167913855114483846753577219204141774961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (724267129813420425057453453951522204142418790203872105155318138900095057745562735771990873550341779921557242618934841922979929708831190032002025361628787 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (23638988579 : Int) * (30447153019421317234642446021155485816344323170815445721931707029225374960647154422555116860707290049768092637346356068579441 : Int) * (724267129813420425057453453951522204142418790203872105155318138900095057745562735771990873550341779921557242618934841922979929708831190032002025361628787 : Int) = (719739902489165883298848644642718521595759946966391387537538032281832657911730657843629747468269963348508283452844499972416746553204339 : Int) * 573394802467 * 1263121197990111576902769599118076416315816381928739310048012749699940781178707634956088088196252331450167913855114483846753577219204141774961 := rfl
  have hBridge31 : (q11EdgeS002G015082F03LogY * q11EdgeS002G015082F03LogP6) = N3.frac (719739902489165883298848644642718521595759946966391387537538032281832657911730657843629747468269963348508283452844499972416746553204339) (724267129813420425057453453951522204142418790203872105155318138900095057745562735771990873550341779921557242618934841922979929708831190032002025361628787) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge8).trans (N3.mul hInt27 hInt28 hInt29 hInt30)
  have hInt32 : (573394802467 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (573394802467 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (328781599496169949286089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (23638988579 : Int) * (23638988579 : Int) * (328781599496169949286089 : Int) = (558801781038092439241 : Int) * 573394802467 * 573394802467 := rfl
  have hBridge36 : (q11EdgeS002G015082F03LogY * q11EdgeS002G015082F03LogY) = N3.frac (558801781038092439241) (328781599496169949286089) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt32 hInt33 hInt34 hInt35)
  have hBridge37 : (q11EdgeS002G015082F03LogY ^ 2) = (q11EdgeS002G015082F03LogY * q11EdgeS002G015082F03LogY) := pow_two q11EdgeS002G015082F03LogY
  have hBridge38 : (q11EdgeS002G015082F03LogY ^ 2) = N3.frac (558801781038092439241) (328781599496169949286089) := hBridge37.trans hBridge36
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (328781599496169949286089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (328781599496169949286089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((1 : Int) * 328781599496169949286089 - (558801781038092439241 : Int) * 1) * (328781599496169949286089 : Int) = (328222797715131856846848 : Int) * 1 * 328781599496169949286089 := rfl
  have hBridge43 : ((1 : Rat) - (q11EdgeS002G015082F03LogY ^ 2)) = N3.frac (328222797715131856846848) (328781599496169949286089) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge38).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (724267129813420425057453453951522204142418790203872105155318138900095057745562735771990873550341779921557242618934841922979929708831190032002025361628787 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (328781599496169949286089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (723036155322429175629005495873770707263065402094319572534043276107621739533492700585582955179690208171787296627885558071274870579563078485616680641757184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (328222797715131856846848 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (719739902489165883298848644642718521595759946966391387537538032281832657911730657843629747468269963348508283452844499972416746553204339 : Int) * 328781599496169949286089 * (723036155322429175629005495873770707263065402094319572534043276107621739533492700585582955179690208171787296627885558071274870579563078485616680641757184 : Int) = (719739902489165883298848644642718521595759946966391387537538032281832657911730657843629747468269963348508283452844499972416746553204339 : Int) * 724267129813420425057453453951522204142418790203872105155318138900095057745562735771990873550341779921557242618934841922979929708831190032002025361628787 * (328222797715131856846848 : Int) := rfl
  have hBridge49 : ((q11EdgeS002G015082F03LogY * q11EdgeS002G015082F03LogP6) / ((1 : Rat) - (q11EdgeS002G015082F03LogY ^ 2))) = N3.frac (719739902489165883298848644642718521595759946966391387537538032281832657911730657843629747468269963348508283452844499972416746553204339) (723036155322429175629005495873770707263065402094319572534043276107621739533492700585582955179690208171787296627885558071274870579563078485616680641757184) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge31 hBridge43).trans (N3.div hInt44 hInt47 hInt45 hInt46 hInt48)
  have hInt50 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (723036155322429175629005495873770707263065402094319572534043276107621739533492700585582955179690208171787296627885558071274870579563078485616680641757184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (361518077661214587814502747936885353631532701047159786267021638053810869766746350292791477589845104085893648313942779035637435289781539242808340320878592 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (2 : Int) * (719739902489165883298848644642718521595759946966391387537538032281832657911730657843629747468269963348508283452844499972416746553204339 : Int) * (361518077661214587814502747936885353631532701047159786267021638053810869766746350292791477589845104085893648313942779035637435289781539242808340320878592 : Int) = (719739902489165883298848644642718521595759946966391387537538032281832657911730657843629747468269963348508283452844499972416746553204339 : Int) * 1 * 723036155322429175629005495873770707263065402094319572534043276107621739533492700585582955179690208171787296627885558071274870579563078485616680641757184 := rfl
  have hBridge54 : ((2 : Rat) * ((q11EdgeS002G015082F03LogY * q11EdgeS002G015082F03LogP6) / ((1 : Rat) - (q11EdgeS002G015082F03LogY ^ 2)))) = N3.frac (719739902489165883298848644642718521595759946966391387537538032281832657911730657843629747468269963348508283452844499972416746553204339) (361518077661214587814502747936885353631532701047159786267021638053810869766746350292791477589845104085893648313942779035637435289781539242808340320878592) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge49).trans (N3.mul hInt50 hInt51 hInt52 hInt53)
  have hInt55 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge56 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt55
  have hBridge57 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge58 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hBridge60 : (q11EdgeS002G015082F03LogK : Rat) = (5 : Rat) := by simp only [q11EdgeS002G015082F03LogK, Int.cast_ofNat]
  have hBridge61 : (q11EdgeS002G015082F03LogK : Rat) = N3.frac (5) (1) := hBridge60.trans hBridge59
  have hInt62 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : (0 : Int) * 1 ≤ (5 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5 rfl
  have hBridge65 : (0 : Rat) ≤ (q11EdgeS002G015082F03LogK : Rat) := by simpa only [hBridge1, hBridge61] using N3.le hInt62 hInt63 hInt64
  have hInt66 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt67 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : ((1194067582093 : Int) * 274877906944 - (298516895523 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 274877906944 := rfl
  have hBridge70 : (q11EdgeS002G015082F03LogUp - q11EdgeS002G015082F03LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt66 hInt67 hInt68 hInt69)
  have hInt71 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt72 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1194067582092 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (298516895523 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (1 : Int) * 274877906944 * (1194067582092 : Int) = (1 : Int) * 1099511627776 * (298516895523 : Int) := rfl
  have hBridge76 : ((q11EdgeS002G015082F03LogUp - q11EdgeS002G015082F03LogDown) / q11EdgeS002G015082F03LogDown) = N3.frac (1) (1194067582092) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge70 hBridge4).trans (N3.div hInt71 hInt74 hInt72 hInt73 hInt75)
  have hInt77 : (7632986787123214598624065384162126129860854338086697084201814301393069705633045488598993233329458205500047137747596242075584249916595 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt78 : (361518077661214587814502747936885353631532701047159786267021638053810869766746350292791477589845104085893648313942779035637435289781539242808340320878592 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (1807590388306072939072513739684426768157663505235798931335108190269054348833731751463957387949225520429468241569713895178187176448907696214041701604392960 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : ((629717656923485971459988611247018166197860994070872166691542654874461750552981585918536601988243763859988573304996733035607925377736 : Int) * 361518077661214587814502747936885353631532701047159786267021638053810869766746350292791477589845104085893648313942779035637435289781539242808340320878592 - (719739902489165883298848644642718521595759946966391387537538032281832657911730657843629747468269963348508283452844499972416746553204339 : Int) * 7632986787123214598624065384162126129860854338086697084201814301393069705633045488598993233329458205500047137747596242075584249916595) * (1807590388306072939072513739684426768157663505235798931335108190269054348833731751463957387949225520429468241569713895178187176448907696214041701604392960 : Int) = (149125318272759114603175340845748428872397326575187849964333282223956302238685528120972951462627392129369230384743378998084488189405548181942491727701953 : Int) * 7632986787123214598624065384162126129860854338086697084201814301393069705633045488598993233329458205500047137747596242075584249916595 * 361518077661214587814502747936885353631532701047159786267021638053810869766746350292791477589845104085893648313942779035637435289781539242808340320878592 := rfl
  have hBridge81 : (((2 : Rat) * (q11EdgeS002G015082F03LogY * q11EdgeS002G015082F03LogH0)) - ((2 : Rat) * ((q11EdgeS002G015082F03LogY * q11EdgeS002G015082F03LogP6) / ((1 : Rat) - (q11EdgeS002G015082F03LogY ^ 2))))) = N3.frac (149125318272759114603175340845748428872397326575187849964333282223956302238685528120972951462627392129369230384743378998084488189405548181942491727701953) (1807590388306072939072513739684426768157663505235798931335108190269054348833731751463957387949225520429468241569713895178187176448907696214041701604392960) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge26 hBridge54).trans (N3.sub hInt77 hInt78 hInt79 hInt80)
  have hInt82 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt83 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (5 : Int) * (693147180559945309417 : Int) * (200000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge86 : ((q11EdgeS002G015082F03LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge57).trans (N3.mul hInt82 hInt83 hInt84 hInt85)
  have hInt87 : (1807590388306072939072513739684426768157663505235798931335108190269054348833731751463957387949225520429468241569713895178187176448907696214041701604392960 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (34477050558206042081308626931847129214432973961559275271131671719914519287752757100371501692757139595593800383943822768748992470720437931328615219200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : ((149125318272759114603175340845748428872397326575187849964333282223956302238685528120972951462627392129369230384743378998084488189405548181942491727701953 : Int) * 200000000000000000000 + (693147180559945309417 : Int) * 1807590388306072939072513739684426768157663505235798931335108190269054348833731751463957387949225520429468241569713895178187176448907696214041701604392960) * (34477050558206042081308626931847129214432973961559275271131671719914519287752757100371501692757139595593800383943822768748992470720437931328615219200000000000000000000 : Int) = (122332691661468793563108346244029377461152826117560105206855656211502534496684179674681749730106362668430742048544510354969147235614606496169412180258852624975757724157 : Int) * 1807590388306072939072513739684426768157663505235798931335108190269054348833731751463957387949225520429468241569713895178187176448907696214041701604392960 * 200000000000000000000 := rfl
  have hBridge91 : ((((2 : Rat) * (q11EdgeS002G015082F03LogY * q11EdgeS002G015082F03LogH0)) - ((2 : Rat) * ((q11EdgeS002G015082F03LogY * q11EdgeS002G015082F03LogP6) / ((1 : Rat) - (q11EdgeS002G015082F03LogY ^ 2))))) + ((q11EdgeS002G015082F03LogK : Rat) * L2.lo)) = N3.frac (122332691661468793563108346244029377461152826117560105206855656211502534496684179674681749730106362668430742048544510354969147235614606496169412180258852624975757724157) (34477050558206042081308626931847129214432973961559275271131671719914519287752757100371501692757139595593800383943822768748992470720437931328615219200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge81 hBridge86).trans (N3.add hInt87 hInt88 hInt89 hInt90)
  have hInt92 : (7632986787123214598624065384162126129860854338086697084201814301393069705633045488598993233329458205500047137747596242075584249916595 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (361518077661214587814502747936885353631532701047159786267021638053810869766746350292791477589845104085893648313942779035637435289781539242808340320878592 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (54775466312305240577954961808618992974474651673812088828336611826334980267688840953453254180279561225135401259688299853884459892391142309516415200133120 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : ((629717656923485971459988611247018166197860994070872166691542654874461750552981585918536601988243763859988573304996733035607925377736 : Int) * 361518077661214587814502747936885353631532701047159786267021638053810869766746350292791477589845104085893648313942779035637435289781539242808340320878592 + (719739902489165883298848644642718521595759946966391387537538032281832657911730657843629747468269963348508283452844499972416746553204339 : Int) * 7632986787123214598624065384162126129860854338086697084201814301393069705633045488598993233329458205500047137747596242075584249916595) * (54775466312305240577954961808618992974474651673812088828336611826334980267688840953453254180279561225135401259688299853884459892391142309516415200133120 : Int) = (4518949038568458236381041385982038238208599181890092906725234905693035685274722755736349411513150623202021365680091287368706749025774178973029007871071 : Int) * 7632986787123214598624065384162126129860854338086697084201814301393069705633045488598993233329458205500047137747596242075584249916595 * 361518077661214587814502747936885353631532701047159786267021638053810869766746350292791477589845104085893648313942779035637435289781539242808340320878592 := rfl
  have hBridge96 : (((2 : Rat) * (q11EdgeS002G015082F03LogY * q11EdgeS002G015082F03LogH0)) + ((2 : Rat) * ((q11EdgeS002G015082F03LogY * q11EdgeS002G015082F03LogP6) / ((1 : Rat) - (q11EdgeS002G015082F03LogY ^ 2))))) = N3.frac (4518949038568458236381041385982038238208599181890092906725234905693035685274722755736349411513150623202021365680091287368706749025774178973029007871071) (54775466312305240577954961808618992974474651673812088828336611826334980267688840953453254180279561225135401259688299853884459892391142309516415200133120) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge26 hBridge54).trans (N3.add hInt92 hInt93 hInt94 hInt95)
  have hInt97 : (54775466312305240577954961808618992974474651673812088828336611826334980267688840953453254180279561225135401259688299853884459892391142309516415200133120 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1194067582092 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (1807590388306072939072513739684426768157663505235798931335108190269054348833731751463957387949225520429468241569713895178187176448907696214041701604392960 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : ((4518949038568458236381041385982038238208599181890092906725234905693035685274722755736349411513150623202021365680091287368706749025774178973029007871071 : Int) * 1194067582092 + (1 : Int) * 54775466312305240577954961808618992974474651673812088828336611826334980267688840953453254180279561225135401259688299853884459892391142309516415200133120) * (1807590388306072939072513739684426768157663505235798931335108190269054348833731751463957387949225520429468241569713895178187176448907696214041701604392960 : Int) = (149125318274272930914409601321752664570195958080102562876054637772513426130699539672424715104051166146419389405037081160019701729097976870657580521052223 : Int) * 54775466312305240577954961808618992974474651673812088828336611826334980267688840953453254180279561225135401259688299853884459892391142309516415200133120 * 1194067582092 := rfl
  have hBridge101 : ((((2 : Rat) * (q11EdgeS002G015082F03LogY * q11EdgeS002G015082F03LogH0)) + ((2 : Rat) * ((q11EdgeS002G015082F03LogY * q11EdgeS002G015082F03LogP6) / ((1 : Rat) - (q11EdgeS002G015082F03LogY ^ 2))))) + ((q11EdgeS002G015082F03LogUp - q11EdgeS002G015082F03LogDown) / q11EdgeS002G015082F03LogDown)) = N3.frac (149125318274272930914409601321752664570195958080102562876054637772513426130699539672424715104051166146419389405037081160019701729097976870657580521052223) (1807590388306072939072513739684426768157663505235798931335108190269054348833731751463957387949225520429468241569713895178187176448907696214041701604392960) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge96 hBridge76).trans (N3.add hInt97 hInt98 hInt99 hInt100)
  have hInt102 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (5 : Int) * (693147180559945309418 : Int) * (100000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge106 : ((q11EdgeS002G015082F03LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge58).trans (N3.mul hInt102 hInt103 hInt104 hInt105)
  have hInt107 : (1807590388306072939072513739684426768157663505235798931335108190269054348833731751463957387949225520429468241569713895178187176448907696214041701604392960 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (34477050558206042081308626931847129214432973961559275271131671719914519287752757100371501692757139595593800383943822768748992470720437931328615219200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : ((149125318274272930914409601321752664570195958080102562876054637772513426130699539672424715104051166146419389405037081160019701729097976870657580521052223 : Int) * 100000000000000000000 + (346573590279972654709 : Int) * 1807590388306072939072513739684426768157663505235798931335108190269054348833731751463957387949225520429468241569713895178187176448907696214041701604392960) * (34477050558206042081308626931847129214432973961559275271131671719914519287752757100371501692757139595593800383943822768748992470720437931328615219200000000000000000000 : Int) = (122332691661497667317996350783853569515770921519387666523393697766425327285164739071478873360355241772556145375724225125554828287775651535624940910185816592891678144003 : Int) * 1807590388306072939072513739684426768157663505235798931335108190269054348833731751463957387949225520429468241569713895178187176448907696214041701604392960 * 100000000000000000000 := rfl
  have hBridge111 : (((((2 : Rat) * (q11EdgeS002G015082F03LogY * q11EdgeS002G015082F03LogH0)) + ((2 : Rat) * ((q11EdgeS002G015082F03LogY * q11EdgeS002G015082F03LogP6) / ((1 : Rat) - (q11EdgeS002G015082F03LogY ^ 2))))) + ((q11EdgeS002G015082F03LogUp - q11EdgeS002G015082F03LogDown) / q11EdgeS002G015082F03LogDown)) + ((q11EdgeS002G015082F03LogK : Rat) * L2.hi)) = N3.frac (122332691661497667317996350783853569515770921519387666523393697766425327285164739071478873360355241772556145375724225125554828287775651535624940910185816592891678144003) (34477050558206042081308626931847129214432973961559275271131671719914519287752757100371501692757139595593800383943822768748992470720437931328615219200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge101 hBridge106).trans (N3.add hInt107 hInt108 hInt109 hInt110)
  have hInt112 : 0 < (34477050558206042081308626931847129214432973961559275271131671719914519287752757100371501692757139595593800383943822768748992470720437931328615219200000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt113 : (3901326092608 : Int) * 34477050558206042081308626931847129214432973961559275271131671719914519287752757100371501692757139595593800383943822768748992470720437931328615219200000000000000000000 ≤ (122332691661468793563108346244029377461152826117560105206855656211502534496684179674681749730106362668430742048544510354969147235614606496169412180258852624975757724157 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 26611726351563421679400399350191186258143825003271142452710526543700221125306016307626338408121611874059128599043879156648627048077251836434763047585847826868267384832 rfl
  have hInt114 : (122332691661468793563108346244029377461152826117560105206855656211502534496684179674681749730106362668430742048544510354969147235614606496169412180258852624975757724157 : Int) * 1099511627776 < ((3901326092608 : Int)+1) * 34477050558206042081308626931847129214432973961559275271131671719914519287752757100371501692757139595593800383943822768748992470720437931328615219200000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7865324206642620401908227581655942956289148958288132818421145176214298162446740792745163284635527721534671784899943612100365422643186094893852171614152173131732615167 rfl
  have hBridge115 : (rdn ((((2 : Rat) * (q11EdgeS002G015082F03LogY * q11EdgeS002G015082F03LogH0)) - ((2 : Rat) * ((q11EdgeS002G015082F03LogY * q11EdgeS002G015082F03LogP6) / ((1 : Rat) - (q11EdgeS002G015082F03LogY ^ 2))))) + ((q11EdgeS002G015082F03LogK : Rat) * L2.lo))) = N3.frac (3901326092608) 1099511627776 := root129_rdn_cert (3901326092608 : Int) hInt112 hBridge91 hInt113 hInt114
  have hInt116 : 0 < (34477050558206042081308626931847129214432973961559275271131671719914519287752757100371501692757139595593800383943822768748992470720437931328615219200000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt117 : ((3901326092610 : Int)-1) * 34477050558206042081308626931847129214432973961559275271131671719914519287752757100371501692757139595593800383943822768748992470720437931328615219200000000000000000000 < (122332691661497667317996350783853569515770921519387666523393697766425327285164739071478873360355241772556145375724225125554828287775651535624940910185816592891678144003 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 23881705030272487756666995255532030331993599448903526261868859689999625941011342736914252491719281378359818909152634927050628406355352509836185785319346957021062627327 rfl
  have hInt118 : (122332691661497667317996350783853569515770921519387666523393697766425327285164739071478873360355241772556145375724225125554828287775651535624940910185816592891678144003 : Int) * 1099511627776 ≤ (3901326092610 : Int) * 34477050558206042081308626931847129214432973961559275271131671719914519287752757100371501692757139595593800383943822768748992470720437931328615219200000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 10595345527933554324641631676315098882439374512655749009262812029914893346741414363457249201037858217233981474791187841698364064365085421492429433880653042978937372672 rfl
  have hBridge119 : (rup (((((2 : Rat) * (q11EdgeS002G015082F03LogY * q11EdgeS002G015082F03LogH0)) + ((2 : Rat) * ((q11EdgeS002G015082F03LogY * q11EdgeS002G015082F03LogP6) / ((1 : Rat) - (q11EdgeS002G015082F03LogY ^ 2))))) + ((q11EdgeS002G015082F03LogUp - q11EdgeS002G015082F03LogDown) / q11EdgeS002G015082F03LogDown)) + ((q11EdgeS002G015082F03LogK : Rat) * L2.hi))) = N3.frac (3901326092610) 1099511627776 := root129_rup_cert (3901326092610 : Int) hInt116 hBridge111 hInt117 hInt118
  have hBridge120 : q11EdgeS002G015082F03LogPositive.lo = N3.frac (60958220197) (17179869184) := rfl
  have hBridge121 : q11EdgeS002G015082F03LogPositive.hi = N3.frac (1950663046305) (549755813888) := rfl
  have hInt122 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt123 : (17179869184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (3901326092608 : Int) * 17179869184 = (60958220197 : Int) * 1099511627776 := rfl
  have hBridge125 : (rdn ((((2 : Rat) * (q11EdgeS002G015082F03LogY * q11EdgeS002G015082F03LogH0)) - ((2 : Rat) * ((q11EdgeS002G015082F03LogY * q11EdgeS002G015082F03LogP6) / ((1 : Rat) - (q11EdgeS002G015082F03LogY ^ 2))))) + ((q11EdgeS002G015082F03LogK : Rat) * L2.lo))) = q11EdgeS002G015082F03LogPositive.lo := by simpa only [hBridge115, hBridge120] using N3.eq hInt122 hInt123 hInt124
  have hInt126 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt127 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (3901326092610 : Int) * 549755813888 = (1950663046305 : Int) * 1099511627776 := rfl
  have hBridge129 : (rup (((((2 : Rat) * (q11EdgeS002G015082F03LogY * q11EdgeS002G015082F03LogH0)) + ((2 : Rat) * ((q11EdgeS002G015082F03LogY * q11EdgeS002G015082F03LogP6) / ((1 : Rat) - (q11EdgeS002G015082F03LogY ^ 2))))) + ((q11EdgeS002G015082F03LogUp - q11EdgeS002G015082F03LogDown) / q11EdgeS002G015082F03LogDown)) + ((q11EdgeS002G015082F03LogK : Rat) * L2.hi))) = q11EdgeS002G015082F03LogPositive.hi := by simpa only [hBridge119, hBridge121] using N3.eq hInt126 hInt127 hInt128
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge65, abs_of_nonneg hBridge16]
  exact ⟨hBridge125, hBridge129⟩
def q11EdgeS002G015082F03LogValue : QI := ⟨((60958220197 : Rat) / 17179869184), ((1950663046305 : Rat) / 549755813888)⟩
theorem q11EdgeS002G015082F03LogValue_exact : logI q11EdgeS002G015082F03LogArgument = q11EdgeS002G015082F03LogValue := by
  refine q11LogI082_exact q11EdgeS002G015082F03LogArgument q11EdgeS002G015082F03LogK q11EdgeS002G015082F03LogPositive q11EdgeS002G015082F03LogValue q11EdgeS002G015082F03LogK_exact q11EdgeS002G015082F03LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G015082F03LogArgument = N3.frac (878179716988511087702770999947114268807586041) (25269947671577546949142941369822426025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (25269947671577546949142941369822426025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 25269947671577546949142941369822426024999999 rfl
  have hInt7 : (0 : Int) * 25269947671577546949142941369822426025000000 < (878179716988511087702770999947114268807586041 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 878179716988511087702770999947114268807586040 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS002G015082F03LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS002G015082F03LogPositive.lo = N3.frac (60958220197) (17179869184) := rfl
  have hBridge10 : q11EdgeS002G015082F03LogPositive.hi = N3.frac (1950663046305) (549755813888) := rfl
  have hBridge11 : q11EdgeS002G015082F03LogValue.lo = N3.frac (60958220197) (17179869184) := rfl
  have hBridge12 : q11EdgeS002G015082F03LogValue.hi = N3.frac (1950663046305) (549755813888) := rfl
  have hInt13 : (17179869184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (17179869184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (60958220197 : Int) * 17179869184 = (60958220197 : Int) * 17179869184 := rfl
  have hBridge16 : q11EdgeS002G015082F03LogPositive.lo = q11EdgeS002G015082F03LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1950663046305 : Int) * 549755813888 = (1950663046305 : Int) * 549755813888 := rfl
  have hBridge20 : q11EdgeS002G015082F03LogPositive.hi = q11EdgeS002G015082F03LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS002G015082F03AtanMagnitude : Rat := ((29622184274340518469429 : Rat) / 840187958450000000000)
def q11EdgeS002G015082F03AtanReduced : Rat := ((840187958450000000000 : Rat) / 29622184274340518469429)
def q11EdgeS002G015082F03AtanRatio : Rat := ((840187958450000000000 : Rat) / 29622184274340518469429)
def q11EdgeS002G015082F03AtanDown : Rat := ((31185965939 : Rat) / 1099511627776)
def q11EdgeS002G015082F03AtanUp : Rat := ((7796491485 : Rat) / 274877906944)
def q11EdgeS002G015082F03AtanIndex : Nat := 0
theorem q11EdgeS002G015082F03AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS002G015082F03AtanArgument = q11EdgeS002G015082F03AtanMagnitude := by
  have hBridge1 : q11EdgeS002G015082F03AtanArgument = N3.frac (29622184274340518469429) (840187958450000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (840187958450000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 840187958449999999999 rfl
  have hInt5 : (0 : Int) * 840187958450000000000 ≤ (29622184274340518469429 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 29622184274340518469429 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS002G015082F03AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS002G015082F03AtanMagnitude = N3.frac (29622184274340518469429) (840187958450000000000) := rfl
  have hInt8 : (840187958450000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (840187958450000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (29622184274340518469429 : Int) * 840187958450000000000 = (29622184274340518469429 : Int) * 840187958450000000000 := rfl
  have hBridge11 : q11EdgeS002G015082F03AtanArgument = q11EdgeS002G015082F03AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS002G015082F03AtanReduced_exact : q11AtanPArg082 q11EdgeS002G015082F03AtanMagnitude = q11EdgeS002G015082F03AtanReduced := by
  have hBridge1 : q11EdgeS002G015082F03AtanMagnitude = N3.frac (29622184274340518469429) (840187958450000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (840187958450000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 840187958449999999999 rfl
  have hInt5 : (1 : Int) * 840187958450000000000 < (29622184274340518469429 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 28781996315890518469428 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS002G015082F03AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (840187958450000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (29622184274340518469429 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (29622184274340518469429 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 840187958450000000000 * (29622184274340518469429 : Int) = (840187958450000000000 : Int) * 1 * (29622184274340518469429 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS002G015082F03AtanMagnitude) = N3.frac (840187958450000000000) (29622184274340518469429) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS002G015082F03AtanReduced = N3.frac (840187958450000000000) (29622184274340518469429) := rfl
  have hInt14 : (29622184274340518469429 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (29622184274340518469429 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (840187958450000000000 : Int) * 29622184274340518469429 = (840187958450000000000 : Int) * 29622184274340518469429 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS002G015082F03AtanMagnitude) = q11EdgeS002G015082F03AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS002G015082F03AtanIndex_exact : atIdx q11EdgeS002G015082F03AtanReduced = q11EdgeS002G015082F03AtanIndex := by
  have hBridge1 : q11EdgeS002G015082F03AtanReduced = N3.frac (840187958450000000000) (29622184274340518469429) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (29622184274340518469429 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 29622184274340518469428 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (840187958450000000000 : Int) * 8 < (1 : Int) * 29622184274340518469429 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 22900680606740518469428 rfl
  have hBridge13 : q11EdgeS002G015082F03AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS002G015082F03AtanIndex]
theorem q11EdgeS002G015082F03AtanRatio_exact : (q11EdgeS002G015082F03AtanReduced - (q11EdgeS002G015082F03AtanIndex : Rat) / 4) / (1 + q11EdgeS002G015082F03AtanReduced * ((q11EdgeS002G015082F03AtanIndex : Rat) / 4)) = q11EdgeS002G015082F03AtanRatio := by
  have hBridge1 : q11EdgeS002G015082F03AtanReduced = N3.frac (840187958450000000000) (29622184274340518469429) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS002G015082F03AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS002G015082F03AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS002G015082F03AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS002G015082F03AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (29622184274340518469429 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (29622184274340518469429 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((840187958450000000000 : Int) * 1 - (0 : Int) * 29622184274340518469429) * (29622184274340518469429 : Int) = (840187958450000000000 : Int) * 29622184274340518469429 * 1 := rfl
  have hBridge16 : (q11EdgeS002G015082F03AtanReduced - ((q11EdgeS002G015082F03AtanIndex : Rat) / (4 : Rat))) = N3.frac (840187958450000000000) (29622184274340518469429) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (29622184274340518469429 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (840187958450000000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 29622184274340518469429 * 1 := rfl
  have hBridge22 : (q11EdgeS002G015082F03AtanReduced * ((q11EdgeS002G015082F03AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS002G015082F03AtanReduced * ((q11EdgeS002G015082F03AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (29622184274340518469429 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (29622184274340518469429 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (840187958450000000000 : Int) * 1 * (29622184274340518469429 : Int) = (840187958450000000000 : Int) * 29622184274340518469429 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS002G015082F03AtanReduced - ((q11EdgeS002G015082F03AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS002G015082F03AtanReduced * ((q11EdgeS002G015082F03AtanIndex : Rat) / (4 : Rat))))) = N3.frac (840187958450000000000) (29622184274340518469429) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS002G015082F03AtanRatio = N3.frac (840187958450000000000) (29622184274340518469429) := rfl
  have hInt35 : (29622184274340518469429 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (29622184274340518469429 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (840187958450000000000 : Int) * 29622184274340518469429 = (840187958450000000000 : Int) * 29622184274340518469429 := rfl
  have hBridge38 : ((q11EdgeS002G015082F03AtanReduced - ((q11EdgeS002G015082F03AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS002G015082F03AtanReduced * ((q11EdgeS002G015082F03AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS002G015082F03AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS002G015082F03AtanDown_exact : rdn q11EdgeS002G015082F03AtanRatio = q11EdgeS002G015082F03AtanDown := by
  have hBridge1 : q11EdgeS002G015082F03AtanRatio = N3.frac (840187958450000000000) (29622184274340518469429) := rfl
  have hInt2 : 0 < (29622184274340518469429 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (31185965939 : Int) * 29622184274340518469429 ≤ (840187958450000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 14788913231986793221169 rfl
  have hInt4 : (840187958450000000000 : Int) * 1099511627776 < ((31185965939 : Int)+1) * 29622184274340518469429 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 14833271042353725248259 rfl
  have hBridge5 : (rdn q11EdgeS002G015082F03AtanRatio) = N3.frac (31185965939) 1099511627776 := root129_rdn_cert (31185965939 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS002G015082F03AtanDown = N3.frac (31185965939) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (31185965939 : Int) * 1099511627776 = (31185965939 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS002G015082F03AtanRatio) = q11EdgeS002G015082F03AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS002G015082F03AtanUp_exact : rup q11EdgeS002G015082F03AtanRatio = q11EdgeS002G015082F03AtanUp := by
  have hBridge1 : q11EdgeS002G015082F03AtanRatio = N3.frac (840187958450000000000) (29622184274340518469429) := rfl
  have hInt2 : 0 < (29622184274340518469429 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((31185965940 : Int)-1) * 29622184274340518469429 < (840187958450000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 14788913231986793221168 rfl
  have hInt4 : (840187958450000000000 : Int) * 1099511627776 ≤ (31185965940 : Int) * 29622184274340518469429 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 14833271042353725248260 rfl
  have hBridge5 : (rup q11EdgeS002G015082F03AtanRatio) = N3.frac (31185965940) 1099511627776 := root129_rup_cert (31185965940 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS002G015082F03AtanUp = N3.frac (7796491485) (274877906944) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (31185965940 : Int) * 274877906944 = (7796491485 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS002G015082F03AtanRatio) = q11EdgeS002G015082F03AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS002G015082F03AtanH0 : Rat := ((8945097605273429868370517071912031297021671982100723680772711638413829857200625304248796126495861090251439353233467848793773 : Rat) / (3465 * 2 ^ 400))
def q11EdgeS002G015082F03AtanH1 : Rat := ((2465874878083985601901438661047684688784928309222114755292648522444155735733849834525568523979625627 : Rat) / (3465 * 2 ^ 320))
def q11EdgeS002G015082F03AtanH2 : Rat := ((1223721860588479997758279944808657889521143753723374157506039056638513337693 : Rat) / (3465 * 2 ^ 240))
def q11EdgeS002G015082F03AtanH3 : Rat := ((144598188297134522315395312669304051615224256125615 : Rat) / (693 * 2 ^ 160))
def q11EdgeS002G015082F03AtanH4 : Rat := ((13289430935516984708402447 : Rat) / (99 * 2 ^ 80))
def q11EdgeS002G015082F03AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS002G015082F03AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS002G015082F03AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS002G015082F03AtanP1 : Rat := ((972564471548468151721 : Rat) / (1 * 2 ^ 80))
def q11EdgeS002G015082F03AtanP2 : Rat := ((945881651318351116978581522634249875261841 : Rat) / (1 * 2 ^ 160))
def q11EdgeS002G015082F03AtanP3 : Rat := ((919930888361824567721916676989712226079377334827247734189778361 : Rat) / (1 * 2 ^ 240))
def q11EdgeS002G015082F03AtanP4 : Rat := ((894692098300730761352137078216266778931235656425084650055469932873664868108310709281 : Rat) / (1 * 2 ^ 320))
def q11EdgeS002G015082F03AtanP5 : Rat := ((870145747782440333342253487697344885568840203324469128045576592238573056492350884082446967709940630822601 : Rat) / (1 * 2 ^ 400))
def q11EdgeS002G015082F03AtanP6 : Rat := ((846272839362175735900194909257462137648243368056828790900446884633172389077168191300816764303272498416261342234983774303846321 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS002G015082F03AtanH6_exact : hsum (-q11EdgeS002G015082F03AtanDown ^ 2) 6 0 = q11EdgeS002G015082F03AtanH6 := by
  have hBridge1 : q11EdgeS002G015082F03AtanDown = N3.frac (31185965939) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (31185965939 : Int) * (31185965939 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (972564471548468151721 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G015082F03AtanDown * q11EdgeS002G015082F03AtanDown) = N3.frac (972564471548468151721) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G015082F03AtanDown ^ 2) = (q11EdgeS002G015082F03AtanDown * q11EdgeS002G015082F03AtanDown) := pow_two q11EdgeS002G015082F03AtanDown
  have hBridge8 : (q11EdgeS002G015082F03AtanDown ^ 2) = N3.frac (972564471548468151721) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G015082F03AtanDown ^ 2)) = N3.frac (-972564471548468151721) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (972564471548468151721) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G015082F03AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS002G015082F03AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS002G015082F03AtanH5_exact : hsum (-q11EdgeS002G015082F03AtanDown ^ 2) 5 1 = q11EdgeS002G015082F03AtanH5 := by
  have hBridge1 : q11EdgeS002G015082F03AtanDown = N3.frac (31185965939) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (31185965939 : Int) * (31185965939 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (972564471548468151721 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G015082F03AtanDown * q11EdgeS002G015082F03AtanDown) = N3.frac (972564471548468151721) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G015082F03AtanDown ^ 2) = (q11EdgeS002G015082F03AtanDown * q11EdgeS002G015082F03AtanDown) := pow_two q11EdgeS002G015082F03AtanDown
  have hBridge8 : (q11EdgeS002G015082F03AtanDown ^ 2) = N3.frac (972564471548468151721) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G015082F03AtanDown ^ 2)) = N3.frac (-972564471548468151721) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (972564471548468151721) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G015082F03AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G015082F03AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-972564471548468151721 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS002G015082F03AtanDown ^ 2)) * q11EdgeS002G015082F03AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS002G015082F03AtanDown ^ 2)) * q11EdgeS002G015082F03AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS002G015082F03AtanDown ^ 2)) * q11EdgeS002G015082F03AtanH6)) = q11EdgeS002G015082F03AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G015082F03AtanDown ^ 2) 5 0 q11EdgeS002G015082F03AtanH6 q11EdgeS002G015082F03AtanH5 q11EdgeS002G015082F03AtanH6_exact hBridge33
private theorem root158SharedFracBridge_509318c5c3c2d484 : q11EdgeS002G015082F03AtanH4 = N3.frac (13289430935516984708402447) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS002G015082F03AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G015082F03AtanH4_exact : hsum (-q11EdgeS002G015082F03AtanDown ^ 2) 4 2 = q11EdgeS002G015082F03AtanH4 := by
  have hBridge1 : q11EdgeS002G015082F03AtanDown = N3.frac (31185965939) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (31185965939 : Int) * (31185965939 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (972564471548468151721 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G015082F03AtanDown * q11EdgeS002G015082F03AtanDown) = N3.frac (972564471548468151721) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G015082F03AtanDown ^ 2) = (q11EdgeS002G015082F03AtanDown * q11EdgeS002G015082F03AtanDown) := pow_two q11EdgeS002G015082F03AtanDown
  have hBridge8 : (q11EdgeS002G015082F03AtanDown ^ 2) = N3.frac (972564471548468151721) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G015082F03AtanDown ^ 2)) = N3.frac (-972564471548468151721) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (972564471548468151721) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G015082F03AtanH4 = N3.frac (13289430935516984708402447) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_509318c5c3c2d484
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G015082F03AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-972564471548468151721 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-972564471548468151721 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS002G015082F03AtanDown ^ 2)) * q11EdgeS002G015082F03AtanH5) = N3.frac (-972564471548468151721) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-972564471548468151721 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13289430935516984708402447 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS002G015082F03AtanDown ^ 2)) * q11EdgeS002G015082F03AtanH5)) = N3.frac (13289430935516984708402447) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (13289430935516984708402447 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13289430935516984708402447 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS002G015082F03AtanDown ^ 2)) * q11EdgeS002G015082F03AtanH5)) = q11EdgeS002G015082F03AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G015082F03AtanDown ^ 2) 4 1 q11EdgeS002G015082F03AtanH5 q11EdgeS002G015082F03AtanH4 q11EdgeS002G015082F03AtanH5_exact hBridge33
private theorem root158SharedFracBridge_4581d05ba743cdf0 : q11EdgeS002G015082F03AtanH3 = N3.frac (144598188297134522315395312669304051615224256125615) (((693 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS002G015082F03AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G015082F03AtanH3_exact : hsum (-q11EdgeS002G015082F03AtanDown ^ 2) 3 3 = q11EdgeS002G015082F03AtanH3 := by
  have hBridge1 : q11EdgeS002G015082F03AtanDown = N3.frac (31185965939) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (31185965939 : Int) * (31185965939 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (972564471548468151721 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G015082F03AtanDown * q11EdgeS002G015082F03AtanDown) = N3.frac (972564471548468151721) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G015082F03AtanDown ^ 2) = (q11EdgeS002G015082F03AtanDown * q11EdgeS002G015082F03AtanDown) := pow_two q11EdgeS002G015082F03AtanDown
  have hBridge8 : (q11EdgeS002G015082F03AtanDown ^ 2) = N3.frac (972564471548468151721) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G015082F03AtanDown ^ 2)) = N3.frac (-972564471548468151721) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (972564471548468151721) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G015082F03AtanH3 = N3.frac (144598188297134522315395312669304051615224256125615) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_4581d05ba743cdf0
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G015082F03AtanH4 = N3.frac (13289430935516984708402447) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_509318c5c3c2d484
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-972564471548468151721 : Int) * (13289430935516984708402447 : Int) * (((99 * 2 ^ 160 : Nat) : Int) : Int) = (-12924828374980940967069395658281047244723661287 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G015082F03AtanDown ^ 2)) * q11EdgeS002G015082F03AtanH4) = N3.frac (-12924828374980940967069395658281047244723661287) (((99 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 160 : Nat) : Int) + (-12924828374980940967069395658281047244723661287 : Int) * 7) * (((693 * 2 ^ 160 : Nat) : Int) : Int) = (144598188297134522315395312669304051615224256125615 : Int) * 7 * ((99 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS002G015082F03AtanDown ^ 2)) * q11EdgeS002G015082F03AtanH4)) = N3.frac (144598188297134522315395312669304051615224256125615) (((693 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (144598188297134522315395312669304051615224256125615 : Int) * ((693 * 2 ^ 160 : Nat) : Int) = (144598188297134522315395312669304051615224256125615 : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS002G015082F03AtanDown ^ 2)) * q11EdgeS002G015082F03AtanH4)) = q11EdgeS002G015082F03AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G015082F03AtanDown ^ 2) 3 2 q11EdgeS002G015082F03AtanH4 q11EdgeS002G015082F03AtanH3 q11EdgeS002G015082F03AtanH4_exact hBridge33
private theorem root158SharedFracBridge_8c546e855dd85cdf : q11EdgeS002G015082F03AtanH2 = N3.frac (1223721860588479997758279944808657889521143753723374157506039056638513337693) (((3465 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS002G015082F03AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G015082F03AtanH2_exact : hsum (-q11EdgeS002G015082F03AtanDown ^ 2) 2 4 = q11EdgeS002G015082F03AtanH2 := by
  have hBridge1 : q11EdgeS002G015082F03AtanDown = N3.frac (31185965939) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (31185965939 : Int) * (31185965939 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (972564471548468151721 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G015082F03AtanDown * q11EdgeS002G015082F03AtanDown) = N3.frac (972564471548468151721) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G015082F03AtanDown ^ 2) = (q11EdgeS002G015082F03AtanDown * q11EdgeS002G015082F03AtanDown) := pow_two q11EdgeS002G015082F03AtanDown
  have hBridge8 : (q11EdgeS002G015082F03AtanDown ^ 2) = N3.frac (972564471548468151721) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G015082F03AtanDown ^ 2)) = N3.frac (-972564471548468151721) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (972564471548468151721) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G015082F03AtanH2 = N3.frac (1223721860588479997758279944808657889521143753723374157506039056638513337693) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_8c546e855dd85cdf
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G015082F03AtanH3 = N3.frac (144598188297134522315395312669304051615224256125615) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_4581d05ba743cdf0
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-972564471548468151721 : Int) * (144598188297134522315395312669304051615224256125615 : Int) * (((693 * 2 ^ 240 : Nat) : Int) : Int) = (-140631060588068528589044641236928389460517362285956094446808171454433415 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G015082F03AtanDown ^ 2)) * q11EdgeS002G015082F03AtanH3) = N3.frac (-140631060588068528589044641236928389460517362285956094446808171454433415) (((693 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 240 : Nat) : Int) + (-140631060588068528589044641236928389460517362285956094446808171454433415 : Int) * 5) * (((3465 * 2 ^ 240 : Nat) : Int) : Int) = (1223721860588479997758279944808657889521143753723374157506039056638513337693 : Int) * 5 * ((693 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS002G015082F03AtanDown ^ 2)) * q11EdgeS002G015082F03AtanH3)) = N3.frac (1223721860588479997758279944808657889521143753723374157506039056638513337693) (((3465 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (1223721860588479997758279944808657889521143753723374157506039056638513337693 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) = (1223721860588479997758279944808657889521143753723374157506039056638513337693 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS002G015082F03AtanDown ^ 2)) * q11EdgeS002G015082F03AtanH3)) = q11EdgeS002G015082F03AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G015082F03AtanDown ^ 2) 2 3 q11EdgeS002G015082F03AtanH3 q11EdgeS002G015082F03AtanH2 q11EdgeS002G015082F03AtanH3_exact hBridge33
private theorem root158SharedFracBridge_f1d2d7bb9c250690 : q11EdgeS002G015082F03AtanH1 = N3.frac (2465874878083985601901438661047684688784928309222114755292648522444155735733849834525568523979625627) (((3465 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS002G015082F03AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G015082F03AtanH1_exact : hsum (-q11EdgeS002G015082F03AtanDown ^ 2) 1 5 = q11EdgeS002G015082F03AtanH1 := by
  have hBridge1 : q11EdgeS002G015082F03AtanDown = N3.frac (31185965939) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (31185965939 : Int) * (31185965939 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (972564471548468151721 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G015082F03AtanDown * q11EdgeS002G015082F03AtanDown) = N3.frac (972564471548468151721) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G015082F03AtanDown ^ 2) = (q11EdgeS002G015082F03AtanDown * q11EdgeS002G015082F03AtanDown) := pow_two q11EdgeS002G015082F03AtanDown
  have hBridge8 : (q11EdgeS002G015082F03AtanDown ^ 2) = N3.frac (972564471548468151721) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G015082F03AtanDown ^ 2)) = N3.frac (-972564471548468151721) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (972564471548468151721) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G015082F03AtanH1 = N3.frac (2465874878083985601901438661047684688784928309222114755292648522444155735733849834525568523979625627) (((3465 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_f1d2d7bb9c250690
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G015082F03AtanH2 = N3.frac (1223721860588479997758279944808657889521143753723374157506039056638513337693) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_8c546e855dd85cdf
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-972564471548468151721 : Int) * (1223721860588479997758279944808657889521143753723374157506039056638513337693 : Int) * (((3465 * 2 ^ 320 : Nat) : Int) : Int) = (-1190148404665543264811409578148003581195414099819193996184534590508047542790000750952686432119653 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G015082F03AtanDown ^ 2)) * q11EdgeS002G015082F03AtanH2) = N3.frac (-1190148404665543264811409578148003581195414099819193996184534590508047542790000750952686432119653) (((3465 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) + (-1190148404665543264811409578148003581195414099819193996184534590508047542790000750952686432119653 : Int) * 3) * (((3465 * 2 ^ 320 : Nat) : Int) : Int) = (2465874878083985601901438661047684688784928309222114755292648522444155735733849834525568523979625627 : Int) * 3 * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS002G015082F03AtanDown ^ 2)) * q11EdgeS002G015082F03AtanH2)) = N3.frac (2465874878083985601901438661047684688784928309222114755292648522444155735733849834525568523979625627) (((3465 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (2465874878083985601901438661047684688784928309222114755292648522444155735733849834525568523979625627 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) = (2465874878083985601901438661047684688784928309222114755292648522444155735733849834525568523979625627 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS002G015082F03AtanDown ^ 2)) * q11EdgeS002G015082F03AtanH2)) = q11EdgeS002G015082F03AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G015082F03AtanDown ^ 2) 1 4 q11EdgeS002G015082F03AtanH2 q11EdgeS002G015082F03AtanH1 q11EdgeS002G015082F03AtanH2_exact hBridge33
private theorem root158SharedFracBridge_187cf2437652351d : q11EdgeS002G015082F03AtanH0 = N3.frac (8945097605273429868370517071912031297021671982100723680772711638413829857200625304248796126495861090251439353233467848793773) (((3465 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS002G015082F03AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G015082F03AtanH0_exact : hsum (-q11EdgeS002G015082F03AtanDown ^ 2) 0 6 = q11EdgeS002G015082F03AtanH0 := by
  have hBridge1 : q11EdgeS002G015082F03AtanDown = N3.frac (31185965939) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (31185965939 : Int) * (31185965939 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (972564471548468151721 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G015082F03AtanDown * q11EdgeS002G015082F03AtanDown) = N3.frac (972564471548468151721) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G015082F03AtanDown ^ 2) = (q11EdgeS002G015082F03AtanDown * q11EdgeS002G015082F03AtanDown) := pow_two q11EdgeS002G015082F03AtanDown
  have hBridge8 : (q11EdgeS002G015082F03AtanDown ^ 2) = N3.frac (972564471548468151721) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G015082F03AtanDown ^ 2)) = N3.frac (-972564471548468151721) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (972564471548468151721) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G015082F03AtanH0 = N3.frac (8945097605273429868370517071912031297021671982100723680772711638413829857200625304248796126495861090251439353233467848793773) (((3465 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_187cf2437652351d
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G015082F03AtanH1 = N3.frac (2465874878083985601901438661047684688784928309222114755292648522444155735733849834525568523979625627) (((3465 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_f1d2d7bb9c250690
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-972564471548468151721 : Int) * (2465874878083985601901438661047684688784928309222114755292648522444155735733849834525568523979625627 : Int) * (((3465 * 2 ^ 400 : Nat) : Int) : Int) = (-2398222297708394787242859078404847530758590052535791185523031999514153087729435142925022619816495673965137652102215754067 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G015082F03AtanDown ^ 2)) * q11EdgeS002G015082F03AtanH1) = N3.frac (-2398222297708394787242859078404847530758590052535791185523031999514153087729435142925022619816495673965137652102215754067) (((3465 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) + (-2398222297708394787242859078404847530758590052535791185523031999514153087729435142925022619816495673965137652102215754067 : Int) * 1) * (((3465 * 2 ^ 400 : Nat) : Int) : Int) = (8945097605273429868370517071912031297021671982100723680772711638413829857200625304248796126495861090251439353233467848793773 : Int) * 1 * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS002G015082F03AtanDown ^ 2)) * q11EdgeS002G015082F03AtanH1)) = N3.frac (8945097605273429868370517071912031297021671982100723680772711638413829857200625304248796126495861090251439353233467848793773) (((3465 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (8945097605273429868370517071912031297021671982100723680772711638413829857200625304248796126495861090251439353233467848793773 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) = (8945097605273429868370517071912031297021671982100723680772711638413829857200625304248796126495861090251439353233467848793773 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS002G015082F03AtanDown ^ 2)) * q11EdgeS002G015082F03AtanH1)) = q11EdgeS002G015082F03AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G015082F03AtanDown ^ 2) 0 5 q11EdgeS002G015082F03AtanH1 q11EdgeS002G015082F03AtanH0 q11EdgeS002G015082F03AtanH1_exact hBridge33
theorem q11EdgeS002G015082F03AtanP0_exact : (q11EdgeS002G015082F03AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS002G015082F03AtanP0 := by
  have hBridge1 : q11EdgeS002G015082F03AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS002G015082F03AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_fa1aa9ec306770a0 : q11EdgeS002G015082F03AtanP1 = N3.frac (972564471548468151721) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS002G015082F03AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G015082F03AtanP1_exact : (q11EdgeS002G015082F03AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS002G015082F03AtanP1 := by
  have hBridge1 : q11EdgeS002G015082F03AtanP1 = N3.frac (972564471548468151721) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_fa1aa9ec306770a0
  have hBridge2 : q11EdgeS002G015082F03AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS002G015082F03AtanDown = N3.frac (31185965939) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (31185965939 : Int) * (31185965939 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (972564471548468151721 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G015082F03AtanDown * q11EdgeS002G015082F03AtanDown) = N3.frac (972564471548468151721) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G015082F03AtanDown ^ 2) = (q11EdgeS002G015082F03AtanDown * q11EdgeS002G015082F03AtanDown) := pow_two q11EdgeS002G015082F03AtanDown
  have hBridge10 : (q11EdgeS002G015082F03AtanDown ^ 2) = N3.frac (972564471548468151721) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (972564471548468151721 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (972564471548468151721 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G015082F03AtanP0 * (q11EdgeS002G015082F03AtanDown ^ 2)) = N3.frac (972564471548468151721) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (972564471548468151721 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (972564471548468151721 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G015082F03AtanP0 * (q11EdgeS002G015082F03AtanDown ^ 2)) = q11EdgeS002G015082F03AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G015082F03AtanDown ^ 2) 0 q11EdgeS002G015082F03AtanP0 q11EdgeS002G015082F03AtanP1 q11EdgeS002G015082F03AtanP0_exact hBridge19
private theorem root158SharedFracBridge_ab7e0ed0cffc6dd9 : q11EdgeS002G015082F03AtanP2 = N3.frac (945881651318351116978581522634249875261841) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS002G015082F03AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G015082F03AtanP2_exact : (q11EdgeS002G015082F03AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS002G015082F03AtanP2 := by
  have hBridge1 : q11EdgeS002G015082F03AtanP2 = N3.frac (945881651318351116978581522634249875261841) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_ab7e0ed0cffc6dd9
  have hBridge2 : q11EdgeS002G015082F03AtanP1 = N3.frac (972564471548468151721) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_fa1aa9ec306770a0
  have hBridge3 : q11EdgeS002G015082F03AtanDown = N3.frac (31185965939) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (31185965939 : Int) * (31185965939 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (972564471548468151721 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G015082F03AtanDown * q11EdgeS002G015082F03AtanDown) = N3.frac (972564471548468151721) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G015082F03AtanDown ^ 2) = (q11EdgeS002G015082F03AtanDown * q11EdgeS002G015082F03AtanDown) := pow_two q11EdgeS002G015082F03AtanDown
  have hBridge10 : (q11EdgeS002G015082F03AtanDown ^ 2) = N3.frac (972564471548468151721) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (972564471548468151721 : Int) * (972564471548468151721 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (945881651318351116978581522634249875261841 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G015082F03AtanP1 * (q11EdgeS002G015082F03AtanDown ^ 2)) = N3.frac (945881651318351116978581522634249875261841) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (945881651318351116978581522634249875261841 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (945881651318351116978581522634249875261841 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G015082F03AtanP1 * (q11EdgeS002G015082F03AtanDown ^ 2)) = q11EdgeS002G015082F03AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G015082F03AtanDown ^ 2) 1 q11EdgeS002G015082F03AtanP1 q11EdgeS002G015082F03AtanP2 q11EdgeS002G015082F03AtanP1_exact hBridge19
private theorem root158SharedFracBridge_0b2a5abc8028dc0f : q11EdgeS002G015082F03AtanP3 = N3.frac (919930888361824567721916676989712226079377334827247734189778361) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS002G015082F03AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G015082F03AtanP3_exact : (q11EdgeS002G015082F03AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS002G015082F03AtanP3 := by
  have hBridge1 : q11EdgeS002G015082F03AtanP3 = N3.frac (919930888361824567721916676989712226079377334827247734189778361) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_0b2a5abc8028dc0f
  have hBridge2 : q11EdgeS002G015082F03AtanP2 = N3.frac (945881651318351116978581522634249875261841) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_ab7e0ed0cffc6dd9
  have hBridge3 : q11EdgeS002G015082F03AtanDown = N3.frac (31185965939) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (31185965939 : Int) * (31185965939 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (972564471548468151721 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G015082F03AtanDown * q11EdgeS002G015082F03AtanDown) = N3.frac (972564471548468151721) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G015082F03AtanDown ^ 2) = (q11EdgeS002G015082F03AtanDown * q11EdgeS002G015082F03AtanDown) := pow_two q11EdgeS002G015082F03AtanDown
  have hBridge10 : (q11EdgeS002G015082F03AtanDown ^ 2) = N3.frac (972564471548468151721) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (945881651318351116978581522634249875261841 : Int) * (972564471548468151721 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (919930888361824567721916676989712226079377334827247734189778361 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G015082F03AtanP2 * (q11EdgeS002G015082F03AtanDown ^ 2)) = N3.frac (919930888361824567721916676989712226079377334827247734189778361) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (919930888361824567721916676989712226079377334827247734189778361 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (919930888361824567721916676989712226079377334827247734189778361 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G015082F03AtanP2 * (q11EdgeS002G015082F03AtanDown ^ 2)) = q11EdgeS002G015082F03AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G015082F03AtanDown ^ 2) 2 q11EdgeS002G015082F03AtanP2 q11EdgeS002G015082F03AtanP3 q11EdgeS002G015082F03AtanP2_exact hBridge19
private theorem root158SharedFracBridge_f4f6f51ba1dfff61 : q11EdgeS002G015082F03AtanP4 = N3.frac (894692098300730761352137078216266778931235656425084650055469932873664868108310709281) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS002G015082F03AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G015082F03AtanP4_exact : (q11EdgeS002G015082F03AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS002G015082F03AtanP4 := by
  have hBridge1 : q11EdgeS002G015082F03AtanP4 = N3.frac (894692098300730761352137078216266778931235656425084650055469932873664868108310709281) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_f4f6f51ba1dfff61
  have hBridge2 : q11EdgeS002G015082F03AtanP3 = N3.frac (919930888361824567721916676989712226079377334827247734189778361) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_0b2a5abc8028dc0f
  have hBridge3 : q11EdgeS002G015082F03AtanDown = N3.frac (31185965939) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (31185965939 : Int) * (31185965939 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (972564471548468151721 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G015082F03AtanDown * q11EdgeS002G015082F03AtanDown) = N3.frac (972564471548468151721) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G015082F03AtanDown ^ 2) = (q11EdgeS002G015082F03AtanDown * q11EdgeS002G015082F03AtanDown) := pow_two q11EdgeS002G015082F03AtanDown
  have hBridge10 : (q11EdgeS002G015082F03AtanDown ^ 2) = N3.frac (972564471548468151721) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (919930888361824567721916676989712226079377334827247734189778361 : Int) * (972564471548468151721 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (894692098300730761352137078216266778931235656425084650055469932873664868108310709281 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G015082F03AtanP3 * (q11EdgeS002G015082F03AtanDown ^ 2)) = N3.frac (894692098300730761352137078216266778931235656425084650055469932873664868108310709281) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (894692098300730761352137078216266778931235656425084650055469932873664868108310709281 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (894692098300730761352137078216266778931235656425084650055469932873664868108310709281 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G015082F03AtanP3 * (q11EdgeS002G015082F03AtanDown ^ 2)) = q11EdgeS002G015082F03AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G015082F03AtanDown ^ 2) 3 q11EdgeS002G015082F03AtanP3 q11EdgeS002G015082F03AtanP4 q11EdgeS002G015082F03AtanP3_exact hBridge19
private theorem root158SharedFracBridge_aaf39f3c6223e095 : q11EdgeS002G015082F03AtanP5 = N3.frac (870145747782440333342253487697344885568840203324469128045576592238573056492350884082446967709940630822601) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS002G015082F03AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G015082F03AtanP5_exact : (q11EdgeS002G015082F03AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS002G015082F03AtanP5 := by
  have hBridge1 : q11EdgeS002G015082F03AtanP5 = N3.frac (870145747782440333342253487697344885568840203324469128045576592238573056492350884082446967709940630822601) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_aaf39f3c6223e095
  have hBridge2 : q11EdgeS002G015082F03AtanP4 = N3.frac (894692098300730761352137078216266778931235656425084650055469932873664868108310709281) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_f4f6f51ba1dfff61
  have hBridge3 : q11EdgeS002G015082F03AtanDown = N3.frac (31185965939) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (31185965939 : Int) * (31185965939 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (972564471548468151721 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G015082F03AtanDown * q11EdgeS002G015082F03AtanDown) = N3.frac (972564471548468151721) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G015082F03AtanDown ^ 2) = (q11EdgeS002G015082F03AtanDown * q11EdgeS002G015082F03AtanDown) := pow_two q11EdgeS002G015082F03AtanDown
  have hBridge10 : (q11EdgeS002G015082F03AtanDown ^ 2) = N3.frac (972564471548468151721) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (894692098300730761352137078216266778931235656425084650055469932873664868108310709281 : Int) * (972564471548468151721 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (870145747782440333342253487697344885568840203324469128045576592238573056492350884082446967709940630822601 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G015082F03AtanP4 * (q11EdgeS002G015082F03AtanDown ^ 2)) = N3.frac (870145747782440333342253487697344885568840203324469128045576592238573056492350884082446967709940630822601) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (870145747782440333342253487697344885568840203324469128045576592238573056492350884082446967709940630822601 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (870145747782440333342253487697344885568840203324469128045576592238573056492350884082446967709940630822601 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G015082F03AtanP4 * (q11EdgeS002G015082F03AtanDown ^ 2)) = q11EdgeS002G015082F03AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G015082F03AtanDown ^ 2) 4 q11EdgeS002G015082F03AtanP4 q11EdgeS002G015082F03AtanP5 q11EdgeS002G015082F03AtanP4_exact hBridge19
private theorem root158SharedFracBridge_1d12955c9247f14b : q11EdgeS002G015082F03AtanP6 = N3.frac (846272839362175735900194909257462137648243368056828790900446884633172389077168191300816764303272498416261342234983774303846321) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS002G015082F03AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G015082F03AtanP6_exact : (q11EdgeS002G015082F03AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS002G015082F03AtanP6 := by
  have hBridge1 : q11EdgeS002G015082F03AtanP6 = N3.frac (846272839362175735900194909257462137648243368056828790900446884633172389077168191300816764303272498416261342234983774303846321) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_1d12955c9247f14b
  have hBridge2 : q11EdgeS002G015082F03AtanP5 = N3.frac (870145747782440333342253487697344885568840203324469128045576592238573056492350884082446967709940630822601) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_aaf39f3c6223e095
  have hBridge3 : q11EdgeS002G015082F03AtanDown = N3.frac (31185965939) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (31185965939 : Int) * (31185965939 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (972564471548468151721 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G015082F03AtanDown * q11EdgeS002G015082F03AtanDown) = N3.frac (972564471548468151721) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G015082F03AtanDown ^ 2) = (q11EdgeS002G015082F03AtanDown * q11EdgeS002G015082F03AtanDown) := pow_two q11EdgeS002G015082F03AtanDown
  have hBridge10 : (q11EdgeS002G015082F03AtanDown ^ 2) = N3.frac (972564471548468151721) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (870145747782440333342253487697344885568840203324469128045576592238573056492350884082446967709940630822601 : Int) * (972564471548468151721 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (846272839362175735900194909257462137648243368056828790900446884633172389077168191300816764303272498416261342234983774303846321 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G015082F03AtanP5 * (q11EdgeS002G015082F03AtanDown ^ 2)) = N3.frac (846272839362175735900194909257462137648243368056828790900446884633172389077168191300816764303272498416261342234983774303846321) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (846272839362175735900194909257462137648243368056828790900446884633172389077168191300816764303272498416261342234983774303846321 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (846272839362175735900194909257462137648243368056828790900446884633172389077168191300816764303272498416261342234983774303846321 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G015082F03AtanP5 * (q11EdgeS002G015082F03AtanDown ^ 2)) = q11EdgeS002G015082F03AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G015082F03AtanDown ^ 2) 5 q11EdgeS002G015082F03AtanP5 q11EdgeS002G015082F03AtanP6 q11EdgeS002G015082F03AtanP5_exact hBridge19
def q11EdgeS002G015082F03AtanSeries : QI := ⟨((4384169025571373831966187842854036399551783088780339251533636658526463650683995509734283586669651714933117282602117943939303956212432962653074534668574243888101 : Rat) / (45045 * 2 ^ 520)), ((4384169025711992995598067136004726389491896328971686216213502397385976495725695295219877951110432355741029126904095735160453274143010415726773960067733555569691 : Rat) / (45045 * 2 ^ 520))⟩
def q11EdgeS002G015082F03AtanShifted : QI := ⟨((4384169025571373831966187842854036399551783088780339251533636658526463650683995509734283586669651714933117282602117943939303956212432962653074534668574243888101 : Rat) / (45045 * 2 ^ 520)), ((4384169025711992995598067136004726389491896328971686216213502397385976495725695295219877951110432355741029126904095735160453274143010415726773960067733555569691 : Rat) / (45045 * 2 ^ 520))⟩
def q11EdgeS002G015082F03AtanPositive : QI := ⟨((4548653207719992585999208228746817667660531484490263977192380714651960097407113683808085211773741501598051209794447943269396816714401817341026658782858808157583187712298343057 : Rat) / (859165191650390625 * 2 ^ 520)), ((4548653207722674683708958238658395813192538941153927848163290215185958602531341852329644475883947136344174782941954005630036962946952449649975267663336282412819498533086405999 : Rat) / (859165191650390625 * 2 ^ 520))⟩
def q11EdgeS002G015082F03AtanValue : QI := ⟨((423982804775 : Rat) / 274877906944), ((847965609551 : Rat) / 549755813888)⟩
private theorem root158SharedFracBridge_ba8b02689a1a41ac : q11EdgeS002G015082F03AtanSeries.lo = N3.frac (4384169025571373831966187842854036399551783088780339251533636658526463650683995509734283586669651714933117282602117943939303956212432962653074534668574243888101) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G015082F03AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_18434038f8bd4e9b : q11EdgeS002G015082F03AtanSeries.hi = N3.frac (4384169025711992995598067136004726389491896328971686216213502397385976495725695295219877951110432355741029126904095735160453274143010415726773960067733555569691) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G015082F03AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G015082F03AtanSeries_exact : atser q11EdgeS002G015082F03AtanRatio = q11EdgeS002G015082F03AtanSeries := by
  refine q11Atser082_exact q11EdgeS002G015082F03AtanRatio q11EdgeS002G015082F03AtanDown q11EdgeS002G015082F03AtanUp q11EdgeS002G015082F03AtanH0 q11EdgeS002G015082F03AtanP6 q11EdgeS002G015082F03AtanSeries
    q11EdgeS002G015082F03AtanDown_exact q11EdgeS002G015082F03AtanUp_exact q11EdgeS002G015082F03AtanH0_exact q11EdgeS002G015082F03AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G015082F03AtanDown = N3.frac (31185965939) (1099511627776) := rfl
  have hBridge5 : q11EdgeS002G015082F03AtanUp = N3.frac (7796491485) (274877906944) := rfl
  have hBridge6 : q11EdgeS002G015082F03AtanH0 = N3.frac (8945097605273429868370517071912031297021671982100723680772711638413829857200625304248796126495861090251439353233467848793773) (((3465 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_187cf2437652351d
  have hBridge7 : q11EdgeS002G015082F03AtanP6 = N3.frac (846272839362175735900194909257462137648243368056828790900446884633172389077168191300816764303272498416261342234983774303846321) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_1d12955c9247f14b
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt10 : (0 : Int) * 1099511627776 ≤ (31185965939 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 31185965939 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS002G015082F03AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt14 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt15 : (31185965939 : Int) * (8945097605273429868370517071912031297021671982100723680772711638413829857200625304248796126495861090251439353233467848793773 : Int) * (((3465 * 2 ^ 440 : Nat) : Int) : Int) = (278961509239087650656708198836466621633219854578623786375828494356242581913199934627804467982655059385056792615663117847334207013297847 : Int) * 1099511627776 * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS002G015082F03AtanDown * q11EdgeS002G015082F03AtanH0) = N3.frac (278961509239087650656708198836466621633219854578623786375828494356242581913199934627804467982655059385056792615663117847334207013297847) (((3465 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (31185965939 : Int) * (846272839362175735900194909257462137648243368056828790900446884633172389077168191300816764303272498416261342234983774303846321 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (26391835943449630984715737943564410006280247239402903289375889684048776635275822856481507714442047201844957662662626119657414803396460419 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS002G015082F03AtanDown * q11EdgeS002G015082F03AtanP6) = N3.frac (26391835943449630984715737943564410006280247239402903289375889684048776635275822856481507714442047201844957662662626119657414803396460419) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (26391835943449630984715737943564410006280247239402903289375889684048776635275822856481507714442047201844957662662626119657414803396460419 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (26391835943449630984715737943564410006280247239402903289375889684048776635275822856481507714442047201844957662662626119657414803396460419 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS002G015082F03AtanDown * q11EdgeS002G015082F03AtanP6) / (13 : Rat)) = N3.frac (26391835943449630984715737943564410006280247239402903289375889684048776635275822856481507714442047201844957662662626119657414803396460419) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt30 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : ((278961509239087650656708198836466621633219854578623786375828494356242581913199934627804467982655059385056792615663117847334207013297847 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (26391835943449630984715737943564410006280247239402903289375889684048776635275822856481507714442047201844957662662626119657414803396460419 : Int) * ((3465 * 2 ^ 440 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (4384169025571373831966187842854036399551783088780339251533636658526463650683995509734283586669651714933117282602117943939303956212432962653074534668574243888101 : Int) * ((3465 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS002G015082F03AtanDown * q11EdgeS002G015082F03AtanH0) - ((q11EdgeS002G015082F03AtanDown * q11EdgeS002G015082F03AtanP6) / (13 : Rat))) = N3.frac (4384169025571373831966187842854036399551783088780339251533636658526463650683995509734283586669651714933117282602117943939303956212432962653074534668574243888101) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt35 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt37 : ((278961509239087650656708198836466621633219854578623786375828494356242581913199934627804467982655059385056792615663117847334207013297847 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (26391835943449630984715737943564410006280247239402903289375889684048776635275822856481507714442047201844957662662626119657414803396460419 : Int) * ((3465 * 2 ^ 440 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (4384169025571373832149083265942142342275863152729240612877158771895525770479370425244741608752113167328534131063201331048089512814684961662300419256111714591771 : Int) * ((3465 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS002G015082F03AtanDown * q11EdgeS002G015082F03AtanH0) + ((q11EdgeS002G015082F03AtanDown * q11EdgeS002G015082F03AtanP6) / (13 : Rat))) = N3.frac (4384169025571373832149083265942142342275863152729240612877158771895525770479370425244741608752113167328534131063201331048089512814684961662300419256111714591771) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((7796491485 : Int) * 1099511627776 - (31185965939 : Int) * 274877906944) * (1099511627776 : Int) = (1 : Int) * 274877906944 * 1099511627776 := rfl
  have hBridge43 : (q11EdgeS002G015082F03AtanUp - q11EdgeS002G015082F03AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt47 : ((4384169025571373832149083265942142342275863152729240612877158771895525770479370425244741608752113167328534131063201331048089512814684961662300419256111714591771 : Int) * 1099511627776 + (1 : Int) * ((45045 * 2 ^ 520 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (4384169025711992995598067136004726389491896328971686216213502397385976495725695295219877951110432355741029126904095735160453274143010415726773960067733555569691 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS002G015082F03AtanDown * q11EdgeS002G015082F03AtanH0) + ((q11EdgeS002G015082F03AtanDown * q11EdgeS002G015082F03AtanP6) / (13 : Rat))) + (q11EdgeS002G015082F03AtanUp - q11EdgeS002G015082F03AtanDown)) = N3.frac (4384169025711992995598067136004726389491896328971686216213502397385976495725695295219877951110432355741029126904095735160453274143010415726773960067733555569691) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS002G015082F03AtanSeries.lo = N3.frac (4384169025571373831966187842854036399551783088780339251533636658526463650683995509734283586669651714933117282602117943939303956212432962653074534668574243888101) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_ba8b02689a1a41ac
  have hBridge52 : q11EdgeS002G015082F03AtanSeries.hi = N3.frac (4384169025711992995598067136004726389491896328971686216213502397385976495725695295219877951110432355741029126904095735160453274143010415726773960067733555569691) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_18434038f8bd4e9b
  have hInt53 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt54 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt55 : (4384169025571373831966187842854036399551783088780339251533636658526463650683995509734283586669651714933117282602117943939303956212432962653074534668574243888101 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (4384169025571373831966187842854036399551783088780339251533636658526463650683995509734283586669651714933117282602117943939303956212432962653074534668574243888101 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS002G015082F03AtanDown * q11EdgeS002G015082F03AtanH0) - ((q11EdgeS002G015082F03AtanDown * q11EdgeS002G015082F03AtanP6) / (13 : Rat))) = q11EdgeS002G015082F03AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt58 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt59 : (4384169025711992995598067136004726389491896328971686216213502397385976495725695295219877951110432355741029126904095735160453274143010415726773960067733555569691 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (4384169025711992995598067136004726389491896328971686216213502397385976495725695295219877951110432355741029126904095735160453274143010415726773960067733555569691 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS002G015082F03AtanDown * q11EdgeS002G015082F03AtanH0) + ((q11EdgeS002G015082F03AtanDown * q11EdgeS002G015082F03AtanP6) / (13 : Rat))) + (q11EdgeS002G015082F03AtanUp - q11EdgeS002G015082F03AtanDown)) = q11EdgeS002G015082F03AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_e9587f0a2af4b97b : q11EdgeS002G015082F03AtanShifted.lo = N3.frac (4384169025571373831966187842854036399551783088780339251533636658526463650683995509734283586669651714933117282602117943939303956212432962653074534668574243888101) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G015082F03AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_e614a69946b0347a : q11EdgeS002G015082F03AtanShifted.hi = N3.frac (4384169025711992995598067136004726389491896328971686216213502397385976495725695295219877951110432355741029126904095735160453274143010415726773960067733555569691) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G015082F03AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G015082F03AtanShifted_exact : atanS q11EdgeS002G015082F03AtanReduced = q11EdgeS002G015082F03AtanShifted := by
  refine q11AtanS082_exact q11EdgeS002G015082F03AtanReduced q11EdgeS002G015082F03AtanRatio q11EdgeS002G015082F03AtanIndex q11EdgeS002G015082F03AtanSeries q11EdgeS002G015082F03AtanShifted
    q11EdgeS002G015082F03AtanIndex_exact q11EdgeS002G015082F03AtanRatio_exact q11EdgeS002G015082F03AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G015082F03AtanSeries.lo = N3.frac (4384169025571373831966187842854036399551783088780339251533636658526463650683995509734283586669651714933117282602117943939303956212432962653074534668574243888101) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_ba8b02689a1a41ac
  have hBridge5 : q11EdgeS002G015082F03AtanSeries.hi = N3.frac (4384169025711992995598067136004726389491896328971686216213502397385976495725695295219877951110432355741029126904095735160453274143010415726773960067733555569691) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_18434038f8bd4e9b
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt8 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt9 : ((0 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) + (4384169025571373831966187842854036399551783088780339251533636658526463650683995509734283586669651714933117282602117943939303956212432962653074534668574243888101 : Int) * 1) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (4384169025571373831966187842854036399551783088780339251533636658526463650683995509734283586669651714933117282602117943939303956212432962653074534668574243888101 : Int) * 1 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS002G015082F03AtanSeries.lo) = N3.frac (4384169025571373831966187842854036399551783088780339251533636658526463650683995509734283586669651714933117282602117943939303956212432962653074534668574243888101) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt13 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt14 : ((0 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) + (4384169025711992995598067136004726389491896328971686216213502397385976495725695295219877951110432355741029126904095735160453274143010415726773960067733555569691 : Int) * 1) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (4384169025711992995598067136004726389491896328971686216213502397385976495725695295219877951110432355741029126904095735160453274143010415726773960067733555569691 : Int) * 1 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS002G015082F03AtanSeries.hi) = N3.frac (4384169025711992995598067136004726389491896328971686216213502397385976495725695295219877951110432355741029126904095735160453274143010415726773960067733555569691) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS002G015082F03AtanShifted.lo = N3.frac (4384169025571373831966187842854036399551783088780339251533636658526463650683995509734283586669651714933117282602117943939303956212432962653074534668574243888101) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_e9587f0a2af4b97b
  have hBridge17 : q11EdgeS002G015082F03AtanShifted.hi = N3.frac (4384169025711992995598067136004726389491896328971686216213502397385976495725695295219877951110432355741029126904095735160453274143010415726773960067733555569691) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_e614a69946b0347a
  have hInt18 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt19 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt20 : (4384169025571373831966187842854036399551783088780339251533636658526463650683995509734283586669651714933117282602117943939303956212432962653074534668574243888101 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (4384169025571373831966187842854036399551783088780339251533636658526463650683995509734283586669651714933117282602117943939303956212432962653074534668574243888101 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS002G015082F03AtanSeries.lo) = q11EdgeS002G015082F03AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt23 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt24 : (4384169025711992995598067136004726389491896328971686216213502397385976495725695295219877951110432355741029126904095735160453274143010415726773960067733555569691 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (4384169025711992995598067136004726389491896328971686216213502397385976495725695295219877951110432355741029126904095735160453274143010415726773960067733555569691 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS002G015082F03AtanSeries.hi) = q11EdgeS002G015082F03AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS002G015082F03AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_7ccc6ff85a0b65b4 : q11EdgeS002G015082F03AtanPositive.lo = N3.frac (4548653207719992585999208228746817667660531484490263977192380714651960097407113683808085211773741501598051209794447943269396816714401817341026658782858808157583187712298343057) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G015082F03AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_0c73b755225874fa : q11EdgeS002G015082F03AtanPositive.hi = N3.frac (4548653207722674683708958238658395813192538941153927848163290215185958602531341852329644475883947136344174782941954005630036962946952449649975267663336282412819498533086405999) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G015082F03AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G015082F03AtanPositive_exact : atanP q11EdgeS002G015082F03AtanMagnitude = q11EdgeS002G015082F03AtanPositive := by
  refine q11AtanP082_exact q11EdgeS002G015082F03AtanMagnitude q11EdgeS002G015082F03AtanReduced q11EdgeS002G015082F03AtanShifted q11EdgeS002G015082F03AtanPositive
    q11EdgeS002G015082F03AtanReduced_exact q11EdgeS002G015082F03AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G015082F03AtanMagnitude = N3.frac (29622184274340518469429) (840187958450000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (840187958450000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 840187958449999999999 rfl
  have hInt7 : (1 : Int) * 840187958450000000000 < (29622184274340518469429 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 28781996315890518469428 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS002G015082F03AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS002G015082F03AtanShifted.lo = N3.frac (4384169025571373831966187842854036399551783088780339251533636658526463650683995509734283586669651714933117282602117943939303956212432962653074534668574243888101) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_e9587f0a2af4b97b
  have hBridge24 : q11EdgeS002G015082F03AtanShifted.hi = N3.frac (4384169025711992995598067136004726389491896328971686216213502397385976495725695295219877951110432355741029126904095735160453274143010415726773960067733555569691) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_e614a69946b0347a
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt33 : ((157079632679489661923 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) - (4384169025711992995598067136004726389491896328971686216213502397385976495725695295219877951110432355741029126904095735160453274143010415726773960067733555569691 : Int) * 100000000000000000000) * (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) = (4548653207719992585999208228746817667660531484490263977192380714651960097407113683808085211773741501598051209794447943269396816714401817341026658782858808157583187712298343057 : Int) * 100000000000000000000 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS002G015082F03AtanShifted.hi) = N3.frac (4548653207719992585999208228746817667660531484490263977192380714651960097407113683808085211773741501598051209794447943269396816714401817341026658782858808157583187712298343057) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt42 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt43 : ((314159265358979323847 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) - (4384169025571373831966187842854036399551783088780339251533636658526463650683995509734283586669651714933117282602117943939303956212432962653074534668574243888101 : Int) * 200000000000000000000) * (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) = (4548653207722674683708958238658395813192538941153927848163290215185958602531341852329644475883947136344174782941954005630036962946952449649975267663336282412819498533086405999 : Int) * 200000000000000000000 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS002G015082F03AtanShifted.lo) = N3.frac (4548653207722674683708958238658395813192538941153927848163290215185958602531341852329644475883947136344174782941954005630036962946952449649975267663336282412819498533086405999) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS002G015082F03AtanPositive.lo = N3.frac (4548653207719992585999208228746817667660531484490263977192380714651960097407113683808085211773741501598051209794447943269396816714401817341026658782858808157583187712298343057) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_7ccc6ff85a0b65b4
  have hBridge46 : q11EdgeS002G015082F03AtanPositive.hi = N3.frac (4548653207722674683708958238658395813192538941153927848163290215185958602531341852329644475883947136344174782941954005630036962946952449649975267663336282412819498533086405999) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_0c73b755225874fa
  have hInt47 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt48 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt49 : (4548653207719992585999208228746817667660531484490263977192380714651960097407113683808085211773741501598051209794447943269396816714401817341026658782858808157583187712298343057 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) = (4548653207719992585999208228746817667660531484490263977192380714651960097407113683808085211773741501598051209794447943269396816714401817341026658782858808157583187712298343057 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS002G015082F03AtanShifted.hi) = q11EdgeS002G015082F03AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt52 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt53 : (4548653207722674683708958238658395813192538941153927848163290215185958602531341852329644475883947136344174782941954005630036962946952449649975267663336282412819498533086405999 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) = (4548653207722674683708958238658395813192538941153927848163290215185958602531341852329644475883947136344174782941954005630036962946952449649975267663336282412819498533086405999 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS002G015082F03AtanShifted.lo) = q11EdgeS002G015082F03AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS002G015082F03AtanValue_exact : atanI q11EdgeS002G015082F03AtanArgument = q11EdgeS002G015082F03AtanValue := by
  refine q11AtanI082_exact q11EdgeS002G015082F03AtanArgument q11EdgeS002G015082F03AtanMagnitude q11EdgeS002G015082F03AtanPositive q11EdgeS002G015082F03AtanValue
    q11EdgeS002G015082F03AtanMagnitude_exact q11EdgeS002G015082F03AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G015082F03AtanArgument = N3.frac (29622184274340518469429) (840187958450000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (840187958450000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 840187958449999999999 rfl
  have hInt7 : (0 : Int) * 840187958450000000000 ≤ (29622184274340518469429 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 29622184274340518469429 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS002G015082F03AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS002G015082F03AtanPositive.lo = N3.frac (4548653207719992585999208228746817667660531484490263977192380714651960097407113683808085211773741501598051209794447943269396816714401817341026658782858808157583187712298343057) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_7ccc6ff85a0b65b4
  have hBridge10 : q11EdgeS002G015082F03AtanPositive.hi = N3.frac (4548653207722674683708958238658395813192538941153927848163290215185958602531341852329644475883947136344174782941954005630036962946952449649975267663336282412819498533086405999) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_0c73b755225874fa
  have hInt11 : 0 < ((859165191650390625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt12 : (1695931219100 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) ≤ (4548653207719992585999208228746817667660531484490263977192380714651960097407113683808085211773741501598051209794447943269396816714401817341026658782858808157583187712298343057 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 1102512261402604696178230209429768501259243731339572923403883477333298300649109606218469891352682664758349835778216973458324747175303999642321003170704799680112748749737951232 rfl
  have hInt13 : (4548653207719992585999208228746817667660531484490263977192380714651960097407113683808085211773741501598051209794447943269396816714401817341026658782858808157583187712298343057 : Int) * 1099511627776 < ((1695931219100 : Int)+1) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 1846485337251029514516652388442215574972729087940624145441613716184508636531861700275868134823724390418883977952301894513879079246884150959422667334564038719887251250262048767 rfl
  have hBridge14 : (rdn q11EdgeS002G015082F03AtanPositive.lo) = N3.frac (1695931219100) 1099511627776 := root129_rdn_cert (1695931219100 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((859165191650390625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt16 : ((1695931219102 : Int)-1) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) < (4548653207722674683708958238658395813192538941153927848163290215185958602531341852329644475883947136344174782941954005630036962946952449649975267663336282412819498533086405999 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 1102512281450485469394768234482724610262111835405314329878223882906282030239008131189025578973910027040910403023310443012540487103258130345134079141445363385878453218101428223 rfl
  have hInt17 : (4548653207722674683708958238658395813192538941153927848163290215185958602531341852329644475883947136344174782941954005630036962946952449649975267663336282412819498533086405999 : Int) * 1099511627776 ≤ (1695931219102 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 1846485317203148741300114363389259465969860983874882738967273310611524906941963175305312447202497028136323410707208424959663339318930020256609591363823475014121546781898571776 rfl
  have hBridge18 : (rup q11EdgeS002G015082F03AtanPositive.hi) = N3.frac (1695931219102) 1099511627776 := root129_rup_cert (1695931219102 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS002G015082F03AtanValue.lo = N3.frac (423982804775) (274877906944) := rfl
  have hBridge20 : q11EdgeS002G015082F03AtanValue.hi = N3.frac (847965609551) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1695931219100 : Int) * 274877906944 = (423982804775 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS002G015082F03AtanPositive.lo) = q11EdgeS002G015082F03AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1695931219102 : Int) * 549755813888 = (847965609551 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS002G015082F03AtanPositive.hi) = q11EdgeS002G015082F03AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS002G015082F03 : EV := ⟨⟨((5299040573341 : Rat) / 1099511627776), ((1324760143337 : Rat) / 274877906944)⟩, ⟨((60958220197 : Rat) / 34359738368), ((1950663046305 : Rat) / 1099511627776)⟩, ⟨((423982804775 : Rat) / 274877906944), ((847965609551 : Rat) / 549755813888)⟩⟩
theorem q11EdgeS002G015082F03AtU_exact : edge q11EdgeS002G015082F03U q11EdgeS002G015082Y = q11EdgeS002G015082F03 := by
  refine q11Edge082_exact q11EdgeS002G015082F03U q11EdgeS002G015082Y q11EdgeS002G015082F03LogArgument q11EdgeS002G015082F03AtanArgument q11EdgeS002G015082F03LogValue q11EdgeS002G015082F03AtanValue q11EdgeS002G015082F03
    q11EdgeS002G015082F03LogArgument_exact q11EdgeS002G015082F03AtanArgument_exact q11EdgeS002G015082F03LogValue_exact q11EdgeS002G015082F03AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G015082F03U = N3.frac (29622184274340518469429) (5026922286208286605000) := rfl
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
  have hInt18 : (0 : Int) * 5026922286208286605000 ≤ (29622184274340518469429 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 29622184274340518469429 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS002G015082F03U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (1005384457241657321 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1005384457241657320 rfl
  have hInt22 : (0 : Int) * 1005384457241657321 ≤ (168037591690000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 168037591690000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS002G015082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS002G015082F03LogValue.lo = N3.frac (60958220197) (17179869184) := rfl
  have hBridge25 : q11EdgeS002G015082F03LogValue.hi = N3.frac (1950663046305) (549755813888) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (17179869184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (60958220197 : Int) * (34359738368 : Int) = (60958220197 : Int) * 2 * 17179869184 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G015082F03LogValue.lo) = N3.frac (60958220197) (34359738368) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (1950663046305 : Int) * (1099511627776 : Int) = (1950663046305 : Int) * 2 * 549755813888 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G015082F03LogValue.hi) = N3.frac (1950663046305) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS002G015082F03AtanValue.lo = N3.frac (423982804775) (274877906944) := rfl
  have hBridge37 : q11EdgeS002G015082F03AtanValue.hi = N3.frac (847965609551) (549755813888) := rfl
  have hInt38 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((60958220197 : Int) * 1 - (1 : Int) * 34359738368) * (34359738368 : Int) = (26598481829 : Int) * 34359738368 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G015082F03LogValue.lo) - (1 : Rat)) = N3.frac (26598481829) (34359738368) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (5026922286208286605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (172723734550385142501358960640000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (29622184274340518469429 : Int) * (26598481829 : Int) * (172723734550385142501358960640000 : Int) = (787905130156335831467546148505641 : Int) * 5026922286208286605000 * 34359738368 := rfl
  have hBridge47 : (q11EdgeS002G015082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G015082F03LogValue.lo) - (1 : Rat))) = N3.frac (787905130156335831467546148505641) (172723734550385142501358960640000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (1005384457241657321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (2159046681879814281266987008 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (168037591690000000 : Int) * (423982804775 : Int) * (2159046681879814281266987008 : Int) = (556601948690331502498046875 : Int) * 1005384457241657321 * 274877906944 := rfl
  have hBridge52 : (q11EdgeS002G015082Y * q11EdgeS002G015082F03AtanValue.lo) = N3.frac (556601948690331502498046875) (2159046681879814281266987008) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (172723734550385142501358960640000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2159046681879814281266987008 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (172723734550385142501358960640000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((787905130156335831467546148505641 : Int) * 2159046681879814281266987008 + (556601948690331502498046875 : Int) * 172723734550385142501358960640000) * (172723734550385142501358960640000 : Int) = (832433286051562351667389898505641 : Int) * 172723734550385142501358960640000 * 2159046681879814281266987008 := rfl
  have hBridge57 : ((q11EdgeS002G015082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G015082F03LogValue.lo) - (1 : Rat))) + (q11EdgeS002G015082Y * q11EdgeS002G015082F03AtanValue.lo)) = N3.frac (832433286051562351667389898505641) (172723734550385142501358960640000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((1950663046305 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (851151418529 : Int) * 1099511627776 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G015082F03LogValue.hi) - (1 : Rat)) = N3.frac (851151418529) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (5026922286208286605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (5527159505612324560043486740480000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (29622184274340518469429 : Int) * (851151418529 : Int) * (5527159505612324560043486740480000 : Int) = (25212964165032368791235817270649941 : Int) * 5026922286208286605000 * 1099511627776 := rfl
  have hBridge67 : (q11EdgeS002G015082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G015082F03LogValue.hi) - (1 : Rat))) = N3.frac (25212964165032368791235817270649941) (5527159505612324560043486740480000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (1005384457241657321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (4318093363759628562533974016 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (168037591690000000 : Int) * (847965609551 : Int) * (4318093363759628562533974016 : Int) = (1113203897381975798681171875 : Int) * 1005384457241657321 * 549755813888 := rfl
  have hBridge72 : (q11EdgeS002G015082Y * q11EdgeS002G015082F03AtanValue.hi) = N3.frac (1113203897381975798681171875) (4318093363759628562533974016) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (5527159505612324560043486740480000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (4318093363759628562533974016 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (5527159505612324560043486740480000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((25212964165032368791235817270649941 : Int) * 4318093363759628562533974016 + (1113203897381975798681171875 : Int) * 5527159505612324560043486740480000) * (5527159505612324560043486740480000 : Int) = (26637865153681297813547717270649941 : Int) * 5527159505612324560043486740480000 * 4318093363759628562533974016 := rfl
  have hBridge77 : ((q11EdgeS002G015082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G015082F03LogValue.hi) - (1 : Rat))) + (q11EdgeS002G015082Y * q11EdgeS002G015082F03AtanValue.hi)) = N3.frac (26637865153681297813547717270649941) (5527159505612324560043486740480000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (172723734550385142501358960640000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (5299040573341 : Int) * 172723734550385142501358960640000 ≤ (832433286051562351667389898505641 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6380777001241381763313530044416 rfl
  have hInt80 : (832433286051562351667389898505641 : Int) * 1099511627776 < ((5299040573341 : Int)+1) * 172723734550385142501358960640000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 166342957549143760738045430595583 rfl
  have hBridge81 : (rdn ((q11EdgeS002G015082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G015082F03LogValue.lo) - (1 : Rat))) + (q11EdgeS002G015082Y * q11EdgeS002G015082F03AtanValue.lo))) = N3.frac (5299040573341) 1099511627776 := root129_rdn_cert (5299040573341 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (5527159505612324560043486740480000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((5299040573348 : Int)-1) * 5527159505612324560043486740480000 < (26637865153681297813547717270649941 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1458756739792857175213184401801215 rfl
  have hInt84 : (26637865153681297813547717270649941 : Int) * 1099511627776 ≤ (5299040573348 : Int) * 5527159505612324560043486740480000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4068402765819467384830302338678784 rfl
  have hBridge85 : (rup ((q11EdgeS002G015082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G015082F03LogValue.hi) - (1 : Rat))) + (q11EdgeS002G015082Y * q11EdgeS002G015082F03AtanValue.hi))) = N3.frac (5299040573348) 1099511627776 := root129_rup_cert (5299040573348 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS002G015082F03.g.lo = N3.frac (5299040573341) (1099511627776) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (5299040573341 : Int) * 1099511627776 = (5299040573341 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS002G015082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G015082F03LogValue.lo) - (1 : Rat))) + (q11EdgeS002G015082Y * q11EdgeS002G015082F03AtanValue.lo))) = q11EdgeS002G015082F03.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS002G015082F03.g.hi = N3.frac (1324760143337) (274877906944) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (5299040573348 : Int) * 274877906944 = (1324760143337 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS002G015082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G015082F03LogValue.hi) - (1 : Rat))) + (q11EdgeS002G015082Y * q11EdgeS002G015082F03AtanValue.hi))) = q11EdgeS002G015082F03.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS002G015082F03.l.lo = N3.frac (60958220197) (34359738368) := rfl
  have hInt97 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (60958220197 : Int) * 34359738368 = (60958220197 : Int) * 34359738368 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G015082F03LogValue.lo) = q11EdgeS002G015082F03.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS002G015082F03.l.hi = N3.frac (1950663046305) (1099511627776) := rfl
  have hInt102 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1950663046305 : Int) * 1099511627776 = (1950663046305 : Int) * 1099511627776 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G015082F03LogValue.hi) = q11EdgeS002G015082F03.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS002G015082F03.a.lo = N3.frac (423982804775) (274877906944) := rfl
  have hInt107 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (423982804775 : Int) * 274877906944 = (423982804775 : Int) * 274877906944 := rfl
  have hBridge110 : q11EdgeS002G015082F03AtanValue.lo = q11EdgeS002G015082F03.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS002G015082F03.a.hi = N3.frac (847965609551) (549755813888) := rfl
  have hInt112 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (847965609551 : Int) * 549755813888 = (847965609551 : Int) * 549755813888 := rfl
  have hBridge115 : q11EdgeS002G015082F03AtanValue.hi = q11EdgeS002G015082F03.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS002G015082F03_exact : edge (q11EdgeS002G015082X + frequencyEdge 3) q11EdgeS002G015082Y = q11EdgeS002G015082F03 := by
  rw [q11EdgeS002G015082F03U_exact]
  exact q11EdgeS002G015082F03AtU_exact

end Li2Lean.P0.Q11Data
end
