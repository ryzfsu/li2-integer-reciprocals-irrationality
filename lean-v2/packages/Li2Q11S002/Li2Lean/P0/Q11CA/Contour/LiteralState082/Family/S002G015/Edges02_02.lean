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
def q11EdgeS002G015082P02U : Rat := ((9514495129507372049429 : Rat) / 5026922286208286605000)
def q11EdgeS002G015082P02LogArgument : Rat := ((91231533374943883353425861859223783619226041 : Rat) / 25269947671577546949142941369822426025000000)
def q11EdgeS002G015082P02AtanArgument : Rat := ((9514495129507372049429 : Rat) / 840187958450000000000)
theorem q11EdgeS002G015082P02U_exact : q11EdgeS002G015082X - pinnedEdge 2 = q11EdgeS002G015082P02U := by
  have hBridge1 : q11EdgeS002G015082X = N3.frac (12027956272611515351929) (5026922286208286605000) := rfl
  have hBridge2 : pinnedEdge 2 = N3.frac (16) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (5026922286208286605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (5026922286208286605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((12027956272611515351929 : Int) * 32 - (16 : Int) * 5026922286208286605000) * (5026922286208286605000 : Int) = (9514495129507372049429 : Int) * 5026922286208286605000 * 32 := rfl
  have hBridge7 : (q11EdgeS002G015082X - pinnedEdge 2) = N3.frac (9514495129507372049429) (5026922286208286605000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS002G015082P02U = N3.frac (9514495129507372049429) (5026922286208286605000) := rfl
  have hInt9 : (5026922286208286605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (5026922286208286605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (9514495129507372049429 : Int) * 5026922286208286605000 = (9514495129507372049429 : Int) * 5026922286208286605000 := rfl
  have hBridge12 : (q11EdgeS002G015082X - pinnedEdge 2) = q11EdgeS002G015082P02U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS002G015082P02LogArgument_exact : q11EdgeS002G015082P02U ^ 2 + q11EdgeS002G015082Y ^ 2 = q11EdgeS002G015082P02LogArgument := by
  have hBridge1 : q11EdgeS002G015082P02U = N3.frac (9514495129507372049429) (5026922286208286605000) := rfl
  have hInt2 : (5026922286208286605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (5026922286208286605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (25269947671577546949142941369822426025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (9514495129507372049429 : Int) * (9514495129507372049429 : Int) * (25269947671577546949142941369822426025000000 : Int) = (90525617569419504427023361859223783619226041 : Int) * 5026922286208286605000 * 5026922286208286605000 := rfl
  have hBridge6 : (q11EdgeS002G015082P02U * q11EdgeS002G015082P02U) = N3.frac (90525617569419504427023361859223783619226041) (25269947671577546949142941369822426025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G015082P02U ^ 2) = (q11EdgeS002G015082P02U * q11EdgeS002G015082P02U) := pow_two q11EdgeS002G015082P02U
  have hBridge8 : (q11EdgeS002G015082P02U ^ 2) = N3.frac (90525617569419504427023361859223783619226041) (25269947671577546949142941369822426025000000) := hBridge7.trans hBridge6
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
  have hInt20 : ((90525617569419504427023361859223783619226041 : Int) * 1010797906863101877965717654792897041 + (28236632220975157056100000000000000 : Int) * 25269947671577546949142941369822426025000000) * (25269947671577546949142941369822426025000000 : Int) = (91231533374943883353425861859223783619226041 : Int) * 25269947671577546949142941369822426025000000 * 1010797906863101877965717654792897041 := rfl
  have hBridge21 : ((q11EdgeS002G015082P02U ^ 2) + (q11EdgeS002G015082Y ^ 2)) = N3.frac (91231533374943883353425861859223783619226041) (25269947671577546949142941369822426025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS002G015082P02LogArgument = N3.frac (91231533374943883353425861859223783619226041) (25269947671577546949142941369822426025000000) := rfl
  have hInt23 : (25269947671577546949142941369822426025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (25269947671577546949142941369822426025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (91231533374943883353425861859223783619226041 : Int) * 25269947671577546949142941369822426025000000 = (91231533374943883353425861859223783619226041 : Int) * 25269947671577546949142941369822426025000000 := rfl
  have hBridge26 : ((q11EdgeS002G015082P02U ^ 2) + (q11EdgeS002G015082Y ^ 2)) = q11EdgeS002G015082P02LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS002G015082P02AtanArgument_exact : q11EdgeS002G015082P02U / q11EdgeS002G015082Y = q11EdgeS002G015082P02AtanArgument := by
  have hBridge1 : q11EdgeS002G015082P02U = N3.frac (9514495129507372049429) (5026922286208286605000) := rfl
  have hBridge2 : q11EdgeS002G015082Y = N3.frac (168037591690000000) (1005384457241657321) := rfl
  have hInt3 : (5026922286208286605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1005384457241657321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (840187958450000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (168037591690000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (9514495129507372049429 : Int) * 1005384457241657321 * (840187958450000000000 : Int) = (9514495129507372049429 : Int) * 5026922286208286605000 * (168037591690000000 : Int) := rfl
  have hBridge8 : (q11EdgeS002G015082P02U / q11EdgeS002G015082Y) = N3.frac (9514495129507372049429) (840187958450000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS002G015082P02AtanArgument = N3.frac (9514495129507372049429) (840187958450000000000) := rfl
  have hInt10 : (840187958450000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (840187958450000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (9514495129507372049429 : Int) * 840187958450000000000 = (9514495129507372049429 : Int) * 840187958450000000000 := rfl
  have hBridge13 : (q11EdgeS002G015082P02U / q11EdgeS002G015082Y) = q11EdgeS002G015082P02AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS002G015082P02LogK : Int := 2
def q11EdgeS002G015082P02LogDown : Rat := ((496192815025 : Rat) / 549755813888)
def q11EdgeS002G015082P02LogUp : Rat := ((992385630051 : Rat) / 1099511627776)
def q11EdgeS002G015082P02LogY : Rat := ((-53562998863 : Rat) / 1045948628913)
theorem q11EdgeS002G015082P02LogK_exact : logRed q11EdgeS002G015082P02LogArgument = q11EdgeS002G015082P02LogK := by
  have hBridge1 : q11EdgeS002G015082P02LogArgument = N3.frac (91231533374943883353425861859223783619226041) (25269947671577546949142941369822426025000000) := rfl
  have hInt2 : (25269947671577546949142941369822426025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (1788749682004927703359520724258842952151561 : Int) * 91231533374943883353425861859223783619226041 + (-6457883428733875401368081237837731294307782 : Int) * 25269947671577546949142941369822426025000000 = 1 := rfl
  have hBridge4 : q11EdgeS002G015082P02LogArgument.num = (91231533374943883353425861859223783619226041 : Int) ∧ q11EdgeS002G015082P02LogArgument.den = (25269947671577546949142941369822426025000000 : Nat) := N3.canonical hInt2 (1788749682004927703359520724258842952151561) (-6457883428733875401368081237837731294307782) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 146 ≤ 91231533374943883353425861859223783619226041 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (91231533374943883353425861859223783619226041 : Nat) < 2 ^ (146 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 91231533374943883353425861859223783619226041 = 146 := N3.log2 hInt5 hInt6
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
  have hInt21 : (91231533374943883353425861859223783619226041 : Int) * 1 * (101079790686310187796571765479289704100000000 : Int) = (91231533374943883353425861859223783619226041 : Int) * 25269947671577546949142941369822426025000000 * (4 : Int) := rfl
  have hBridge22 : (q11EdgeS002G015082P02LogArgument / pow2z (2 : Int)) = N3.frac (91231533374943883353425861859223783619226041) (101079790686310187796571765479289704100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt41 : (91231533374943883353425861859223783619226041 : Int) * 3 ≤ (4 : Int) * 101079790686310187796571765479289704100000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 130624562620409101126009476339487465542321877 rfl
  have hBridge42 : (q11EdgeS002G015082P02LogArgument / pow2z (2 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (101079790686310187796571765479289704100000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 101079790686310187796571765479289704099999999 rfl
  have hInt45 : (2 : Int) * 101079790686310187796571765479289704100000000 ≤ (91231533374943883353425861859223783619226041 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 71535018752211274467134054619091942657678123 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS002G015082P02LogArgument / pow2z (2 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (146 : Int) - 144 = 2 := rfl
  have he : (Nat.log2 q11EdgeS002G015082P02LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS002G015082P02LogArgument.den : Int) = 2 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 91231533374943883353425861859223783619226041 : Int) - (Nat.log2 25269947671577546949142941369822426025000000 : Int)) = 2
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS002G015082P02LogArgument (2) he hBridge42 hBridge46
theorem q11EdgeS002G015082P02LogDown_exact : rdn (q11EdgeS002G015082P02LogArgument / pow2z q11EdgeS002G015082P02LogK) = q11EdgeS002G015082P02LogDown := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS002G015082P02LogK = pow2z (2 : Int) := by simp only [q11EdgeS002G015082P02LogK]
  have hBridge8 : pow2z q11EdgeS002G015082P02LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G015082P02LogArgument = N3.frac (91231533374943883353425861859223783619226041) (25269947671577546949142941369822426025000000) := rfl
  have hInt10 : (25269947671577546949142941369822426025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (101079790686310187796571765479289704100000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (91231533374943883353425861859223783619226041 : Int) * 1 * (101079790686310187796571765479289704100000000 : Int) = (91231533374943883353425861859223783619226041 : Int) * 25269947671577546949142941369822426025000000 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS002G015082P02LogArgument / pow2z q11EdgeS002G015082P02LogK) = N3.frac (91231533374943883353425861859223783619226041) (101079790686310187796571765479289704100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (101079790686310187796571765479289704100000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (992385630050 : Int) * 101079790686310187796571765479289704100000000 ≤ (91231533374943883353425861859223783619226041 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 28962492345246163765102857272260704198114816 rfl
  have hInt18 : (91231533374943883353425861859223783619226041 : Int) * 1099511627776 < ((992385630050 : Int)+1) * 101079790686310187796571765479289704100000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 72117298341064024031468908207028999901885183 rfl
  have hBridge19 : (rdn (q11EdgeS002G015082P02LogArgument / pow2z q11EdgeS002G015082P02LogK)) = N3.frac (992385630050) 1099511627776 := root129_rdn_cert (992385630050 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS002G015082P02LogDown = N3.frac (496192815025) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (992385630050 : Int) * 549755813888 = (496192815025 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS002G015082P02LogArgument / pow2z q11EdgeS002G015082P02LogK)) = q11EdgeS002G015082P02LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS002G015082P02LogUp_exact : rup (q11EdgeS002G015082P02LogArgument / pow2z q11EdgeS002G015082P02LogK) = q11EdgeS002G015082P02LogUp := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS002G015082P02LogK = pow2z (2 : Int) := by simp only [q11EdgeS002G015082P02LogK]
  have hBridge8 : pow2z q11EdgeS002G015082P02LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G015082P02LogArgument = N3.frac (91231533374943883353425861859223783619226041) (25269947671577546949142941369822426025000000) := rfl
  have hInt10 : (25269947671577546949142941369822426025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (101079790686310187796571765479289704100000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (91231533374943883353425861859223783619226041 : Int) * 1 * (101079790686310187796571765479289704100000000 : Int) = (91231533374943883353425861859223783619226041 : Int) * 25269947671577546949142941369822426025000000 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS002G015082P02LogArgument / pow2z q11EdgeS002G015082P02LogK) = N3.frac (91231533374943883353425861859223783619226041) (101079790686310187796571765479289704100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (101079790686310187796571765479289704100000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((992385630051 : Int)-1) * 101079790686310187796571765479289704100000000 < (91231533374943883353425861859223783619226041 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 28962492345246163765102857272260704198114815 rfl
  have hInt18 : (91231533374943883353425861859223783619226041 : Int) * 1099511627776 ≤ (992385630051 : Int) * 101079790686310187796571765479289704100000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 72117298341064024031468908207028999901885184 rfl
  have hBridge19 : (rup (q11EdgeS002G015082P02LogArgument / pow2z q11EdgeS002G015082P02LogK)) = N3.frac (992385630051) 1099511627776 := root129_rup_cert (992385630051 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS002G015082P02LogUp = N3.frac (992385630051) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (992385630051 : Int) * 1099511627776 = (992385630051 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS002G015082P02LogArgument / pow2z q11EdgeS002G015082P02LogK)) = q11EdgeS002G015082P02LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS002G015082P02LogY_exact : logCoordinate q11EdgeS002G015082P02LogDown = q11EdgeS002G015082P02LogY := by
  have hBridge1 : q11EdgeS002G015082P02LogDown = N3.frac (496192815025) (549755813888) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((496192815025 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (-53562998863 : Int) * 549755813888 * 1 := rfl
  have hBridge7 : (q11EdgeS002G015082P02LogDown - (1 : Rat)) = N3.frac (-53562998863) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((496192815025 : Int) * 1 + (1 : Int) * 549755813888) * (549755813888 : Int) = (1045948628913 : Int) * 549755813888 * 1 := rfl
  have hBridge13 : (q11EdgeS002G015082P02LogDown + (1 : Rat)) = N3.frac (1045948628913) (549755813888) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1045948628913 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1045948628913 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-53562998863 : Int) * 549755813888 * (1045948628913 : Int) = (-53562998863 : Int) * 549755813888 * (1045948628913 : Int) := rfl
  have hBridge19 : ((q11EdgeS002G015082P02LogDown - (1 : Rat)) / (q11EdgeS002G015082P02LogDown + (1 : Rat))) = N3.frac (-53562998863) (1045948628913) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS002G015082P02LogDown = ((q11EdgeS002G015082P02LogDown - (1 : Rat)) / (q11EdgeS002G015082P02LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS002G015082P02LogDown = N3.frac (-53562998863) (1045948628913) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS002G015082P02LogY = N3.frac (-53562998863) (1045948628913) := rfl
  have hInt23 : (1045948628913 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1045948628913 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-53562998863 : Int) * 1045948628913 = (-53562998863 : Int) * 1045948628913 := rfl
  have hBridge26 : logCoordinate q11EdgeS002G015082P02LogDown = q11EdgeS002G015082P02LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS002G015082P02LogH0 : Rat := ((18299128696569515730004023264357703685896511492549675577765639004965680584848233092575959380764818365811315217371030439436 : Rat) / 18283121243446540427911621272083836053071002331284993879115409673649267235524573790234592608059619049434077544456543619905)
def q11EdgeS002G015082P02LogH1 : Rat := ((5579463880393655810097999234456082900139803567802650515358507461321586920846136368667342300246699 : Rat) / 16712046268201581595547811402477495038475874583765759330531543850708570349684988521992436932779745)
def q11EdgeS002G015082P02LogH2 : Rat := ((3060929510454204571615643788210736824699016533675346212289906651452195936 : Rat) / 15275974312680384910185763260312200526126369137526984426903460266243135105)
def q11EdgeS002G015082P02LogH3 : Rat := ((399767042016743037927624884954256875522983987607 : Rat) / 2792660904077102247053974446895837466609944064109)
def q11EdgeS002G015082P02LogH4 : Rat := ((40605773842422929389940 : Rat) / 364669511441661526520523)
def q11EdgeS002G015082P02LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS002G015082P02LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS002G015082P02LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS002G015082P02LogP1 : Rat := ((2868994847197739292769 : Rat) / 1094008534324984579561569)
def q11EdgeS002G015082P02LogP2 : Rat := ((8231131433247179433046471550590784295687361 : Rat) / 1196854673175900963023131905812501771404261741761)
def q11EdgeS002G015082P02LogP3 : Rat := ((23615073668593500378993690984431711621540263522787017540871992609 : Rat) / 1309369226801175849444493993741045759382260211788027236591725165677983009)
def q11EdgeS002G015082P02LogP4 : Rat := ((67751524671389766290940959531737283784763488295317550298714152046189911193063455144321 : Rat) / 1432461108702992708189812405926642431869360678608493656902703758632163172830141873313637451381121)
def q11EdgeS002G015082P02LogP5 : Rat := ((194378775172007746389785983192504661765603084938519049829123714756834682311991802213451874952664589366714849 : Rat) / 1567124678009703465249567537607185947406085914110142332495606543455651477330677753448679366405110204237206646667703738849)
def q11EdgeS002G015082P02LogP6 : Rat := ((557671704373098084568196107309030276950748365135180374637599560922301355239009105746060676099096778343832816352827094830150626881 : Rat) / 1714447772093909080395942002825830367605205538592699505838662102303805798121274373809688255839199701969559938061374502971102689195103930492694081)
theorem q11EdgeS002G015082P02LogH6_exact : hsum (q11EdgeS002G015082P02LogY ^ 2) 6 0 = q11EdgeS002G015082P02LogH6 := by
  have hBridge1 : q11EdgeS002G015082P02LogY = N3.frac (-53562998863) (1045948628913) := rfl
  have hInt2 : (1045948628913 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1045948628913 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1094008534324984579561569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-53562998863 : Int) * (-53562998863 : Int) * (1094008534324984579561569 : Int) = (2868994847197739292769 : Int) * 1045948628913 * 1045948628913 := rfl
  have hBridge6 : (q11EdgeS002G015082P02LogY * q11EdgeS002G015082P02LogY) = N3.frac (2868994847197739292769) (1094008534324984579561569) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G015082P02LogY ^ 2) = (q11EdgeS002G015082P02LogY * q11EdgeS002G015082P02LogY) := pow_two q11EdgeS002G015082P02LogY
  have hBridge8 : (q11EdgeS002G015082P02LogY ^ 2) = N3.frac (2868994847197739292769) (1094008534324984579561569) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G015082P02LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS002G015082P02LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS002G015082P02LogH5_exact : hsum (q11EdgeS002G015082P02LogY ^ 2) 5 1 = q11EdgeS002G015082P02LogH5 := by
  have hBridge1 : q11EdgeS002G015082P02LogY = N3.frac (-53562998863) (1045948628913) := rfl
  have hInt2 : (1045948628913 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1045948628913 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1094008534324984579561569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-53562998863 : Int) * (-53562998863 : Int) * (1094008534324984579561569 : Int) = (2868994847197739292769 : Int) * 1045948628913 * 1045948628913 := rfl
  have hBridge6 : (q11EdgeS002G015082P02LogY * q11EdgeS002G015082P02LogY) = N3.frac (2868994847197739292769) (1094008534324984579561569) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G015082P02LogY ^ 2) = (q11EdgeS002G015082P02LogY * q11EdgeS002G015082P02LogY) := pow_two q11EdgeS002G015082P02LogY
  have hBridge8 : (q11EdgeS002G015082P02LogY ^ 2) = N3.frac (2868994847197739292769) (1094008534324984579561569) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G015082P02LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G015082P02LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (1094008534324984579561569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (2868994847197739292769 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 1094008534324984579561569 * 1 := rfl
  have hBridge23 : ((q11EdgeS002G015082P02LogY ^ 2) * q11EdgeS002G015082P02LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS002G015082P02LogY ^ 2) * q11EdgeS002G015082P02LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS002G015082P02LogY ^ 2) * q11EdgeS002G015082P02LogH6)) = q11EdgeS002G015082P02LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G015082P02LogY ^ 2) 5 0 q11EdgeS002G015082P02LogH6 q11EdgeS002G015082P02LogH5 q11EdgeS002G015082P02LogH6_exact hBridge32
theorem q11EdgeS002G015082P02LogH4_exact : hsum (q11EdgeS002G015082P02LogY ^ 2) 4 2 = q11EdgeS002G015082P02LogH4 := by
  have hBridge1 : q11EdgeS002G015082P02LogY = N3.frac (-53562998863) (1045948628913) := rfl
  have hInt2 : (1045948628913 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1045948628913 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1094008534324984579561569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-53562998863 : Int) * (-53562998863 : Int) * (1094008534324984579561569 : Int) = (2868994847197739292769 : Int) * 1045948628913 * 1045948628913 := rfl
  have hBridge6 : (q11EdgeS002G015082P02LogY * q11EdgeS002G015082P02LogY) = N3.frac (2868994847197739292769) (1094008534324984579561569) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G015082P02LogY ^ 2) = (q11EdgeS002G015082P02LogY * q11EdgeS002G015082P02LogY) := pow_two q11EdgeS002G015082P02LogY
  have hBridge8 : (q11EdgeS002G015082P02LogY ^ 2) = N3.frac (2868994847197739292769) (1094008534324984579561569) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G015082P02LogH4 = N3.frac (40605773842422929389940) (364669511441661526520523) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G015082P02LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (1094008534324984579561569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1094008534324984579561569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (2868994847197739292769 : Int) * (1 : Int) * (1094008534324984579561569 : Int) = (260817713381612662979 : Int) * 1094008534324984579561569 * 11 := rfl
  have hBridge23 : ((q11EdgeS002G015082P02LogY ^ 2) * q11EdgeS002G015082P02LogH5) = N3.frac (260817713381612662979) (1094008534324984579561569) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1094008534324984579561569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (364669511441661526520523 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1094008534324984579561569 + (260817713381612662979 : Int) * 9) * (364669511441661526520523 : Int) = (40605773842422929389940 : Int) * 9 * 1094008534324984579561569 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS002G015082P02LogY ^ 2) * q11EdgeS002G015082P02LogH5)) = N3.frac (40605773842422929389940) (364669511441661526520523) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (364669511441661526520523 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (364669511441661526520523 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (40605773842422929389940 : Int) * 364669511441661526520523 = (40605773842422929389940 : Int) * 364669511441661526520523 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS002G015082P02LogY ^ 2) * q11EdgeS002G015082P02LogH5)) = q11EdgeS002G015082P02LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G015082P02LogY ^ 2) 4 1 q11EdgeS002G015082P02LogH5 q11EdgeS002G015082P02LogH4 q11EdgeS002G015082P02LogH5_exact hBridge32
theorem q11EdgeS002G015082P02LogH3_exact : hsum (q11EdgeS002G015082P02LogY ^ 2) 3 3 = q11EdgeS002G015082P02LogH3 := by
  have hBridge1 : q11EdgeS002G015082P02LogY = N3.frac (-53562998863) (1045948628913) := rfl
  have hInt2 : (1045948628913 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1045948628913 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1094008534324984579561569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-53562998863 : Int) * (-53562998863 : Int) * (1094008534324984579561569 : Int) = (2868994847197739292769 : Int) * 1045948628913 * 1045948628913 := rfl
  have hBridge6 : (q11EdgeS002G015082P02LogY * q11EdgeS002G015082P02LogY) = N3.frac (2868994847197739292769) (1094008534324984579561569) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G015082P02LogY ^ 2) = (q11EdgeS002G015082P02LogY * q11EdgeS002G015082P02LogY) := pow_two q11EdgeS002G015082P02LogY
  have hBridge8 : (q11EdgeS002G015082P02LogY ^ 2) = N3.frac (2868994847197739292769) (1094008534324984579561569) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G015082P02LogH3 = N3.frac (399767042016743037927624884954256875522983987607) (2792660904077102247053974446895837466609944064109) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G015082P02LogH4 = N3.frac (40605773842422929389940) (364669511441661526520523) := rfl
  have hInt19 : (1094008534324984579561569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (364669511441661526520523 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (398951557725300321007710635270833923801420580587 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (2868994847197739292769 : Int) * (40605773842422929389940 : Int) * (398951557725300321007710635270833923801420580587 : Int) = (116497755920388131416321383346135960223343860 : Int) * 1094008534324984579561569 * 364669511441661526520523 := rfl
  have hBridge23 : ((q11EdgeS002G015082P02LogY ^ 2) * q11EdgeS002G015082P02LogH4) = N3.frac (116497755920388131416321383346135960223343860) (398951557725300321007710635270833923801420580587) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (398951557725300321007710635270833923801420580587 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2792660904077102247053974446895837466609944064109 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 398951557725300321007710635270833923801420580587 + (116497755920388131416321383346135960223343860 : Int) * 7) * (2792660904077102247053974446895837466609944064109 : Int) = (399767042016743037927624884954256875522983987607 : Int) * 7 * 398951557725300321007710635270833923801420580587 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS002G015082P02LogY ^ 2) * q11EdgeS002G015082P02LogH4)) = N3.frac (399767042016743037927624884954256875522983987607) (2792660904077102247053974446895837466609944064109) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (2792660904077102247053974446895837466609944064109 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (2792660904077102247053974446895837466609944064109 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (399767042016743037927624884954256875522983987607 : Int) * 2792660904077102247053974446895837466609944064109 = (399767042016743037927624884954256875522983987607 : Int) * 2792660904077102247053974446895837466609944064109 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS002G015082P02LogY ^ 2) * q11EdgeS002G015082P02LogH4)) = q11EdgeS002G015082P02LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G015082P02LogY ^ 2) 3 2 q11EdgeS002G015082P02LogH4 q11EdgeS002G015082P02LogH3 q11EdgeS002G015082P02LogH4_exact hBridge32
theorem q11EdgeS002G015082P02LogH2_exact : hsum (q11EdgeS002G015082P02LogY ^ 2) 2 4 = q11EdgeS002G015082P02LogH2 := by
  have hBridge1 : q11EdgeS002G015082P02LogY = N3.frac (-53562998863) (1045948628913) := rfl
  have hInt2 : (1045948628913 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1045948628913 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1094008534324984579561569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-53562998863 : Int) * (-53562998863 : Int) * (1094008534324984579561569 : Int) = (2868994847197739292769 : Int) * 1045948628913 * 1045948628913 := rfl
  have hBridge6 : (q11EdgeS002G015082P02LogY * q11EdgeS002G015082P02LogY) = N3.frac (2868994847197739292769) (1094008534324984579561569) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G015082P02LogY ^ 2) = (q11EdgeS002G015082P02LogY * q11EdgeS002G015082P02LogY) := pow_two q11EdgeS002G015082P02LogY
  have hBridge8 : (q11EdgeS002G015082P02LogY ^ 2) = N3.frac (2868994847197739292769) (1094008534324984579561569) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G015082P02LogH2 = N3.frac (3060929510454204571615643788210736824699016533675346212289906651452195936) (15275974312680384910185763260312200526126369137526984426903460266243135105) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G015082P02LogH3 = N3.frac (399767042016743037927624884954256875522983987607) (2792660904077102247053974446895837466609944064109) := rfl
  have hInt19 : (1094008534324984579561569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (2792660904077102247053974446895837466609944064109 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (3055194862536076982037152652062440105225273827505396885380692053248627021 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (2868994847197739292769 : Int) * (399767042016743037927624884954256875522983987607 : Int) * (3055194862536076982037152652062440105225273827505396885380692053248627021 : Int) = (1146929583625517915698227229659343894748541233989865381842919640713783 : Int) * 1094008534324984579561569 * 2792660904077102247053974446895837466609944064109 := rfl
  have hBridge23 : ((q11EdgeS002G015082P02LogY ^ 2) * q11EdgeS002G015082P02LogH3) = N3.frac (1146929583625517915698227229659343894748541233989865381842919640713783) (3055194862536076982037152652062440105225273827505396885380692053248627021) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (3055194862536076982037152652062440105225273827505396885380692053248627021 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (15275974312680384910185763260312200526126369137526984426903460266243135105 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 3055194862536076982037152652062440105225273827505396885380692053248627021 + (1146929583625517915698227229659343894748541233989865381842919640713783 : Int) * 5) * (15275974312680384910185763260312200526126369137526984426903460266243135105 : Int) = (3060929510454204571615643788210736824699016533675346212289906651452195936 : Int) * 5 * 3055194862536076982037152652062440105225273827505396885380692053248627021 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS002G015082P02LogY ^ 2) * q11EdgeS002G015082P02LogH3)) = N3.frac (3060929510454204571615643788210736824699016533675346212289906651452195936) (15275974312680384910185763260312200526126369137526984426903460266243135105) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (15275974312680384910185763260312200526126369137526984426903460266243135105 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (15275974312680384910185763260312200526126369137526984426903460266243135105 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (3060929510454204571615643788210736824699016533675346212289906651452195936 : Int) * 15275974312680384910185763260312200526126369137526984426903460266243135105 = (3060929510454204571615643788210736824699016533675346212289906651452195936 : Int) * 15275974312680384910185763260312200526126369137526984426903460266243135105 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS002G015082P02LogY ^ 2) * q11EdgeS002G015082P02LogH3)) = q11EdgeS002G015082P02LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G015082P02LogY ^ 2) 2 3 q11EdgeS002G015082P02LogH3 q11EdgeS002G015082P02LogH2 q11EdgeS002G015082P02LogH3_exact hBridge32
theorem q11EdgeS002G015082P02LogH1_exact : hsum (q11EdgeS002G015082P02LogY ^ 2) 1 5 = q11EdgeS002G015082P02LogH1 := by
  have hBridge1 : q11EdgeS002G015082P02LogY = N3.frac (-53562998863) (1045948628913) := rfl
  have hInt2 : (1045948628913 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1045948628913 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1094008534324984579561569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-53562998863 : Int) * (-53562998863 : Int) * (1094008534324984579561569 : Int) = (2868994847197739292769 : Int) * 1045948628913 * 1045948628913 := rfl
  have hBridge6 : (q11EdgeS002G015082P02LogY * q11EdgeS002G015082P02LogY) = N3.frac (2868994847197739292769) (1094008534324984579561569) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G015082P02LogY ^ 2) = (q11EdgeS002G015082P02LogY * q11EdgeS002G015082P02LogY) := pow_two q11EdgeS002G015082P02LogY
  have hBridge8 : (q11EdgeS002G015082P02LogY ^ 2) = N3.frac (2868994847197739292769) (1094008534324984579561569) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G015082P02LogH1 = N3.frac (5579463880393655810097999234456082900139803567802650515358507461321586920846136368667342300246699) (16712046268201581595547811402477495038475874583765759330531543850708570349684988521992436932779745) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G015082P02LogH2 = N3.frac (3060929510454204571615643788210736824699016533675346212289906651452195936) (15275974312680384910185763260312200526126369137526984426903460266243135105) := rfl
  have hInt19 : (1094008534324984579561569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (15275974312680384910185763260312200526126369137526984426903460266243135105 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (16712046268201581595547811402477495038475874583765759330531543850708570349684988521992436932779745 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (2868994847197739292769 : Int) * (3060929510454204571615643788210736824699016533675346212289906651452195936 : Int) * (16712046268201581595547811402477495038475874583765759330531543850708570349684988521992436932779745 : Int) = (8781790993128611582062100296917887314512039880730738514659511085396804284473528003196655986784 : Int) * 1094008534324984579561569 * 15275974312680384910185763260312200526126369137526984426903460266243135105 := rfl
  have hBridge23 : ((q11EdgeS002G015082P02LogY ^ 2) * q11EdgeS002G015082P02LogH2) = N3.frac (8781790993128611582062100296917887314512039880730738514659511085396804284473528003196655986784) (16712046268201581595547811402477495038475874583765759330531543850708570349684988521992436932779745) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (16712046268201581595547811402477495038475874583765759330531543850708570349684988521992436932779745 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (16712046268201581595547811402477495038475874583765759330531543850708570349684988521992436932779745 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 16712046268201581595547811402477495038475874583765759330531543850708570349684988521992436932779745 + (8781790993128611582062100296917887314512039880730738514659511085396804284473528003196655986784 : Int) * 3) * (16712046268201581595547811402477495038475874583765759330531543850708570349684988521992436932779745 : Int) = (5579463880393655810097999234456082900139803567802650515358507461321586920846136368667342300246699 : Int) * 3 * 16712046268201581595547811402477495038475874583765759330531543850708570349684988521992436932779745 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS002G015082P02LogY ^ 2) * q11EdgeS002G015082P02LogH2)) = N3.frac (5579463880393655810097999234456082900139803567802650515358507461321586920846136368667342300246699) (16712046268201581595547811402477495038475874583765759330531543850708570349684988521992436932779745) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (16712046268201581595547811402477495038475874583765759330531543850708570349684988521992436932779745 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (16712046268201581595547811402477495038475874583765759330531543850708570349684988521992436932779745 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (5579463880393655810097999234456082900139803567802650515358507461321586920846136368667342300246699 : Int) * 16712046268201581595547811402477495038475874583765759330531543850708570349684988521992436932779745 = (5579463880393655810097999234456082900139803567802650515358507461321586920846136368667342300246699 : Int) * 16712046268201581595547811402477495038475874583765759330531543850708570349684988521992436932779745 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS002G015082P02LogY ^ 2) * q11EdgeS002G015082P02LogH2)) = q11EdgeS002G015082P02LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G015082P02LogY ^ 2) 1 4 q11EdgeS002G015082P02LogH2 q11EdgeS002G015082P02LogH1 q11EdgeS002G015082P02LogH2_exact hBridge32
theorem q11EdgeS002G015082P02LogH0_exact : hsum (q11EdgeS002G015082P02LogY ^ 2) 0 6 = q11EdgeS002G015082P02LogH0 := by
  have hBridge1 : q11EdgeS002G015082P02LogY = N3.frac (-53562998863) (1045948628913) := rfl
  have hInt2 : (1045948628913 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1045948628913 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1094008534324984579561569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-53562998863 : Int) * (-53562998863 : Int) * (1094008534324984579561569 : Int) = (2868994847197739292769 : Int) * 1045948628913 * 1045948628913 := rfl
  have hBridge6 : (q11EdgeS002G015082P02LogY * q11EdgeS002G015082P02LogY) = N3.frac (2868994847197739292769) (1094008534324984579561569) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G015082P02LogY ^ 2) = (q11EdgeS002G015082P02LogY * q11EdgeS002G015082P02LogY) := pow_two q11EdgeS002G015082P02LogY
  have hBridge8 : (q11EdgeS002G015082P02LogY ^ 2) = N3.frac (2868994847197739292769) (1094008534324984579561569) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G015082P02LogH0 = N3.frac (18299128696569515730004023264357703685896511492549675577765639004965680584848233092575959380764818365811315217371030439436) (18283121243446540427911621272083836053071002331284993879115409673649267235524573790234592608059619049434077544456543619905) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G015082P02LogH1 = N3.frac (5579463880393655810097999234456082900139803567802650515358507461321586920846136368667342300246699) (16712046268201581595547811402477495038475874583765759330531543850708570349684988521992436932779745) := rfl
  have hInt19 : (1094008534324984579561569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (16712046268201581595547811402477495038475874583765759330531543850708570349684988521992436932779745 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (18283121243446540427911621272083836053071002331284993879115409673649267235524573790234592608059619049434077544456543619905 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (2868994847197739292769 : Int) * (5579463880393655810097999234456082900139803567802650515358507461321586920846136368667342300246699 : Int) * (18283121243446540427911621272083836053071002331284993879115409673649267235524573790234592608059619049434077544456543619905 : Int) = (16007453122975302092401992273867632825509161264681698650229331316413349323659302341366772705199316377237672914486819531 : Int) * 1094008534324984579561569 * 16712046268201581595547811402477495038475874583765759330531543850708570349684988521992436932779745 := rfl
  have hBridge23 : ((q11EdgeS002G015082P02LogY ^ 2) * q11EdgeS002G015082P02LogH1) = N3.frac (16007453122975302092401992273867632825509161264681698650229331316413349323659302341366772705199316377237672914486819531) (18283121243446540427911621272083836053071002331284993879115409673649267235524573790234592608059619049434077544456543619905) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (18283121243446540427911621272083836053071002331284993879115409673649267235524573790234592608059619049434077544456543619905 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (18283121243446540427911621272083836053071002331284993879115409673649267235524573790234592608059619049434077544456543619905 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 18283121243446540427911621272083836053071002331284993879115409673649267235524573790234592608059619049434077544456543619905 + (16007453122975302092401992273867632825509161264681698650229331316413349323659302341366772705199316377237672914486819531 : Int) * 1) * (18283121243446540427911621272083836053071002331284993879115409673649267235524573790234592608059619049434077544456543619905 : Int) = (18299128696569515730004023264357703685896511492549675577765639004965680584848233092575959380764818365811315217371030439436 : Int) * 1 * 18283121243446540427911621272083836053071002331284993879115409673649267235524573790234592608059619049434077544456543619905 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS002G015082P02LogY ^ 2) * q11EdgeS002G015082P02LogH1)) = N3.frac (18299128696569515730004023264357703685896511492549675577765639004965680584848233092575959380764818365811315217371030439436) (18283121243446540427911621272083836053071002331284993879115409673649267235524573790234592608059619049434077544456543619905) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (18283121243446540427911621272083836053071002331284993879115409673649267235524573790234592608059619049434077544456543619905 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (18283121243446540427911621272083836053071002331284993879115409673649267235524573790234592608059619049434077544456543619905 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (18299128696569515730004023264357703685896511492549675577765639004965680584848233092575959380764818365811315217371030439436 : Int) * 18283121243446540427911621272083836053071002331284993879115409673649267235524573790234592608059619049434077544456543619905 = (18299128696569515730004023264357703685896511492549675577765639004965680584848233092575959380764818365811315217371030439436 : Int) * 18283121243446540427911621272083836053071002331284993879115409673649267235524573790234592608059619049434077544456543619905 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS002G015082P02LogY ^ 2) * q11EdgeS002G015082P02LogH1)) = q11EdgeS002G015082P02LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G015082P02LogY ^ 2) 0 5 q11EdgeS002G015082P02LogH1 q11EdgeS002G015082P02LogH0 q11EdgeS002G015082P02LogH1_exact hBridge32
theorem q11EdgeS002G015082P02LogP0_exact : (q11EdgeS002G015082P02LogY ^ 2) ^ (0 : Nat) = q11EdgeS002G015082P02LogP0 := by
  have hBridge1 : q11EdgeS002G015082P02LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS002G015082P02LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS002G015082P02LogP1_exact : (q11EdgeS002G015082P02LogY ^ 2) ^ (1 : Nat) = q11EdgeS002G015082P02LogP1 := by
  have hBridge1 : q11EdgeS002G015082P02LogP1 = N3.frac (2868994847197739292769) (1094008534324984579561569) := rfl
  have hBridge2 : q11EdgeS002G015082P02LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS002G015082P02LogY = N3.frac (-53562998863) (1045948628913) := rfl
  have hInt4 : (1045948628913 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1045948628913 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1094008534324984579561569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-53562998863 : Int) * (-53562998863 : Int) * (1094008534324984579561569 : Int) = (2868994847197739292769 : Int) * 1045948628913 * 1045948628913 := rfl
  have hBridge8 : (q11EdgeS002G015082P02LogY * q11EdgeS002G015082P02LogY) = N3.frac (2868994847197739292769) (1094008534324984579561569) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G015082P02LogY ^ 2) = (q11EdgeS002G015082P02LogY * q11EdgeS002G015082P02LogY) := pow_two q11EdgeS002G015082P02LogY
  have hBridge10 : (q11EdgeS002G015082P02LogY ^ 2) = N3.frac (2868994847197739292769) (1094008534324984579561569) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1094008534324984579561569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1094008534324984579561569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (2868994847197739292769 : Int) * (1094008534324984579561569 : Int) = (2868994847197739292769 : Int) * 1 * 1094008534324984579561569 := rfl
  have hBridge15 : (q11EdgeS002G015082P02LogP0 * (q11EdgeS002G015082P02LogY ^ 2)) = N3.frac (2868994847197739292769) (1094008534324984579561569) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1094008534324984579561569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1094008534324984579561569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (2868994847197739292769 : Int) * 1094008534324984579561569 = (2868994847197739292769 : Int) * 1094008534324984579561569 := rfl
  have hBridge19 : (q11EdgeS002G015082P02LogP0 * (q11EdgeS002G015082P02LogY ^ 2)) = q11EdgeS002G015082P02LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G015082P02LogY ^ 2) 0 q11EdgeS002G015082P02LogP0 q11EdgeS002G015082P02LogP1 q11EdgeS002G015082P02LogP0_exact hBridge19
theorem q11EdgeS002G015082P02LogP2_exact : (q11EdgeS002G015082P02LogY ^ 2) ^ (2 : Nat) = q11EdgeS002G015082P02LogP2 := by
  have hBridge1 : q11EdgeS002G015082P02LogP2 = N3.frac (8231131433247179433046471550590784295687361) (1196854673175900963023131905812501771404261741761) := rfl
  have hBridge2 : q11EdgeS002G015082P02LogP1 = N3.frac (2868994847197739292769) (1094008534324984579561569) := rfl
  have hBridge3 : q11EdgeS002G015082P02LogY = N3.frac (-53562998863) (1045948628913) := rfl
  have hInt4 : (1045948628913 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1045948628913 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1094008534324984579561569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-53562998863 : Int) * (-53562998863 : Int) * (1094008534324984579561569 : Int) = (2868994847197739292769 : Int) * 1045948628913 * 1045948628913 := rfl
  have hBridge8 : (q11EdgeS002G015082P02LogY * q11EdgeS002G015082P02LogY) = N3.frac (2868994847197739292769) (1094008534324984579561569) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G015082P02LogY ^ 2) = (q11EdgeS002G015082P02LogY * q11EdgeS002G015082P02LogY) := pow_two q11EdgeS002G015082P02LogY
  have hBridge10 : (q11EdgeS002G015082P02LogY ^ 2) = N3.frac (2868994847197739292769) (1094008534324984579561569) := hBridge9.trans hBridge8
  have hInt11 : (1094008534324984579561569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1094008534324984579561569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1196854673175900963023131905812501771404261741761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (2868994847197739292769 : Int) * (2868994847197739292769 : Int) * (1196854673175900963023131905812501771404261741761 : Int) = (8231131433247179433046471550590784295687361 : Int) * 1094008534324984579561569 * 1094008534324984579561569 := rfl
  have hBridge15 : (q11EdgeS002G015082P02LogP1 * (q11EdgeS002G015082P02LogY ^ 2)) = N3.frac (8231131433247179433046471550590784295687361) (1196854673175900963023131905812501771404261741761) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1196854673175900963023131905812501771404261741761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1196854673175900963023131905812501771404261741761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (8231131433247179433046471550590784295687361 : Int) * 1196854673175900963023131905812501771404261741761 = (8231131433247179433046471550590784295687361 : Int) * 1196854673175900963023131905812501771404261741761 := rfl
  have hBridge19 : (q11EdgeS002G015082P02LogP1 * (q11EdgeS002G015082P02LogY ^ 2)) = q11EdgeS002G015082P02LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G015082P02LogY ^ 2) 1 q11EdgeS002G015082P02LogP1 q11EdgeS002G015082P02LogP2 q11EdgeS002G015082P02LogP1_exact hBridge19
theorem q11EdgeS002G015082P02LogP3_exact : (q11EdgeS002G015082P02LogY ^ 2) ^ (3 : Nat) = q11EdgeS002G015082P02LogP3 := by
  have hBridge1 : q11EdgeS002G015082P02LogP3 = N3.frac (23615073668593500378993690984431711621540263522787017540871992609) (1309369226801175849444493993741045759382260211788027236591725165677983009) := rfl
  have hBridge2 : q11EdgeS002G015082P02LogP2 = N3.frac (8231131433247179433046471550590784295687361) (1196854673175900963023131905812501771404261741761) := rfl
  have hBridge3 : q11EdgeS002G015082P02LogY = N3.frac (-53562998863) (1045948628913) := rfl
  have hInt4 : (1045948628913 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1045948628913 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1094008534324984579561569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-53562998863 : Int) * (-53562998863 : Int) * (1094008534324984579561569 : Int) = (2868994847197739292769 : Int) * 1045948628913 * 1045948628913 := rfl
  have hBridge8 : (q11EdgeS002G015082P02LogY * q11EdgeS002G015082P02LogY) = N3.frac (2868994847197739292769) (1094008534324984579561569) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G015082P02LogY ^ 2) = (q11EdgeS002G015082P02LogY * q11EdgeS002G015082P02LogY) := pow_two q11EdgeS002G015082P02LogY
  have hBridge10 : (q11EdgeS002G015082P02LogY ^ 2) = N3.frac (2868994847197739292769) (1094008534324984579561569) := hBridge9.trans hBridge8
  have hInt11 : (1196854673175900963023131905812501771404261741761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1094008534324984579561569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1309369226801175849444493993741045759382260211788027236591725165677983009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (8231131433247179433046471550590784295687361 : Int) * (2868994847197739292769 : Int) * (1309369226801175849444493993741045759382260211788027236591725165677983009 : Int) = (23615073668593500378993690984431711621540263522787017540871992609 : Int) * 1196854673175900963023131905812501771404261741761 * 1094008534324984579561569 := rfl
  have hBridge15 : (q11EdgeS002G015082P02LogP2 * (q11EdgeS002G015082P02LogY ^ 2)) = N3.frac (23615073668593500378993690984431711621540263522787017540871992609) (1309369226801175849444493993741045759382260211788027236591725165677983009) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1309369226801175849444493993741045759382260211788027236591725165677983009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1309369226801175849444493993741045759382260211788027236591725165677983009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (23615073668593500378993690984431711621540263522787017540871992609 : Int) * 1309369226801175849444493993741045759382260211788027236591725165677983009 = (23615073668593500378993690984431711621540263522787017540871992609 : Int) * 1309369226801175849444493993741045759382260211788027236591725165677983009 := rfl
  have hBridge19 : (q11EdgeS002G015082P02LogP2 * (q11EdgeS002G015082P02LogY ^ 2)) = q11EdgeS002G015082P02LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G015082P02LogY ^ 2) 2 q11EdgeS002G015082P02LogP2 q11EdgeS002G015082P02LogP3 q11EdgeS002G015082P02LogP2_exact hBridge19
theorem q11EdgeS002G015082P02LogP4_exact : (q11EdgeS002G015082P02LogY ^ 2) ^ (4 : Nat) = q11EdgeS002G015082P02LogP4 := by
  have hBridge1 : q11EdgeS002G015082P02LogP4 = N3.frac (67751524671389766290940959531737283784763488295317550298714152046189911193063455144321) (1432461108702992708189812405926642431869360678608493656902703758632163172830141873313637451381121) := rfl
  have hBridge2 : q11EdgeS002G015082P02LogP3 = N3.frac (23615073668593500378993690984431711621540263522787017540871992609) (1309369226801175849444493993741045759382260211788027236591725165677983009) := rfl
  have hBridge3 : q11EdgeS002G015082P02LogY = N3.frac (-53562998863) (1045948628913) := rfl
  have hInt4 : (1045948628913 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1045948628913 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1094008534324984579561569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-53562998863 : Int) * (-53562998863 : Int) * (1094008534324984579561569 : Int) = (2868994847197739292769 : Int) * 1045948628913 * 1045948628913 := rfl
  have hBridge8 : (q11EdgeS002G015082P02LogY * q11EdgeS002G015082P02LogY) = N3.frac (2868994847197739292769) (1094008534324984579561569) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G015082P02LogY ^ 2) = (q11EdgeS002G015082P02LogY * q11EdgeS002G015082P02LogY) := pow_two q11EdgeS002G015082P02LogY
  have hBridge10 : (q11EdgeS002G015082P02LogY ^ 2) = N3.frac (2868994847197739292769) (1094008534324984579561569) := hBridge9.trans hBridge8
  have hInt11 : (1309369226801175849444493993741045759382260211788027236591725165677983009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1094008534324984579561569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1432461108702992708189812405926642431869360678608493656902703758632163172830141873313637451381121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (23615073668593500378993690984431711621540263522787017540871992609 : Int) * (2868994847197739292769 : Int) * (1432461108702992708189812405926642431869360678608493656902703758632163172830141873313637451381121 : Int) = (67751524671389766290940959531737283784763488295317550298714152046189911193063455144321 : Int) * 1309369226801175849444493993741045759382260211788027236591725165677983009 * 1094008534324984579561569 := rfl
  have hBridge15 : (q11EdgeS002G015082P02LogP3 * (q11EdgeS002G015082P02LogY ^ 2)) = N3.frac (67751524671389766290940959531737283784763488295317550298714152046189911193063455144321) (1432461108702992708189812405926642431869360678608493656902703758632163172830141873313637451381121) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1432461108702992708189812405926642431869360678608493656902703758632163172830141873313637451381121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1432461108702992708189812405926642431869360678608493656902703758632163172830141873313637451381121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (67751524671389766290940959531737283784763488295317550298714152046189911193063455144321 : Int) * 1432461108702992708189812405926642431869360678608493656902703758632163172830141873313637451381121 = (67751524671389766290940959531737283784763488295317550298714152046189911193063455144321 : Int) * 1432461108702992708189812405926642431869360678608493656902703758632163172830141873313637451381121 := rfl
  have hBridge19 : (q11EdgeS002G015082P02LogP3 * (q11EdgeS002G015082P02LogY ^ 2)) = q11EdgeS002G015082P02LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G015082P02LogY ^ 2) 3 q11EdgeS002G015082P02LogP3 q11EdgeS002G015082P02LogP4 q11EdgeS002G015082P02LogP3_exact hBridge19
theorem q11EdgeS002G015082P02LogP5_exact : (q11EdgeS002G015082P02LogY ^ 2) ^ (5 : Nat) = q11EdgeS002G015082P02LogP5 := by
  have hBridge1 : q11EdgeS002G015082P02LogP5 = N3.frac (194378775172007746389785983192504661765603084938519049829123714756834682311991802213451874952664589366714849) (1567124678009703465249567537607185947406085914110142332495606543455651477330677753448679366405110204237206646667703738849) := rfl
  have hBridge2 : q11EdgeS002G015082P02LogP4 = N3.frac (67751524671389766290940959531737283784763488295317550298714152046189911193063455144321) (1432461108702992708189812405926642431869360678608493656902703758632163172830141873313637451381121) := rfl
  have hBridge3 : q11EdgeS002G015082P02LogY = N3.frac (-53562998863) (1045948628913) := rfl
  have hInt4 : (1045948628913 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1045948628913 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1094008534324984579561569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-53562998863 : Int) * (-53562998863 : Int) * (1094008534324984579561569 : Int) = (2868994847197739292769 : Int) * 1045948628913 * 1045948628913 := rfl
  have hBridge8 : (q11EdgeS002G015082P02LogY * q11EdgeS002G015082P02LogY) = N3.frac (2868994847197739292769) (1094008534324984579561569) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G015082P02LogY ^ 2) = (q11EdgeS002G015082P02LogY * q11EdgeS002G015082P02LogY) := pow_two q11EdgeS002G015082P02LogY
  have hBridge10 : (q11EdgeS002G015082P02LogY ^ 2) = N3.frac (2868994847197739292769) (1094008534324984579561569) := hBridge9.trans hBridge8
  have hInt11 : (1432461108702992708189812405926642431869360678608493656902703758632163172830141873313637451381121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1094008534324984579561569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1567124678009703465249567537607185947406085914110142332495606543455651477330677753448679366405110204237206646667703738849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (67751524671389766290940959531737283784763488295317550298714152046189911193063455144321 : Int) * (2868994847197739292769 : Int) * (1567124678009703465249567537607185947406085914110142332495606543455651477330677753448679366405110204237206646667703738849 : Int) = (194378775172007746389785983192504661765603084938519049829123714756834682311991802213451874952664589366714849 : Int) * 1432461108702992708189812405926642431869360678608493656902703758632163172830141873313637451381121 * 1094008534324984579561569 := rfl
  have hBridge15 : (q11EdgeS002G015082P02LogP4 * (q11EdgeS002G015082P02LogY ^ 2)) = N3.frac (194378775172007746389785983192504661765603084938519049829123714756834682311991802213451874952664589366714849) (1567124678009703465249567537607185947406085914110142332495606543455651477330677753448679366405110204237206646667703738849) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1567124678009703465249567537607185947406085914110142332495606543455651477330677753448679366405110204237206646667703738849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1567124678009703465249567537607185947406085914110142332495606543455651477330677753448679366405110204237206646667703738849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (194378775172007746389785983192504661765603084938519049829123714756834682311991802213451874952664589366714849 : Int) * 1567124678009703465249567537607185947406085914110142332495606543455651477330677753448679366405110204237206646667703738849 = (194378775172007746389785983192504661765603084938519049829123714756834682311991802213451874952664589366714849 : Int) * 1567124678009703465249567537607185947406085914110142332495606543455651477330677753448679366405110204237206646667703738849 := rfl
  have hBridge19 : (q11EdgeS002G015082P02LogP4 * (q11EdgeS002G015082P02LogY ^ 2)) = q11EdgeS002G015082P02LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G015082P02LogY ^ 2) 4 q11EdgeS002G015082P02LogP4 q11EdgeS002G015082P02LogP5 q11EdgeS002G015082P02LogP4_exact hBridge19
theorem q11EdgeS002G015082P02LogP6_exact : (q11EdgeS002G015082P02LogY ^ 2) ^ (6 : Nat) = q11EdgeS002G015082P02LogP6 := by
  have hBridge1 : q11EdgeS002G015082P02LogP6 = N3.frac (557671704373098084568196107309030276950748365135180374637599560922301355239009105746060676099096778343832816352827094830150626881) (1714447772093909080395942002825830367605205538592699505838662102303805798121274373809688255839199701969559938061374502971102689195103930492694081) := rfl
  have hBridge2 : q11EdgeS002G015082P02LogP5 = N3.frac (194378775172007746389785983192504661765603084938519049829123714756834682311991802213451874952664589366714849) (1567124678009703465249567537607185947406085914110142332495606543455651477330677753448679366405110204237206646667703738849) := rfl
  have hBridge3 : q11EdgeS002G015082P02LogY = N3.frac (-53562998863) (1045948628913) := rfl
  have hInt4 : (1045948628913 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1045948628913 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1094008534324984579561569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-53562998863 : Int) * (-53562998863 : Int) * (1094008534324984579561569 : Int) = (2868994847197739292769 : Int) * 1045948628913 * 1045948628913 := rfl
  have hBridge8 : (q11EdgeS002G015082P02LogY * q11EdgeS002G015082P02LogY) = N3.frac (2868994847197739292769) (1094008534324984579561569) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G015082P02LogY ^ 2) = (q11EdgeS002G015082P02LogY * q11EdgeS002G015082P02LogY) := pow_two q11EdgeS002G015082P02LogY
  have hBridge10 : (q11EdgeS002G015082P02LogY ^ 2) = N3.frac (2868994847197739292769) (1094008534324984579561569) := hBridge9.trans hBridge8
  have hInt11 : (1567124678009703465249567537607185947406085914110142332495606543455651477330677753448679366405110204237206646667703738849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1094008534324984579561569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1714447772093909080395942002825830367605205538592699505838662102303805798121274373809688255839199701969559938061374502971102689195103930492694081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (194378775172007746389785983192504661765603084938519049829123714756834682311991802213451874952664589366714849 : Int) * (2868994847197739292769 : Int) * (1714447772093909080395942002825830367605205538592699505838662102303805798121274373809688255839199701969559938061374502971102689195103930492694081 : Int) = (557671704373098084568196107309030276950748365135180374637599560922301355239009105746060676099096778343832816352827094830150626881 : Int) * 1567124678009703465249567537607185947406085914110142332495606543455651477330677753448679366405110204237206646667703738849 * 1094008534324984579561569 := rfl
  have hBridge15 : (q11EdgeS002G015082P02LogP5 * (q11EdgeS002G015082P02LogY ^ 2)) = N3.frac (557671704373098084568196107309030276950748365135180374637599560922301355239009105746060676099096778343832816352827094830150626881) (1714447772093909080395942002825830367605205538592699505838662102303805798121274373809688255839199701969559938061374502971102689195103930492694081) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1714447772093909080395942002825830367605205538592699505838662102303805798121274373809688255839199701969559938061374502971102689195103930492694081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1714447772093909080395942002825830367605205538592699505838662102303805798121274373809688255839199701969559938061374502971102689195103930492694081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (557671704373098084568196107309030276950748365135180374637599560922301355239009105746060676099096778343832816352827094830150626881 : Int) * 1714447772093909080395942002825830367605205538592699505838662102303805798121274373809688255839199701969559938061374502971102689195103930492694081 = (557671704373098084568196107309030276950748365135180374637599560922301355239009105746060676099096778343832816352827094830150626881 : Int) * 1714447772093909080395942002825830367605205538592699505838662102303805798121274373809688255839199701969559938061374502971102689195103930492694081 := rfl
  have hBridge19 : (q11EdgeS002G015082P02LogP5 * (q11EdgeS002G015082P02LogY ^ 2)) = q11EdgeS002G015082P02LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G015082P02LogY ^ 2) 5 q11EdgeS002G015082P02LogP5 q11EdgeS002G015082P02LogP6 q11EdgeS002G015082P02LogP5_exact hBridge19
def q11EdgeS002G015082P02LogPositive : QI := ⟨((1411536257309 : Rat) / 1099511627776), ((1411536257311 : Rat) / 1099511627776)⟩
theorem q11EdgeS002G015082P02LogPositive_exact : logPos q11EdgeS002G015082P02LogArgument q11EdgeS002G015082P02LogK = q11EdgeS002G015082P02LogPositive := by
  refine q11LogPos082_exact q11EdgeS002G015082P02LogArgument q11EdgeS002G015082P02LogK q11EdgeS002G015082P02LogDown q11EdgeS002G015082P02LogUp q11EdgeS002G015082P02LogY q11EdgeS002G015082P02LogH0 q11EdgeS002G015082P02LogP6 q11EdgeS002G015082P02LogPositive
    q11EdgeS002G015082P02LogDown_exact q11EdgeS002G015082P02LogUp_exact q11EdgeS002G015082P02LogY_exact q11EdgeS002G015082P02LogH0_exact q11EdgeS002G015082P02LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G015082P02LogDown = N3.frac (496192815025) (549755813888) := rfl
  have hBridge5 : q11EdgeS002G015082P02LogUp = N3.frac (992385630051) (1099511627776) := rfl
  have hBridge6 : q11EdgeS002G015082P02LogY = N3.frac (-53562998863) (1045948628913) := rfl
  have hBridge7 : q11EdgeS002G015082P02LogH0 = N3.frac (18299128696569515730004023264357703685896511492549675577765639004965680584848233092575959380764818365811315217371030439436) (18283121243446540427911621272083836053071002331284993879115409673649267235524573790234592608059619049434077544456543619905) := rfl
  have hBridge8 : q11EdgeS002G015082P02LogP6 = N3.frac (557671704373098084568196107309030276950748365135180374637599560922301355239009105746060676099096778343832816352827094830150626881) (1714447772093909080395942002825830367605205538592699505838662102303805798121274373809688255839199701969559938061374502971102689195103930492694081) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (549755813888 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 549755813887 rfl
  have hInt11 : (0 : Int) * 549755813888 < (496192815025 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 496192815024 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS002G015082P02LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1045948628913 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1045948628912 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-53562998863 : Int) * 1 < (0 : Int) * 1045948628913 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 53562998862 rfl
  have hBridge16 : q11EdgeS002G015082P02LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS002G015082P02LogY) = N3.frac (53562998863) (1045948628913) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-53562998863) (1045948628913))
  have hInt18 : (1045948628913 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (18283121243446540427911621272083836053071002331284993879115409673649267235524573790234592608059619049434077544456543619905 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (19123205596833052647187384585475013242099092391446165953312360013443747850244061802214567807023083338116669776203243602950612565313265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-53562998863 : Int) * (18299128696569515730004023264357703685896511492549675577765639004965680584848233092575959380764818365811315217371030439436 : Int) * (19123205596833052647187384585475013242099092391446165953312360013443747850244061802214567807023083338116669776203243602950612565313265 : Int) = (-980156209568243643046666113094217230952965754211104705942879790103445200520247084165205086053040150198352995060579101276648858361268 : Int) * 1045948628913 * 18283121243446540427911621272083836053071002331284993879115409673649267235524573790234592608059619049434077544456543619905 := rfl
  have hBridge22 : (q11EdgeS002G015082P02LogY * q11EdgeS002G015082P02LogH0) = N3.frac (-980156209568243643046666113094217230952965754211104705942879790103445200520247084165205086053040150198352995060579101276648858361268) (19123205596833052647187384585475013242099092391446165953312360013443747850244061802214567807023083338116669776203243602950612565313265) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (19123205596833052647187384585475013242099092391446165953312360013443747850244061802214567807023083338116669776203243602950612565313265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (19123205596833052647187384585475013242099092391446165953312360013443747850244061802214567807023083338116669776203243602950612565313265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-980156209568243643046666113094217230952965754211104705942879790103445200520247084165205086053040150198352995060579101276648858361268 : Int) * (19123205596833052647187384585475013242099092391446165953312360013443747850244061802214567807023083338116669776203243602950612565313265 : Int) = (-1960312419136487286093332226188434461905931508422209411885759580206890401040494168330410172106080300396705990121158202553297716722536 : Int) * 1 * 19123205596833052647187384585475013242099092391446165953312360013443747850244061802214567807023083338116669776203243602950612565313265 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS002G015082P02LogY * q11EdgeS002G015082P02LogH0)) = N3.frac (-1960312419136487286093332226188434461905931508422209411885759580206890401040494168330410172106080300396705990121158202553297716722536) (19123205596833052647187384585475013242099092391446165953312360013443747850244061802214567807023083338116669776203243602950612565313265) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (1045948628913 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1714447772093909080395942002825830367605205538592699505838662102303805798121274373809688255839199701969559938061374502971102689195103930492694081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1793224296564571705718616225024744444537383504372587755683361264090959813126766602582526067590969294474259442877267864626841702623346135651370626585500563953 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (53562998863 : Int) * (557671704373098084568196107309030276950748365135180374637599560922301355239009105746060676099096778343832816352827094830150626881 : Int) * (1793224296564571705718616225024744444537383504372587755683361264090959813126766602582526067590969294474259442877267864626841702623346135651370626585500563953 : Int) = (29870568867263524831513765941754614713945509788734775248013659318730526722010403824322894760624932013757680165368565487222951205745740236303 : Int) * 1045948628913 * 1714447772093909080395942002825830367605205538592699505838662102303805798121274373809688255839199701969559938061374502971102689195103930492694081 := rfl
  have hBridge32 : ((-q11EdgeS002G015082P02LogY) * q11EdgeS002G015082P02LogP6) = N3.frac (29870568867263524831513765941754614713945509788734775248013659318730526722010403824322894760624932013757680165368565487222951205745740236303) (1793224296564571705718616225024744444537383504372587755683361264090959813126766602582526067590969294474259442877267864626841702623346135651370626585500563953) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (1045948628913 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1045948628913 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (1094008534324984579561569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-53562998863 : Int) * (-53562998863 : Int) * (1094008534324984579561569 : Int) = (2868994847197739292769 : Int) * 1045948628913 * 1045948628913 := rfl
  have hBridge37 : (q11EdgeS002G015082P02LogY * q11EdgeS002G015082P02LogY) = N3.frac (2868994847197739292769) (1094008534324984579561569) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS002G015082P02LogY ^ 2) = (q11EdgeS002G015082P02LogY * q11EdgeS002G015082P02LogY) := pow_two q11EdgeS002G015082P02LogY
  have hBridge39 : (q11EdgeS002G015082P02LogY ^ 2) = N3.frac (2868994847197739292769) (1094008534324984579561569) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1094008534324984579561569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (1094008534324984579561569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 1094008534324984579561569 - (2868994847197739292769 : Int) * 1) * (1094008534324984579561569 : Int) = (1091139539477786840268800 : Int) * 1 * 1094008534324984579561569 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS002G015082P02LogY ^ 2)) = N3.frac (1091139539477786840268800) (1094008534324984579561569) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (1793224296564571705718616225024744444537383504372587755683361264090959813126766602582526067590969294474259442877267864626841702623346135651370626585500563953 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (1094008534324984579561569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (1788521635565781677428823002242251311330772958582629223571550290614897794036876126322385340179698452813980183673559462875112533908366551154566698741897625600 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (1091139539477786840268800 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (29870568867263524831513765941754614713945509788734775248013659318730526722010403824322894760624932013757680165368565487222951205745740236303 : Int) * 1094008534324984579561569 * (1788521635565781677428823002242251311330772958582629223571550290614897794036876126322385340179698452813980183673559462875112533908366551154566698741897625600 : Int) = (29870568867263524831513765941754614713945509788734775248013659318730526722010403824322894760624932013757680165368565487222951205745740236303 : Int) * 1793224296564571705718616225024744444537383504372587755683361264090959813126766602582526067590969294474259442877267864626841702623346135651370626585500563953 * (1091139539477786840268800 : Int) := rfl
  have hBridge50 : (((-q11EdgeS002G015082P02LogY) * q11EdgeS002G015082P02LogP6) / ((1 : Rat) - (q11EdgeS002G015082P02LogY ^ 2))) = N3.frac (29870568867263524831513765941754614713945509788734775248013659318730526722010403824322894760624932013757680165368565487222951205745740236303) (1788521635565781677428823002242251311330772958582629223571550290614897794036876126322385340179698452813980183673559462875112533908366551154566698741897625600) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (1788521635565781677428823002242251311330772958582629223571550290614897794036876126322385340179698452813980183673559462875112533908366551154566698741897625600 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (894260817782890838714411501121125655665386479291314611785775145307448897018438063161192670089849226406990091836779731437556266954183275577283349370948812800 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (29870568867263524831513765941754614713945509788734775248013659318730526722010403824322894760624932013757680165368565487222951205745740236303 : Int) * (894260817782890838714411501121125655665386479291314611785775145307448897018438063161192670089849226406990091836779731437556266954183275577283349370948812800 : Int) = (29870568867263524831513765941754614713945509788734775248013659318730526722010403824322894760624932013757680165368565487222951205745740236303 : Int) * 1 * 1788521635565781677428823002242251311330772958582629223571550290614897794036876126322385340179698452813980183673559462875112533908366551154566698741897625600 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS002G015082P02LogY) * q11EdgeS002G015082P02LogP6) / ((1 : Rat) - (q11EdgeS002G015082P02LogY ^ 2)))) = N3.frac (29870568867263524831513765941754614713945509788734775248013659318730526722010403824322894760624932013757680165368565487222951205745740236303) (894260817782890838714411501121125655665386479291314611785775145307448897018438063161192670089849226406990091836779731437556266954183275577283349370948812800) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge61 : (q11EdgeS002G015082P02LogK : Rat) = (2 : Rat) := by simp only [q11EdgeS002G015082P02LogK, Int.cast_ofNat]
  have hBridge62 : (q11EdgeS002G015082P02LogK : Rat) = N3.frac (2) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (2 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS002G015082P02LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((992385630051 : Int) * 549755813888 - (496192815025 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := rfl
  have hBridge71 : (q11EdgeS002G015082P02LogUp - q11EdgeS002G015082P02LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (992385630050 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (496192815025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 549755813888 * (992385630050 : Int) = (1 : Int) * 1099511627776 * (496192815025 : Int) := rfl
  have hBridge77 : ((q11EdgeS002G015082P02LogUp - q11EdgeS002G015082P02LogDown) / q11EdgeS002G015082P02LogDown) = N3.frac (1) (992385630050) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (19123205596833052647187384585475013242099092391446165953312360013443747850244061802214567807023083338116669776203243602950612565313265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (894260817782890838714411501121125655665386479291314611785775145307448897018438063161192670089849226406990091836779731437556266954183275577283349370948812800 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (6259825724480235871000880507847879589657705355039202282500426017152142279129066442128348690628944584848930642857458120062893868679282929040983445596641689600 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-1960312419136487286093332226188434461905931508422209411885759580206890401040494168330410172106080300396705990121158202553297716722536 : Int) * 894260817782890838714411501121125655665386479291314611785775145307448897018438063161192670089849226406990091836779731437556266954183275577283349370948812800 - (29870568867263524831513765941754614713945509788734775248013659318730526722010403824322894760624932013757680165368565487222951205745740236303 : Int) * 19123205596833052647187384585475013242099092391446165953312360013443747850244061802214567807023083338116669776203243602950612565313265) * (6259825724480235871000880507847879589657705355039202282500426017152142279129066442128348690628944584848930642857458120062893868679282929040983445596641689600 : Int) = (-641692317074752106725826891937780531941874457072094228940253732903074331362570875092681468692058381026306663460798016740491515111048778895450257764558957161 : Int) * 19123205596833052647187384585475013242099092391446165953312360013443747850244061802214567807023083338116669776203243602950612565313265 * 894260817782890838714411501121125655665386479291314611785775145307448897018438063161192670089849226406990091836779731437556266954183275577283349370948812800 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS002G015082P02LogY * q11EdgeS002G015082P02LogH0)) - ((2 : Rat) * (((-q11EdgeS002G015082P02LogY) * q11EdgeS002G015082P02LogP6) / ((1 : Rat) - (q11EdgeS002G015082P02LogY ^ 2))))) = N3.frac (-641692317074752106725826891937780531941874457072094228940253732903074331362570875092681468692058381026306663460798016740491515111048778895450257764558957161) (6259825724480235871000880507847879589657705355039202282500426017152142279129066442128348690628944584848930642857458120062893868679282929040983445596641689600) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (2 : Int) * (693147180559945309417 : Int) * (500000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS002G015082P02LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (6259825724480235871000880507847879589657705355039202282500426017152142279129066442128348690628944584848930642857458120062893868679282929040983445596641689600 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (119396700372318952007310495526273338120607478237899823808678169577639432509023026316229795277193919846514332635068094636209370969377192097491902267392000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-641692317074752106725826891937780531941874457072094228940253732903074331362570875092681468692058381026306663460798016740491515111048778895450257764558957161 : Int) * 500000000000000000000 + (693147180559945309417 : Int) * 6259825724480235871000880507847879589657705355039202282500426017152142279129066442128348690628944584848930642857458120062893868679282929040983445596641689600) * (119396700372318952007310495526273338120607478237899823808678169577639432509023026316229795277193919846514332635068094636209370969377192097491902267392000000000000000000000 : Int) = (153279662825878771154280568002760539017722451674595548829660443816210005823683665485339738801423099763971132403610851613458353356305966950882945850343920004072633554807803 : Int) * 6259825724480235871000880507847879589657705355039202282500426017152142279129066442128348690628944584848930642857458120062893868679282929040983445596641689600 * 500000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS002G015082P02LogY * q11EdgeS002G015082P02LogH0)) - ((2 : Rat) * (((-q11EdgeS002G015082P02LogY) * q11EdgeS002G015082P02LogP6) / ((1 : Rat) - (q11EdgeS002G015082P02LogY ^ 2))))) + ((q11EdgeS002G015082P02LogK : Rat) * L2.lo)) = N3.frac (153279662825878771154280568002760539017722451674595548829660443816210005823683665485339738801423099763971132403610851613458353356305966950882945850343920004072633554807803) (119396700372318952007310495526273338120607478237899823808678169577639432509023026316229795277193919846514332635068094636209370969377192097491902267392000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (19123205596833052647187384585475013242099092391446165953312360013443747850244061802214567807023083338116669776203243602950612565313265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (894260817782890838714411501121125655665386479291314611785775145307448897018438063161192670089849226406990091836779731437556266954183275577283349370948812800 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (6259825724480235871000880507847879589657705355039202282500426017152142279129066442128348690628944584848930642857458120062893868679282929040983445596641689600 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-1960312419136487286093332226188434461905931508422209411885759580206890401040494168330410172106080300396705990121158202553297716722536 : Int) * 894260817782890838714411501121125655665386479291314611785775145307448897018438063161192670089849226406990091836779731437556266954183275577283349370948812800 + (29870568867263524831513765941754614713945509788734775248013659318730526722010403824322894760624932013757680165368565487222951205745740236303 : Int) * 19123205596833052647187384585475013242099092391446165953312360013443747850244061802214567807023083338116669776203243602950612565313265) * (6259825724480235871000880507847879589657705355039202282500426017152142279129066442128348690628944584848930642857458120062893868679282929040983445596641689600 : Int) = (-641692317074751688537862750248432890749151272507488233703116690616220859171340412865307360546404840505780014711749824132969199951131957774133377324195648919 : Int) * 19123205596833052647187384585475013242099092391446165953312360013443747850244061802214567807023083338116669776203243602950612565313265 * 894260817782890838714411501121125655665386479291314611785775145307448897018438063161192670089849226406990091836779731437556266954183275577283349370948812800 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS002G015082P02LogY * q11EdgeS002G015082P02LogH0)) + ((2 : Rat) * (((-q11EdgeS002G015082P02LogY) * q11EdgeS002G015082P02LogP6) / ((1 : Rat) - (q11EdgeS002G015082P02LogY ^ 2))))) = N3.frac (-641692317074751688537862750248432890749151272507488233703116690616220859171340412865307360546404840505780014711749824132969199951131957774133377324195648919) (6259825724480235871000880507847879589657705355039202282500426017152142279129066442128348690628944584848930642857458120062893868679282929040983445596641689600) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (6259825724480235871000880507847879589657705355039202282500426017152142279129066442128348690628944584848930642857458120062893868679282929040983445596641689600 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (992385630050 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (6259825724480235871000880507847879589657705355039202282500426017152142279129066442128348690628944584848930642857458120062893868679282929040983445596641689600 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-641692317074751688537862750248432890749151272507488233703116690616220859171340412865307360546404840505780014711749824132969199951131957774133377324195648919 : Int) * 992385630050 + (1 : Int) * 6259825724480235871000880507847879589657705355039202282500426017152142279129066442128348690628944584848930642857458120062893868679282929040983445596641689600) * (6259825724480235871000880507847879589657705355039202282500426017152142279129066442128348690628944584848930642857458120062893868679282929040983445596641689600 : Int) = (-641692317068443832463642043256444458633050943662689575229193333464420648038131912332637775825095575422443931609980075121419152950264571656666205189541074327 : Int) * 6259825724480235871000880507847879589657705355039202282500426017152142279129066442128348690628944584848930642857458120062893868679282929040983445596641689600 * 992385630050 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS002G015082P02LogY * q11EdgeS002G015082P02LogH0)) + ((2 : Rat) * (((-q11EdgeS002G015082P02LogY) * q11EdgeS002G015082P02LogP6) / ((1 : Rat) - (q11EdgeS002G015082P02LogY ^ 2))))) + ((q11EdgeS002G015082P02LogUp - q11EdgeS002G015082P02LogDown) / q11EdgeS002G015082P02LogDown)) = N3.frac (-641692317068443832463642043256444458633050943662689575229193333464420648038131912332637775825095575422443931609980075121419152950264571656666205189541074327) (6259825724480235871000880507847879589657705355039202282500426017152142279129066442128348690628944584848930642857458120062893868679282929040983445596641689600) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (2 : Int) * (693147180559945309418 : Int) * (250000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS002G015082P02LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (250000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (6259825724480235871000880507847879589657705355039202282500426017152142279129066442128348690628944584848930642857458120062893868679282929040983445596641689600 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (119396700372318952007310495526273338120607478237899823808678169577639432509023026316229795277193919846514332635068094636209370969377192097491902267392000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-641692317068443832463642043256444458633050943662689575229193333464420648038131912332637775825095575422443931609980075121419152950264571656666205189541074327 : Int) * 250000000000000000000 + (346573590279972654709 : Int) * 6259825724480235871000880507847879589657705355039202282500426017152142279129066442128348690628944584848930642857458120062893868679282929040983445596641689600) * (119396700372318952007310495526273338120607478237899823808678169577639432509023026316229795277193919846514332635068094636209370969377192097491902267392000000000000000000000 : Int) = (153279662825999091937413206936520162450851290679590902774255319345475067924846381679384767057366797473781759944811028439721213147994869299952728876321559177429299488248837 : Int) * 6259825724480235871000880507847879589657705355039202282500426017152142279129066442128348690628944584848930642857458120062893868679282929040983445596641689600 * 250000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS002G015082P02LogY * q11EdgeS002G015082P02LogH0)) + ((2 : Rat) * (((-q11EdgeS002G015082P02LogY) * q11EdgeS002G015082P02LogP6) / ((1 : Rat) - (q11EdgeS002G015082P02LogY ^ 2))))) + ((q11EdgeS002G015082P02LogUp - q11EdgeS002G015082P02LogDown) / q11EdgeS002G015082P02LogDown)) + ((q11EdgeS002G015082P02LogK : Rat) * L2.hi)) = N3.frac (153279662825999091937413206936520162450851290679590902774255319345475067924846381679384767057366797473781759944811028439721213147994869299952728876321559177429299488248837) (119396700372318952007310495526273338120607478237899823808678169577639432509023026316229795277193919846514332635068094636209370969377192097491902267392000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (119396700372318952007310495526273338120607478237899823808678169577639432509023026316229795277193919846514332635068094636209370969377192097491902267392000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (1411536257309 : Int) * 119396700372318952007310495526273338120607478237899823808678169577639432509023026316229795277193919846514332635068094636209370969377192097491902267392000000000000000000000 ≤ (153279662825878771154280568002760539017722451674595548829660443816210005823683665485339738801423099763971132403610851613458353356305966950882945850343920004072633554807803 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 51223387877372092691045549639017075514265344771933169605667019375800751776546564769789822811764369838292850418396638548727652465716059900393340734501869181884787356336128 rfl
  have hInt115 : (153279662825878771154280568002760539017722451674595548829660443816210005823683665485339738801423099763971132403610851613458353356305966950882945850343920004072633554807803 : Int) * 1099511627776 < ((1411536257309 : Int)+1) * 119396700372318952007310495526273338120607478237899823808678169577639432509023026316229795277193919846514332635068094636209370969377192097491902267392000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 68173312494946859316264945887256262606342133465966654203011150201838680732476461546439972465429550008221482216671456087481718503661132197098561532890130818115212643663871 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS002G015082P02LogY * q11EdgeS002G015082P02LogH0)) - ((2 : Rat) * (((-q11EdgeS002G015082P02LogY) * q11EdgeS002G015082P02LogP6) / ((1 : Rat) - (q11EdgeS002G015082P02LogY ^ 2))))) + ((q11EdgeS002G015082P02LogK : Rat) * L2.lo))) = N3.frac (1411536257309) 1099511627776 := root129_rdn_cert (1411536257309 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (119396700372318952007310495526273338120607478237899823808678169577639432509023026316229795277193919846514332635068094636209370969377192097491902267392000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((1411536257311 : Int)-1) * 119396700372318952007310495526273338120607478237899823808678169577639432509023026316229795277193919846514332635068094636209370969377192097491902267392000000000000000000000 < (153279662825999091937413206936520162450851290679590902774255319345475067924846381679384767057366797473781759944811028439721213147994869299952728876321559177429299488248837 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 64120787622504059256251654577026996505139677472807455847326805613306184023488033986129443456936822520841444686639060325243579516766162110710379742080679479882553608896511 rfl
  have hInt119 : (153279662825999091937413206936520162450851290679590902774255319345475067924846381679384767057366797473781759944811028439721213147994869299952728876321559177429299488248837 : Int) * 1099511627776 ≤ (1411536257311 : Int) * 119396700372318952007310495526273338120607478237899823808678169577639432509023026316229795277193919846514332635068094636209370969377192097491902267392000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 55275912749814892751058840949246341615467800765092367961351363964333248485534992330100351820257097325672887948429034310965791452611029986781522525311320520117446391103488 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS002G015082P02LogY * q11EdgeS002G015082P02LogH0)) + ((2 : Rat) * (((-q11EdgeS002G015082P02LogY) * q11EdgeS002G015082P02LogP6) / ((1 : Rat) - (q11EdgeS002G015082P02LogY ^ 2))))) + ((q11EdgeS002G015082P02LogUp - q11EdgeS002G015082P02LogDown) / q11EdgeS002G015082P02LogDown)) + ((q11EdgeS002G015082P02LogK : Rat) * L2.hi))) = N3.frac (1411536257311) 1099511627776 := root129_rup_cert (1411536257311 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS002G015082P02LogPositive.lo = N3.frac (1411536257309) (1099511627776) := rfl
  have hBridge122 : q11EdgeS002G015082P02LogPositive.hi = N3.frac (1411536257311) (1099511627776) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (1411536257309 : Int) * 1099511627776 = (1411536257309 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS002G015082P02LogY * q11EdgeS002G015082P02LogH0)) - ((2 : Rat) * (((-q11EdgeS002G015082P02LogY) * q11EdgeS002G015082P02LogP6) / ((1 : Rat) - (q11EdgeS002G015082P02LogY ^ 2))))) + ((q11EdgeS002G015082P02LogK : Rat) * L2.lo))) = q11EdgeS002G015082P02LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (1411536257311 : Int) * 1099511627776 = (1411536257311 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS002G015082P02LogY * q11EdgeS002G015082P02LogH0)) + ((2 : Rat) * (((-q11EdgeS002G015082P02LogY) * q11EdgeS002G015082P02LogP6) / ((1 : Rat) - (q11EdgeS002G015082P02LogY ^ 2))))) + ((q11EdgeS002G015082P02LogUp - q11EdgeS002G015082P02LogDown) / q11EdgeS002G015082P02LogDown)) + ((q11EdgeS002G015082P02LogK : Rat) * L2.hi))) = q11EdgeS002G015082P02LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS002G015082P02LogValue : QI := ⟨((1411536257309 : Rat) / 1099511627776), ((1411536257311 : Rat) / 1099511627776)⟩
theorem q11EdgeS002G015082P02LogValue_exact : logI q11EdgeS002G015082P02LogArgument = q11EdgeS002G015082P02LogValue := by
  refine q11LogI082_exact q11EdgeS002G015082P02LogArgument q11EdgeS002G015082P02LogK q11EdgeS002G015082P02LogPositive q11EdgeS002G015082P02LogValue q11EdgeS002G015082P02LogK_exact q11EdgeS002G015082P02LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G015082P02LogArgument = N3.frac (91231533374943883353425861859223783619226041) (25269947671577546949142941369822426025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (25269947671577546949142941369822426025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 25269947671577546949142941369822426024999999 rfl
  have hInt7 : (0 : Int) * 25269947671577546949142941369822426025000000 < (91231533374943883353425861859223783619226041 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 91231533374943883353425861859223783619226040 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS002G015082P02LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS002G015082P02LogPositive.lo = N3.frac (1411536257309) (1099511627776) := rfl
  have hBridge10 : q11EdgeS002G015082P02LogPositive.hi = N3.frac (1411536257311) (1099511627776) := rfl
  have hBridge11 : q11EdgeS002G015082P02LogValue.lo = N3.frac (1411536257309) (1099511627776) := rfl
  have hBridge12 : q11EdgeS002G015082P02LogValue.hi = N3.frac (1411536257311) (1099511627776) := rfl
  have hInt13 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1411536257309 : Int) * 1099511627776 = (1411536257309 : Int) * 1099511627776 := rfl
  have hBridge16 : q11EdgeS002G015082P02LogPositive.lo = q11EdgeS002G015082P02LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1411536257311 : Int) * 1099511627776 = (1411536257311 : Int) * 1099511627776 := rfl
  have hBridge20 : q11EdgeS002G015082P02LogPositive.hi = q11EdgeS002G015082P02LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS002G015082P02AtanMagnitude : Rat := ((9514495129507372049429 : Rat) / 840187958450000000000)
def q11EdgeS002G015082P02AtanReduced : Rat := ((840187958450000000000 : Rat) / 9514495129507372049429)
def q11EdgeS002G015082P02AtanRatio : Rat := ((840187958450000000000 : Rat) / 9514495129507372049429)
def q11EdgeS002G015082P02AtanDown : Rat := ((24273395941 : Rat) / 274877906944)
def q11EdgeS002G015082P02AtanUp : Rat := ((97093583765 : Rat) / 1099511627776)
def q11EdgeS002G015082P02AtanIndex : Nat := 0
theorem q11EdgeS002G015082P02AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS002G015082P02AtanArgument = q11EdgeS002G015082P02AtanMagnitude := by
  have hBridge1 : q11EdgeS002G015082P02AtanArgument = N3.frac (9514495129507372049429) (840187958450000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (840187958450000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 840187958449999999999 rfl
  have hInt5 : (0 : Int) * 840187958450000000000 ≤ (9514495129507372049429 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 9514495129507372049429 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS002G015082P02AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS002G015082P02AtanMagnitude = N3.frac (9514495129507372049429) (840187958450000000000) := rfl
  have hInt8 : (840187958450000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (840187958450000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (9514495129507372049429 : Int) * 840187958450000000000 = (9514495129507372049429 : Int) * 840187958450000000000 := rfl
  have hBridge11 : q11EdgeS002G015082P02AtanArgument = q11EdgeS002G015082P02AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS002G015082P02AtanReduced_exact : q11AtanPArg082 q11EdgeS002G015082P02AtanMagnitude = q11EdgeS002G015082P02AtanReduced := by
  have hBridge1 : q11EdgeS002G015082P02AtanMagnitude = N3.frac (9514495129507372049429) (840187958450000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (840187958450000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 840187958449999999999 rfl
  have hInt5 : (1 : Int) * 840187958450000000000 < (9514495129507372049429 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 8674307171057372049428 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS002G015082P02AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (840187958450000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (9514495129507372049429 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (9514495129507372049429 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 840187958450000000000 * (9514495129507372049429 : Int) = (840187958450000000000 : Int) * 1 * (9514495129507372049429 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS002G015082P02AtanMagnitude) = N3.frac (840187958450000000000) (9514495129507372049429) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS002G015082P02AtanReduced = N3.frac (840187958450000000000) (9514495129507372049429) := rfl
  have hInt14 : (9514495129507372049429 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9514495129507372049429 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (840187958450000000000 : Int) * 9514495129507372049429 = (840187958450000000000 : Int) * 9514495129507372049429 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS002G015082P02AtanMagnitude) = q11EdgeS002G015082P02AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS002G015082P02AtanIndex_exact : atIdx q11EdgeS002G015082P02AtanReduced = q11EdgeS002G015082P02AtanIndex := by
  have hBridge1 : q11EdgeS002G015082P02AtanReduced = N3.frac (840187958450000000000) (9514495129507372049429) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (9514495129507372049429 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 9514495129507372049428 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (840187958450000000000 : Int) * 8 < (1 : Int) * 9514495129507372049429 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2792991461907372049428 rfl
  have hBridge13 : q11EdgeS002G015082P02AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS002G015082P02AtanIndex]
theorem q11EdgeS002G015082P02AtanRatio_exact : (q11EdgeS002G015082P02AtanReduced - (q11EdgeS002G015082P02AtanIndex : Rat) / 4) / (1 + q11EdgeS002G015082P02AtanReduced * ((q11EdgeS002G015082P02AtanIndex : Rat) / 4)) = q11EdgeS002G015082P02AtanRatio := by
  have hBridge1 : q11EdgeS002G015082P02AtanReduced = N3.frac (840187958450000000000) (9514495129507372049429) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS002G015082P02AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS002G015082P02AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS002G015082P02AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS002G015082P02AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (9514495129507372049429 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9514495129507372049429 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((840187958450000000000 : Int) * 1 - (0 : Int) * 9514495129507372049429) * (9514495129507372049429 : Int) = (840187958450000000000 : Int) * 9514495129507372049429 * 1 := rfl
  have hBridge16 : (q11EdgeS002G015082P02AtanReduced - ((q11EdgeS002G015082P02AtanIndex : Rat) / (4 : Rat))) = N3.frac (840187958450000000000) (9514495129507372049429) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (9514495129507372049429 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (840187958450000000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 9514495129507372049429 * 1 := rfl
  have hBridge22 : (q11EdgeS002G015082P02AtanReduced * ((q11EdgeS002G015082P02AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS002G015082P02AtanReduced * ((q11EdgeS002G015082P02AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (9514495129507372049429 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (9514495129507372049429 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (840187958450000000000 : Int) * 1 * (9514495129507372049429 : Int) = (840187958450000000000 : Int) * 9514495129507372049429 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS002G015082P02AtanReduced - ((q11EdgeS002G015082P02AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS002G015082P02AtanReduced * ((q11EdgeS002G015082P02AtanIndex : Rat) / (4 : Rat))))) = N3.frac (840187958450000000000) (9514495129507372049429) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS002G015082P02AtanRatio = N3.frac (840187958450000000000) (9514495129507372049429) := rfl
  have hInt35 : (9514495129507372049429 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (9514495129507372049429 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (840187958450000000000 : Int) * 9514495129507372049429 = (840187958450000000000 : Int) * 9514495129507372049429 := rfl
  have hBridge38 : ((q11EdgeS002G015082P02AtanReduced - ((q11EdgeS002G015082P02AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS002G015082P02AtanReduced * ((q11EdgeS002G015082P02AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS002G015082P02AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS002G015082P02AtanDown_exact : rdn q11EdgeS002G015082P02AtanRatio = q11EdgeS002G015082P02AtanDown := by
  have hBridge1 : q11EdgeS002G015082P02AtanRatio = N3.frac (840187958450000000000) (9514495129507372049429) := rfl
  have hInt2 : 0 < (9514495129507372049429 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (97093583764 : Int) * 9514495129507372049429 ≤ (840187958450000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4159697770453040129244 rfl
  have hInt4 : (840187958450000000000 : Int) * 1099511627776 < ((97093583764 : Int)+1) * 9514495129507372049429 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5354797359054331920184 rfl
  have hBridge5 : (rdn q11EdgeS002G015082P02AtanRatio) = N3.frac (97093583764) 1099511627776 := root129_rdn_cert (97093583764 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS002G015082P02AtanDown = N3.frac (24273395941) (274877906944) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (97093583764 : Int) * 274877906944 = (24273395941 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS002G015082P02AtanRatio) = q11EdgeS002G015082P02AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS002G015082P02AtanUp_exact : rup q11EdgeS002G015082P02AtanRatio = q11EdgeS002G015082P02AtanUp := by
  have hBridge1 : q11EdgeS002G015082P02AtanRatio = N3.frac (840187958450000000000) (9514495129507372049429) := rfl
  have hInt2 : 0 < (9514495129507372049429 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((97093583765 : Int)-1) * 9514495129507372049429 < (840187958450000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4159697770453040129243 rfl
  have hInt4 : (840187958450000000000 : Int) * 1099511627776 ≤ (97093583765 : Int) * 9514495129507372049429 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5354797359054331920185 rfl
  have hBridge5 : (rup q11EdgeS002G015082P02AtanRatio) = N3.frac (97093583765) 1099511627776 := root129_rup_cert (97093583765 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS002G015082P02AtanUp = N3.frac (97093583765) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (97093583765 : Int) * 1099511627776 = (97093583765 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS002G015082P02AtanRatio) = q11EdgeS002G015082P02AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS002G015082P02AtanH0 : Rat := ((8510920157324710791946590976290994248968819796530338363091217411141925043827077951368478461409563589850246060317191773 : Rat) / (3465 * 2 ^ 380))
def q11EdgeS002G015082P02AtanH1 : Rat := ((37469269974152850293150951214464722737607094809942621736971032017332712833162062693249893823707 : Rat) / (3465 * 2 ^ 304))
def q11EdgeS002G015082P02AtanH2 : Rat := ((297276879209519818922247741629788541894082048285415158485308942707781933 : Rat) / (3465 * 2 ^ 228))
def q11EdgeS002G015082P02AtanH3 : Rat := ((561784030715658353587732015996219678273314548815 : Rat) / (693 * 2 ^ 152))
def q11EdgeS002G015082P02AtanH4 : Rat := ((825833721230480560131167 : Rat) / (99 * 2 ^ 76))
def q11EdgeS002G015082P02AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS002G015082P02AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS002G015082P02AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS002G015082P02AtanP1 : Rat := ((589197750508555275481 : Rat) / (1 * 2 ^ 76))
def q11EdgeS002G015082P02AtanP2 : Rat := ((347153989204341748386699203719555799781361 : Rat) / (1 * 2 ^ 152))
def q11EdgeS002G015082P02AtanP3 : Rat := ((204542349519269440994651418610420909094510432762511322924109641 : Rat) / (1 * 2 ^ 228))
def q11EdgeS002G015082P02AtanP4 : Rat := ((120515892220488227185109436362467953030430139977119167214776294909560078935403012321 : Rat) / (1 * 2 ^ 304))
def q11EdgeS002G015082P02AtanP5 : Rat := ((71007692596843160126984208576974944963082648429128233416809188833725114150081674126269461884663392201401 : Rat) / (1 * 2 ^ 380))
def q11EdgeS002G015082P02AtanP6 : Rat := ((41837572746862983719566547548413388513222385647818699237505166890116228299068509241454139800089066360025636917689432589148881 : Rat) / (1 * 2 ^ 456))
theorem q11EdgeS002G015082P02AtanH6_exact : hsum (-q11EdgeS002G015082P02AtanDown ^ 2) 6 0 = q11EdgeS002G015082P02AtanH6 := by
  have hBridge1 : q11EdgeS002G015082P02AtanDown = N3.frac (24273395941) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (24273395941 : Int) * (24273395941 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (589197750508555275481 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS002G015082P02AtanDown * q11EdgeS002G015082P02AtanDown) = N3.frac (589197750508555275481) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G015082P02AtanDown ^ 2) = (q11EdgeS002G015082P02AtanDown * q11EdgeS002G015082P02AtanDown) := pow_two q11EdgeS002G015082P02AtanDown
  have hBridge8 : (q11EdgeS002G015082P02AtanDown ^ 2) = N3.frac (589197750508555275481) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G015082P02AtanDown ^ 2)) = N3.frac (-589197750508555275481) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (589197750508555275481) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G015082P02AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS002G015082P02AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS002G015082P02AtanH5_exact : hsum (-q11EdgeS002G015082P02AtanDown ^ 2) 5 1 = q11EdgeS002G015082P02AtanH5 := by
  have hBridge1 : q11EdgeS002G015082P02AtanDown = N3.frac (24273395941) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (24273395941 : Int) * (24273395941 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (589197750508555275481 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS002G015082P02AtanDown * q11EdgeS002G015082P02AtanDown) = N3.frac (589197750508555275481) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G015082P02AtanDown ^ 2) = (q11EdgeS002G015082P02AtanDown * q11EdgeS002G015082P02AtanDown) := pow_two q11EdgeS002G015082P02AtanDown
  have hBridge8 : (q11EdgeS002G015082P02AtanDown ^ 2) = N3.frac (589197750508555275481) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G015082P02AtanDown ^ 2)) = N3.frac (-589197750508555275481) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (589197750508555275481) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G015082P02AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G015082P02AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-589197750508555275481 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS002G015082P02AtanDown ^ 2)) * q11EdgeS002G015082P02AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS002G015082P02AtanDown ^ 2)) * q11EdgeS002G015082P02AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS002G015082P02AtanDown ^ 2)) * q11EdgeS002G015082P02AtanH6)) = q11EdgeS002G015082P02AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G015082P02AtanDown ^ 2) 5 0 q11EdgeS002G015082P02AtanH6 q11EdgeS002G015082P02AtanH5 q11EdgeS002G015082P02AtanH6_exact hBridge33
private theorem root158SharedFracBridge_f1c524b3f9df6c6a : q11EdgeS002G015082P02AtanH4 = N3.frac (825833721230480560131167) (((99 * 2 ^ 76 : Nat) : Int)) := by simp only [q11EdgeS002G015082P02AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G015082P02AtanH4_exact : hsum (-q11EdgeS002G015082P02AtanDown ^ 2) 4 2 = q11EdgeS002G015082P02AtanH4 := by
  have hBridge1 : q11EdgeS002G015082P02AtanDown = N3.frac (24273395941) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (24273395941 : Int) * (24273395941 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (589197750508555275481 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS002G015082P02AtanDown * q11EdgeS002G015082P02AtanDown) = N3.frac (589197750508555275481) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G015082P02AtanDown ^ 2) = (q11EdgeS002G015082P02AtanDown * q11EdgeS002G015082P02AtanDown) := pow_two q11EdgeS002G015082P02AtanDown
  have hBridge8 : (q11EdgeS002G015082P02AtanDown ^ 2) = N3.frac (589197750508555275481) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G015082P02AtanDown ^ 2)) = N3.frac (-589197750508555275481) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (589197750508555275481) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G015082P02AtanH4 = N3.frac (825833721230480560131167) (((99 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_f1c524b3f9df6c6a
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G015082P02AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-589197750508555275481 : Int) * (1 : Int) * (((11 * 2 ^ 76 : Nat) : Int) : Int) = (-589197750508555275481 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS002G015082P02AtanDown ^ 2)) * q11EdgeS002G015082P02AtanH5) = N3.frac (-589197750508555275481) (((11 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 76 : Nat) : Int) + (-589197750508555275481 : Int) * 9) * (((99 * 2 ^ 76 : Nat) : Int) : Int) = (825833721230480560131167 : Int) * 9 * ((11 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS002G015082P02AtanDown ^ 2)) * q11EdgeS002G015082P02AtanH5)) = N3.frac (825833721230480560131167) (((99 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (825833721230480560131167 : Int) * ((99 * 2 ^ 76 : Nat) : Int) = (825833721230480560131167 : Int) * ((99 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS002G015082P02AtanDown ^ 2)) * q11EdgeS002G015082P02AtanH5)) = q11EdgeS002G015082P02AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G015082P02AtanDown ^ 2) 4 1 q11EdgeS002G015082P02AtanH5 q11EdgeS002G015082P02AtanH4 q11EdgeS002G015082P02AtanH5_exact hBridge33
private theorem root158SharedFracBridge_37972fba4bbd7513 : q11EdgeS002G015082P02AtanH3 = N3.frac (561784030715658353587732015996219678273314548815) (((693 * 2 ^ 152 : Nat) : Int)) := by simp only [q11EdgeS002G015082P02AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G015082P02AtanH3_exact : hsum (-q11EdgeS002G015082P02AtanDown ^ 2) 3 3 = q11EdgeS002G015082P02AtanH3 := by
  have hBridge1 : q11EdgeS002G015082P02AtanDown = N3.frac (24273395941) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (24273395941 : Int) * (24273395941 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (589197750508555275481 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS002G015082P02AtanDown * q11EdgeS002G015082P02AtanDown) = N3.frac (589197750508555275481) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G015082P02AtanDown ^ 2) = (q11EdgeS002G015082P02AtanDown * q11EdgeS002G015082P02AtanDown) := pow_two q11EdgeS002G015082P02AtanDown
  have hBridge8 : (q11EdgeS002G015082P02AtanDown ^ 2) = N3.frac (589197750508555275481) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G015082P02AtanDown ^ 2)) = N3.frac (-589197750508555275481) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (589197750508555275481) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G015082P02AtanH3 = N3.frac (561784030715658353587732015996219678273314548815) (((693 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_37972fba4bbd7513
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G015082P02AtanH4 = N3.frac (825833721230480560131167) (((99 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_f1c524b3f9df6c6a
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-589197750508555275481 : Int) * (825833721230480560131167 : Int) * (((99 * 2 ^ 152 : Nat) : Int) : Int) = (-486579370843108473049889700825770819179016327 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((99 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G015082P02AtanDown ^ 2)) * q11EdgeS002G015082P02AtanH4) = N3.frac (-486579370843108473049889700825770819179016327) (((99 * 2 ^ 152 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 152 : Nat) : Int) + (-486579370843108473049889700825770819179016327 : Int) * 7) * (((693 * 2 ^ 152 : Nat) : Int) : Int) = (561784030715658353587732015996219678273314548815 : Int) * 7 * ((99 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS002G015082P02AtanDown ^ 2)) * q11EdgeS002G015082P02AtanH4)) = N3.frac (561784030715658353587732015996219678273314548815) (((693 * 2 ^ 152 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (561784030715658353587732015996219678273314548815 : Int) * ((693 * 2 ^ 152 : Nat) : Int) = (561784030715658353587732015996219678273314548815 : Int) * ((693 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS002G015082P02AtanDown ^ 2)) * q11EdgeS002G015082P02AtanH4)) = q11EdgeS002G015082P02AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G015082P02AtanDown ^ 2) 3 2 q11EdgeS002G015082P02AtanH4 q11EdgeS002G015082P02AtanH3 q11EdgeS002G015082P02AtanH4_exact hBridge33
private theorem root158SharedFracBridge_822483a3bbbbb9d6 : q11EdgeS002G015082P02AtanH2 = N3.frac (297276879209519818922247741629788541894082048285415158485308942707781933) (((3465 * 2 ^ 228 : Nat) : Int)) := by simp only [q11EdgeS002G015082P02AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G015082P02AtanH2_exact : hsum (-q11EdgeS002G015082P02AtanDown ^ 2) 2 4 = q11EdgeS002G015082P02AtanH2 := by
  have hBridge1 : q11EdgeS002G015082P02AtanDown = N3.frac (24273395941) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (24273395941 : Int) * (24273395941 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (589197750508555275481 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS002G015082P02AtanDown * q11EdgeS002G015082P02AtanDown) = N3.frac (589197750508555275481) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G015082P02AtanDown ^ 2) = (q11EdgeS002G015082P02AtanDown * q11EdgeS002G015082P02AtanDown) := pow_two q11EdgeS002G015082P02AtanDown
  have hBridge8 : (q11EdgeS002G015082P02AtanDown ^ 2) = N3.frac (589197750508555275481) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G015082P02AtanDown ^ 2)) = N3.frac (-589197750508555275481) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (589197750508555275481) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G015082P02AtanH2 = N3.frac (297276879209519818922247741629788541894082048285415158485308942707781933) (((3465 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_822483a3bbbbb9d6
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G015082P02AtanH3 = N3.frac (561784030715658353587732015996219678273314548815) (((693 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_37972fba4bbd7513
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-589197750508555275481 : Int) * (561784030715658353587732015996219678273314548815 : Int) * (((693 * 2 ^ 228 : Nat) : Int) : Int) = (-331001887169295024204024331017024603041321814342941837033577547105015 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((693 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G015082P02AtanDown ^ 2)) * q11EdgeS002G015082P02AtanH3) = N3.frac (-331001887169295024204024331017024603041321814342941837033577547105015) (((693 * 2 ^ 228 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 228 : Nat) : Int) + (-331001887169295024204024331017024603041321814342941837033577547105015 : Int) * 5) * (((3465 * 2 ^ 228 : Nat) : Int) : Int) = (297276879209519818922247741629788541894082048285415158485308942707781933 : Int) * 5 * ((693 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS002G015082P02AtanDown ^ 2)) * q11EdgeS002G015082P02AtanH3)) = N3.frac (297276879209519818922247741629788541894082048285415158485308942707781933) (((3465 * 2 ^ 228 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (297276879209519818922247741629788541894082048285415158485308942707781933 : Int) * ((3465 * 2 ^ 228 : Nat) : Int) = (297276879209519818922247741629788541894082048285415158485308942707781933 : Int) * ((3465 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS002G015082P02AtanDown ^ 2)) * q11EdgeS002G015082P02AtanH3)) = q11EdgeS002G015082P02AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G015082P02AtanDown ^ 2) 2 3 q11EdgeS002G015082P02AtanH3 q11EdgeS002G015082P02AtanH2 q11EdgeS002G015082P02AtanH3_exact hBridge33
private theorem root158SharedFracBridge_d1ea29489e90ca39 : q11EdgeS002G015082P02AtanH1 = N3.frac (37469269974152850293150951214464722737607094809942621736971032017332712833162062693249893823707) (((3465 * 2 ^ 304 : Nat) : Int)) := by simp only [q11EdgeS002G015082P02AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G015082P02AtanH1_exact : hsum (-q11EdgeS002G015082P02AtanDown ^ 2) 1 5 = q11EdgeS002G015082P02AtanH1 := by
  have hBridge1 : q11EdgeS002G015082P02AtanDown = N3.frac (24273395941) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (24273395941 : Int) * (24273395941 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (589197750508555275481 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS002G015082P02AtanDown * q11EdgeS002G015082P02AtanDown) = N3.frac (589197750508555275481) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G015082P02AtanDown ^ 2) = (q11EdgeS002G015082P02AtanDown * q11EdgeS002G015082P02AtanDown) := pow_two q11EdgeS002G015082P02AtanDown
  have hBridge8 : (q11EdgeS002G015082P02AtanDown ^ 2) = N3.frac (589197750508555275481) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G015082P02AtanDown ^ 2)) = N3.frac (-589197750508555275481) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (589197750508555275481) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G015082P02AtanH1 = N3.frac (37469269974152850293150951214464722737607094809942621736971032017332712833162062693249893823707) (((3465 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_d1ea29489e90ca39
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G015082P02AtanH2 = N3.frac (297276879209519818922247741629788541894082048285415158485308942707781933) (((3465 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_822483a3bbbbb9d6
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-589197750508555275481 : Int) * (297276879209519818922247741629788541894082048285415158485308942707781933 : Int) * (((3465 * 2 ^ 304 : Nat) : Int) : Int) = (-175154868508452581089925107340585678624041105003880174784843486736253586464399637019289684773 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((3465 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G015082P02AtanDown ^ 2)) * q11EdgeS002G015082P02AtanH2) = N3.frac (-175154868508452581089925107340585678624041105003880174784843486736253586464399637019289684773) (((3465 * 2 ^ 304 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 304 : Nat) : Int) + (-175154868508452581089925107340585678624041105003880174784843486736253586464399637019289684773 : Int) * 3) * (((3465 * 2 ^ 304 : Nat) : Int) : Int) = (37469269974152850293150951214464722737607094809942621736971032017332712833162062693249893823707 : Int) * 3 * ((3465 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS002G015082P02AtanDown ^ 2)) * q11EdgeS002G015082P02AtanH2)) = N3.frac (37469269974152850293150951214464722737607094809942621736971032017332712833162062693249893823707) (((3465 * 2 ^ 304 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (37469269974152850293150951214464722737607094809942621736971032017332712833162062693249893823707 : Int) * ((3465 * 2 ^ 304 : Nat) : Int) = (37469269974152850293150951214464722737607094809942621736971032017332712833162062693249893823707 : Int) * ((3465 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS002G015082P02AtanDown ^ 2)) * q11EdgeS002G015082P02AtanH2)) = q11EdgeS002G015082P02AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G015082P02AtanDown ^ 2) 1 4 q11EdgeS002G015082P02AtanH2 q11EdgeS002G015082P02AtanH1 q11EdgeS002G015082P02AtanH2_exact hBridge33
private theorem root158SharedFracBridge_e84232d7f5f918e9 : q11EdgeS002G015082P02AtanH0 = N3.frac (8510920157324710791946590976290994248968819796530338363091217411141925043827077951368478461409563589850246060317191773) (((3465 * 2 ^ 380 : Nat) : Int)) := by simp only [q11EdgeS002G015082P02AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G015082P02AtanH0_exact : hsum (-q11EdgeS002G015082P02AtanDown ^ 2) 0 6 = q11EdgeS002G015082P02AtanH0 := by
  have hBridge1 : q11EdgeS002G015082P02AtanDown = N3.frac (24273395941) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (24273395941 : Int) * (24273395941 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (589197750508555275481 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS002G015082P02AtanDown * q11EdgeS002G015082P02AtanDown) = N3.frac (589197750508555275481) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G015082P02AtanDown ^ 2) = (q11EdgeS002G015082P02AtanDown * q11EdgeS002G015082P02AtanDown) := pow_two q11EdgeS002G015082P02AtanDown
  have hBridge8 : (q11EdgeS002G015082P02AtanDown ^ 2) = N3.frac (589197750508555275481) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G015082P02AtanDown ^ 2)) = N3.frac (-589197750508555275481) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (589197750508555275481) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G015082P02AtanH0 = N3.frac (8510920157324710791946590976290994248968819796530338363091217411141925043827077951368478461409563589850246060317191773) (((3465 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_e84232d7f5f918e9
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G015082P02AtanH1 = N3.frac (37469269974152850293150951214464722737607094809942621736971032017332712833162062693249893823707) (((3465 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_d1ea29489e90ca39
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-589197750508555275481 : Int) * (37469269974152850293150951214464722737607094809942621736971032017332712833162062693249893823707 : Int) * (((3465 * 2 ^ 380 : Nat) : Int) : Int) = (-22076809581968612462588645396357115693761239229834930936334879215039077312786721665923574413950953611939313833628067 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((3465 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G015082P02AtanDown ^ 2)) * q11EdgeS002G015082P02AtanH1) = N3.frac (-22076809581968612462588645396357115693761239229834930936334879215039077312786721665923574413950953611939313833628067) (((3465 * 2 ^ 380 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 380 : Nat) : Int) + (-22076809581968612462588645396357115693761239229834930936334879215039077312786721665923574413950953611939313833628067 : Int) * 1) * (((3465 * 2 ^ 380 : Nat) : Int) : Int) = (8510920157324710791946590976290994248968819796530338363091217411141925043827077951368478461409563589850246060317191773 : Int) * 1 * ((3465 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS002G015082P02AtanDown ^ 2)) * q11EdgeS002G015082P02AtanH1)) = N3.frac (8510920157324710791946590976290994248968819796530338363091217411141925043827077951368478461409563589850246060317191773) (((3465 * 2 ^ 380 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (8510920157324710791946590976290994248968819796530338363091217411141925043827077951368478461409563589850246060317191773 : Int) * ((3465 * 2 ^ 380 : Nat) : Int) = (8510920157324710791946590976290994248968819796530338363091217411141925043827077951368478461409563589850246060317191773 : Int) * ((3465 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS002G015082P02AtanDown ^ 2)) * q11EdgeS002G015082P02AtanH1)) = q11EdgeS002G015082P02AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G015082P02AtanDown ^ 2) 0 5 q11EdgeS002G015082P02AtanH1 q11EdgeS002G015082P02AtanH0 q11EdgeS002G015082P02AtanH1_exact hBridge33
theorem q11EdgeS002G015082P02AtanP0_exact : (q11EdgeS002G015082P02AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS002G015082P02AtanP0 := by
  have hBridge1 : q11EdgeS002G015082P02AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS002G015082P02AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_69b45c9a3a4e2d7b : q11EdgeS002G015082P02AtanP1 = N3.frac (589197750508555275481) (((1 * 2 ^ 76 : Nat) : Int)) := by simp only [q11EdgeS002G015082P02AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G015082P02AtanP1_exact : (q11EdgeS002G015082P02AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS002G015082P02AtanP1 := by
  have hBridge1 : q11EdgeS002G015082P02AtanP1 = N3.frac (589197750508555275481) (((1 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_69b45c9a3a4e2d7b
  have hBridge2 : q11EdgeS002G015082P02AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS002G015082P02AtanDown = N3.frac (24273395941) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (24273395941 : Int) * (24273395941 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (589197750508555275481 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS002G015082P02AtanDown * q11EdgeS002G015082P02AtanDown) = N3.frac (589197750508555275481) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G015082P02AtanDown ^ 2) = (q11EdgeS002G015082P02AtanDown * q11EdgeS002G015082P02AtanDown) := pow_two q11EdgeS002G015082P02AtanDown
  have hBridge10 : (q11EdgeS002G015082P02AtanDown ^ 2) = N3.frac (589197750508555275481) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (589197750508555275481 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (589197750508555275481 : Int) * 1 * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G015082P02AtanP0 * (q11EdgeS002G015082P02AtanDown ^ 2)) = N3.frac (589197750508555275481) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (589197750508555275481 : Int) * ((1 * 2 ^ 76 : Nat) : Int) = (589197750508555275481 : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G015082P02AtanP0 * (q11EdgeS002G015082P02AtanDown ^ 2)) = q11EdgeS002G015082P02AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G015082P02AtanDown ^ 2) 0 q11EdgeS002G015082P02AtanP0 q11EdgeS002G015082P02AtanP1 q11EdgeS002G015082P02AtanP0_exact hBridge19
private theorem root158SharedFracBridge_18ae12f4b4012679 : q11EdgeS002G015082P02AtanP2 = N3.frac (347153989204341748386699203719555799781361) (((1 * 2 ^ 152 : Nat) : Int)) := by simp only [q11EdgeS002G015082P02AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G015082P02AtanP2_exact : (q11EdgeS002G015082P02AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS002G015082P02AtanP2 := by
  have hBridge1 : q11EdgeS002G015082P02AtanP2 = N3.frac (347153989204341748386699203719555799781361) (((1 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_18ae12f4b4012679
  have hBridge2 : q11EdgeS002G015082P02AtanP1 = N3.frac (589197750508555275481) (((1 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_69b45c9a3a4e2d7b
  have hBridge3 : q11EdgeS002G015082P02AtanDown = N3.frac (24273395941) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (24273395941 : Int) * (24273395941 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (589197750508555275481 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS002G015082P02AtanDown * q11EdgeS002G015082P02AtanDown) = N3.frac (589197750508555275481) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G015082P02AtanDown ^ 2) = (q11EdgeS002G015082P02AtanDown * q11EdgeS002G015082P02AtanDown) := pow_two q11EdgeS002G015082P02AtanDown
  have hBridge10 : (q11EdgeS002G015082P02AtanDown ^ 2) = N3.frac (589197750508555275481) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (589197750508555275481 : Int) * (589197750508555275481 : Int) * (((1 * 2 ^ 152 : Nat) : Int) : Int) = (347153989204341748386699203719555799781361 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G015082P02AtanP1 * (q11EdgeS002G015082P02AtanDown ^ 2)) = N3.frac (347153989204341748386699203719555799781361) (((1 * 2 ^ 152 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (347153989204341748386699203719555799781361 : Int) * ((1 * 2 ^ 152 : Nat) : Int) = (347153989204341748386699203719555799781361 : Int) * ((1 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G015082P02AtanP1 * (q11EdgeS002G015082P02AtanDown ^ 2)) = q11EdgeS002G015082P02AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G015082P02AtanDown ^ 2) 1 q11EdgeS002G015082P02AtanP1 q11EdgeS002G015082P02AtanP2 q11EdgeS002G015082P02AtanP1_exact hBridge19
private theorem root158SharedFracBridge_fea449ce379cff39 : q11EdgeS002G015082P02AtanP3 = N3.frac (204542349519269440994651418610420909094510432762511322924109641) (((1 * 2 ^ 228 : Nat) : Int)) := by simp only [q11EdgeS002G015082P02AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G015082P02AtanP3_exact : (q11EdgeS002G015082P02AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS002G015082P02AtanP3 := by
  have hBridge1 : q11EdgeS002G015082P02AtanP3 = N3.frac (204542349519269440994651418610420909094510432762511322924109641) (((1 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_fea449ce379cff39
  have hBridge2 : q11EdgeS002G015082P02AtanP2 = N3.frac (347153989204341748386699203719555799781361) (((1 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_18ae12f4b4012679
  have hBridge3 : q11EdgeS002G015082P02AtanDown = N3.frac (24273395941) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (24273395941 : Int) * (24273395941 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (589197750508555275481 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS002G015082P02AtanDown * q11EdgeS002G015082P02AtanDown) = N3.frac (589197750508555275481) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G015082P02AtanDown ^ 2) = (q11EdgeS002G015082P02AtanDown * q11EdgeS002G015082P02AtanDown) := pow_two q11EdgeS002G015082P02AtanDown
  have hBridge10 : (q11EdgeS002G015082P02AtanDown ^ 2) = N3.frac (589197750508555275481) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (347153989204341748386699203719555799781361 : Int) * (589197750508555275481 : Int) * (((1 * 2 ^ 228 : Nat) : Int) : Int) = (204542349519269440994651418610420909094510432762511322924109641 : Int) * ((1 * 2 ^ 152 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G015082P02AtanP2 * (q11EdgeS002G015082P02AtanDown ^ 2)) = N3.frac (204542349519269440994651418610420909094510432762511322924109641) (((1 * 2 ^ 228 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (204542349519269440994651418610420909094510432762511322924109641 : Int) * ((1 * 2 ^ 228 : Nat) : Int) = (204542349519269440994651418610420909094510432762511322924109641 : Int) * ((1 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G015082P02AtanP2 * (q11EdgeS002G015082P02AtanDown ^ 2)) = q11EdgeS002G015082P02AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G015082P02AtanDown ^ 2) 2 q11EdgeS002G015082P02AtanP2 q11EdgeS002G015082P02AtanP3 q11EdgeS002G015082P02AtanP2_exact hBridge19
private theorem root158SharedFracBridge_3589f9d186b82c60 : q11EdgeS002G015082P02AtanP4 = N3.frac (120515892220488227185109436362467953030430139977119167214776294909560078935403012321) (((1 * 2 ^ 304 : Nat) : Int)) := by simp only [q11EdgeS002G015082P02AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G015082P02AtanP4_exact : (q11EdgeS002G015082P02AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS002G015082P02AtanP4 := by
  have hBridge1 : q11EdgeS002G015082P02AtanP4 = N3.frac (120515892220488227185109436362467953030430139977119167214776294909560078935403012321) (((1 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_3589f9d186b82c60
  have hBridge2 : q11EdgeS002G015082P02AtanP3 = N3.frac (204542349519269440994651418610420909094510432762511322924109641) (((1 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_fea449ce379cff39
  have hBridge3 : q11EdgeS002G015082P02AtanDown = N3.frac (24273395941) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (24273395941 : Int) * (24273395941 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (589197750508555275481 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS002G015082P02AtanDown * q11EdgeS002G015082P02AtanDown) = N3.frac (589197750508555275481) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G015082P02AtanDown ^ 2) = (q11EdgeS002G015082P02AtanDown * q11EdgeS002G015082P02AtanDown) := pow_two q11EdgeS002G015082P02AtanDown
  have hBridge10 : (q11EdgeS002G015082P02AtanDown ^ 2) = N3.frac (589197750508555275481) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (204542349519269440994651418610420909094510432762511322924109641 : Int) * (589197750508555275481 : Int) * (((1 * 2 ^ 304 : Nat) : Int) : Int) = (120515892220488227185109436362467953030430139977119167214776294909560078935403012321 : Int) * ((1 * 2 ^ 228 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G015082P02AtanP3 * (q11EdgeS002G015082P02AtanDown ^ 2)) = N3.frac (120515892220488227185109436362467953030430139977119167214776294909560078935403012321) (((1 * 2 ^ 304 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (120515892220488227185109436362467953030430139977119167214776294909560078935403012321 : Int) * ((1 * 2 ^ 304 : Nat) : Int) = (120515892220488227185109436362467953030430139977119167214776294909560078935403012321 : Int) * ((1 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G015082P02AtanP3 * (q11EdgeS002G015082P02AtanDown ^ 2)) = q11EdgeS002G015082P02AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G015082P02AtanDown ^ 2) 3 q11EdgeS002G015082P02AtanP3 q11EdgeS002G015082P02AtanP4 q11EdgeS002G015082P02AtanP3_exact hBridge19
private theorem root158SharedFracBridge_f04b3fa8a26d5e47 : q11EdgeS002G015082P02AtanP5 = N3.frac (71007692596843160126984208576974944963082648429128233416809188833725114150081674126269461884663392201401) (((1 * 2 ^ 380 : Nat) : Int)) := by simp only [q11EdgeS002G015082P02AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G015082P02AtanP5_exact : (q11EdgeS002G015082P02AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS002G015082P02AtanP5 := by
  have hBridge1 : q11EdgeS002G015082P02AtanP5 = N3.frac (71007692596843160126984208576974944963082648429128233416809188833725114150081674126269461884663392201401) (((1 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_f04b3fa8a26d5e47
  have hBridge2 : q11EdgeS002G015082P02AtanP4 = N3.frac (120515892220488227185109436362467953030430139977119167214776294909560078935403012321) (((1 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_3589f9d186b82c60
  have hBridge3 : q11EdgeS002G015082P02AtanDown = N3.frac (24273395941) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (24273395941 : Int) * (24273395941 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (589197750508555275481 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS002G015082P02AtanDown * q11EdgeS002G015082P02AtanDown) = N3.frac (589197750508555275481) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G015082P02AtanDown ^ 2) = (q11EdgeS002G015082P02AtanDown * q11EdgeS002G015082P02AtanDown) := pow_two q11EdgeS002G015082P02AtanDown
  have hBridge10 : (q11EdgeS002G015082P02AtanDown ^ 2) = N3.frac (589197750508555275481) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (120515892220488227185109436362467953030430139977119167214776294909560078935403012321 : Int) * (589197750508555275481 : Int) * (((1 * 2 ^ 380 : Nat) : Int) : Int) = (71007692596843160126984208576974944963082648429128233416809188833725114150081674126269461884663392201401 : Int) * ((1 * 2 ^ 304 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G015082P02AtanP4 * (q11EdgeS002G015082P02AtanDown ^ 2)) = N3.frac (71007692596843160126984208576974944963082648429128233416809188833725114150081674126269461884663392201401) (((1 * 2 ^ 380 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (71007692596843160126984208576974944963082648429128233416809188833725114150081674126269461884663392201401 : Int) * ((1 * 2 ^ 380 : Nat) : Int) = (71007692596843160126984208576974944963082648429128233416809188833725114150081674126269461884663392201401 : Int) * ((1 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G015082P02AtanP4 * (q11EdgeS002G015082P02AtanDown ^ 2)) = q11EdgeS002G015082P02AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G015082P02AtanDown ^ 2) 4 q11EdgeS002G015082P02AtanP4 q11EdgeS002G015082P02AtanP5 q11EdgeS002G015082P02AtanP4_exact hBridge19
private theorem root158SharedFracBridge_92e3f1eb02a06a5b : q11EdgeS002G015082P02AtanP6 = N3.frac (41837572746862983719566547548413388513222385647818699237505166890116228299068509241454139800089066360025636917689432589148881) (((1 * 2 ^ 456 : Nat) : Int)) := by simp only [q11EdgeS002G015082P02AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G015082P02AtanP6_exact : (q11EdgeS002G015082P02AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS002G015082P02AtanP6 := by
  have hBridge1 : q11EdgeS002G015082P02AtanP6 = N3.frac (41837572746862983719566547548413388513222385647818699237505166890116228299068509241454139800089066360025636917689432589148881) (((1 * 2 ^ 456 : Nat) : Int)) := root158SharedFracBridge_92e3f1eb02a06a5b
  have hBridge2 : q11EdgeS002G015082P02AtanP5 = N3.frac (71007692596843160126984208576974944963082648429128233416809188833725114150081674126269461884663392201401) (((1 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_f04b3fa8a26d5e47
  have hBridge3 : q11EdgeS002G015082P02AtanDown = N3.frac (24273395941) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (24273395941 : Int) * (24273395941 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (589197750508555275481 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS002G015082P02AtanDown * q11EdgeS002G015082P02AtanDown) = N3.frac (589197750508555275481) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G015082P02AtanDown ^ 2) = (q11EdgeS002G015082P02AtanDown * q11EdgeS002G015082P02AtanDown) := pow_two q11EdgeS002G015082P02AtanDown
  have hBridge10 : (q11EdgeS002G015082P02AtanDown ^ 2) = N3.frac (589197750508555275481) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (71007692596843160126984208576974944963082648429128233416809188833725114150081674126269461884663392201401 : Int) * (589197750508555275481 : Int) * (((1 * 2 ^ 456 : Nat) : Int) : Int) = (41837572746862983719566547548413388513222385647818699237505166890116228299068509241454139800089066360025636917689432589148881 : Int) * ((1 * 2 ^ 380 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G015082P02AtanP5 * (q11EdgeS002G015082P02AtanDown ^ 2)) = N3.frac (41837572746862983719566547548413388513222385647818699237505166890116228299068509241454139800089066360025636917689432589148881) (((1 * 2 ^ 456 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (41837572746862983719566547548413388513222385647818699237505166890116228299068509241454139800089066360025636917689432589148881 : Int) * ((1 * 2 ^ 456 : Nat) : Int) = (41837572746862983719566547548413388513222385647818699237505166890116228299068509241454139800089066360025636917689432589148881 : Int) * ((1 * 2 ^ 456 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G015082P02AtanP5 * (q11EdgeS002G015082P02AtanDown ^ 2)) = q11EdgeS002G015082P02AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G015082P02AtanDown ^ 2) 5 q11EdgeS002G015082P02AtanP5 q11EdgeS002G015082P02AtanP6 q11EdgeS002G015082P02AtanP5_exact hBridge19
def q11EdgeS002G015082P02AtanSeries : QI := ⟨((202922441578662381986271770997156266027979950024953824829440700869862406787319156366080381088322514991591811495472966528961225524986702514647150360537059 : Rat) / (45045 * 2 ^ 494)), ((202922441580764808499750760513237747259986679951398137909723612066038867867683830285700392667003200514841816823825893534012407676226799461201411917731869 : Rat) / (45045 * 2 ^ 494))⟩
def q11EdgeS002G015082P02AtanShifted : QI := ⟨((202922441578662381986271770997156266027979950024953824829440700869862406787319156366080381088322514991591811495472966528961225524986702514647150360537059 : Rat) / (45045 * 2 ^ 494)), ((202922441580764808499750760513237747259986679951398137909723612066038867867683830285700392667003200514841816823825893534012407676226799461201411917731869 : Rat) / (45045 * 2 ^ 494))⟩
def q11EdgeS002G015082P02AtanPositive : QI := ⟨((65155832029412991272135268928351035340027564949521358237461898355036879777406230982482801182958682978724507088438771294929235596453787621424838112906011887024298071063 : Rat) / (859165191650390625 * 2 ^ 494)), ((65155832029453091875715715388804492979102531667706434967771652822457261912426342015575279838335953766712092408779967680586302928456903013624748901521362275804664228841 : Rat) / (859165191650390625 * 2 ^ 494))⟩
def q11EdgeS002G015082P02AtanValue : QI := ⟨((815133222831 : Rat) / 549755813888), ((50945826427 : Rat) / 34359738368)⟩
private theorem root158SharedFracBridge_5e125aaaefe8494d : q11EdgeS002G015082P02AtanSeries.lo = N3.frac (202922441578662381986271770997156266027979950024953824829440700869862406787319156366080381088322514991591811495472966528961225524986702514647150360537059) (((45045 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS002G015082P02AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_6b413b78bcfc8d21 : q11EdgeS002G015082P02AtanSeries.hi = N3.frac (202922441580764808499750760513237747259986679951398137909723612066038867867683830285700392667003200514841816823825893534012407676226799461201411917731869) (((45045 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS002G015082P02AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G015082P02AtanSeries_exact : atser q11EdgeS002G015082P02AtanRatio = q11EdgeS002G015082P02AtanSeries := by
  refine q11Atser082_exact q11EdgeS002G015082P02AtanRatio q11EdgeS002G015082P02AtanDown q11EdgeS002G015082P02AtanUp q11EdgeS002G015082P02AtanH0 q11EdgeS002G015082P02AtanP6 q11EdgeS002G015082P02AtanSeries
    q11EdgeS002G015082P02AtanDown_exact q11EdgeS002G015082P02AtanUp_exact q11EdgeS002G015082P02AtanH0_exact q11EdgeS002G015082P02AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G015082P02AtanDown = N3.frac (24273395941) (274877906944) := rfl
  have hBridge5 : q11EdgeS002G015082P02AtanUp = N3.frac (97093583765) (1099511627776) := rfl
  have hBridge6 : q11EdgeS002G015082P02AtanH0 = N3.frac (8510920157324710791946590976290994248968819796530338363091217411141925043827077951368478461409563589850246060317191773) (((3465 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_e84232d7f5f918e9
  have hBridge7 : q11EdgeS002G015082P02AtanP6 = N3.frac (41837572746862983719566547548413388513222385647818699237505166890116228299068509241454139800089066360025636917689432589148881) (((1 * 2 ^ 456 : Nat) : Int)) := root158SharedFracBridge_92e3f1eb02a06a5b
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (274877906944 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 274877906943 rfl
  have hInt10 : (0 : Int) * 274877906944 ≤ (24273395941 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 24273395941 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS002G015082P02AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((3465 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt14 : (((3465 * 2 ^ 418 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 418 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt15 : (24273395941 : Int) * (8510920157324710791946590976290994248968819796530338363091217411141925043827077951368478461409563589850246060317191773 : Int) * (((3465 * 2 ^ 418 : Nat) : Int) : Int) = (206588934800980716356235276892689047037774093884659961106014940920360931533758441050638220480524825980452351518354563955256793393 : Int) * 274877906944 * ((3465 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS002G015082P02AtanDown * q11EdgeS002G015082P02AtanH0) = N3.frac (206588934800980716356235276892689047037774093884659961106014940920360931533758441050638220480524825980452351518354563955256793393) (((3465 * 2 ^ 418 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (24273395941 : Int) * (41837572746862983719566547548413388513222385647818699237505166890116228299068509241454139800089066360025636917689432589148881 : Int) * (((1 * 2 ^ 494 : Nat) : Int) : Int) = (1015539968494996169501675717541041045726908280614099069575557712957074849012838886302433905961128494821925939813782424108039568710092021 : Int) * 274877906944 * ((1 * 2 ^ 456 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS002G015082P02AtanDown * q11EdgeS002G015082P02AtanP6) = N3.frac (1015539968494996169501675717541041045726908280614099069575557712957074849012838886302433905961128494821925939813782424108039568710092021) (((1 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1015539968494996169501675717541041045726908280614099069575557712957074849012838886302433905961128494821925939813782424108039568710092021 : Int) * 1 * (((13 * 2 ^ 494 : Nat) : Int) : Int) = (1015539968494996169501675717541041045726908280614099069575557712957074849012838886302433905961128494821925939813782424108039568710092021 : Int) * ((1 * 2 ^ 494 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS002G015082P02AtanDown * q11EdgeS002G015082P02AtanP6) / (13 : Rat)) = N3.frac (1015539968494996169501675717541041045726908280614099069575557712957074849012838886302433905961128494821925939813782424108039568710092021) (((13 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((3465 * 2 ^ 418 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 418 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt30 : (((13 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : ((206588934800980716356235276892689047037774093884659961106014940920360931533758441050638220480524825980452351518354563955256793393 : Int) * ((13 * 2 ^ 494 : Nat) : Int) - (1015539968494996169501675717541041045726908280614099069575557712957074849012838886302433905961128494821925939813782424108039568710092021 : Int) * ((3465 * 2 ^ 418 : Nat) : Int)) * (((45045 * 2 ^ 494 : Nat) : Int) : Int) = (202922441578662381986271770997156266027979950024953824829440700869862406787319156366080381088322514991591811495472966528961225524986702514647150360537059 : Int) * ((3465 * 2 ^ 418 : Nat) : Int) * ((13 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS002G015082P02AtanDown * q11EdgeS002G015082P02AtanH0) - ((q11EdgeS002G015082P02AtanDown * q11EdgeS002G015082P02AtanP6) / (13 : Rat))) = N3.frac (202922441578662381986271770997156266027979950024953824829440700869862406787319156366080381088322514991591811495472966528961225524986702514647150360537059) (((45045 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((3465 * 2 ^ 418 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 418 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt35 : (((13 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt37 : ((206588934800980716356235276892689047037774093884659961106014940920360931533758441050638220480524825980452351518354563955256793393 : Int) * ((13 * 2 ^ 494 : Nat) : Int) + (1015539968494996169501675717541041045726908280614099069575557712957074849012838886302433905961128494821925939813782424108039568710092021 : Int) * ((3465 * 2 ^ 418 : Nat) : Int)) * (((45045 * 2 ^ 494 : Nat) : Int) : Int) = (202922441578669419678253441320610912640702509439400712303825356576414565402269948894784040061804590858560122115942082475724135037185771228858311298242589 : Int) * ((3465 * 2 ^ 418 : Nat) : Int) * ((13 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS002G015082P02AtanDown * q11EdgeS002G015082P02AtanH0) + ((q11EdgeS002G015082P02AtanDown * q11EdgeS002G015082P02AtanP6) / (13 : Rat))) = N3.frac (202922441578669419678253441320610912640702509439400712303825356576414565402269948894784040061804590858560122115942082475724135037185771228858311298242589) (((45045 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((97093583765 : Int) * 274877906944 - (24273395941 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 274877906944 := rfl
  have hBridge43 : (q11EdgeS002G015082P02AtanUp - q11EdgeS002G015082P02AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt47 : ((202922441578669419678253441320610912640702509439400712303825356576414565402269948894784040061804590858560122115942082475724135037185771228858311298242589 : Int) * 1099511627776 + (1 : Int) * ((45045 * 2 ^ 494 : Nat) : Int)) * (((45045 * 2 ^ 494 : Nat) : Int) : Int) = (202922441580764808499750760513237747259986679951398137909723612066038867867683830285700392667003200514841816823825893534012407676226799461201411917731869 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS002G015082P02AtanDown * q11EdgeS002G015082P02AtanH0) + ((q11EdgeS002G015082P02AtanDown * q11EdgeS002G015082P02AtanP6) / (13 : Rat))) + (q11EdgeS002G015082P02AtanUp - q11EdgeS002G015082P02AtanDown)) = N3.frac (202922441580764808499750760513237747259986679951398137909723612066038867867683830285700392667003200514841816823825893534012407676226799461201411917731869) (((45045 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS002G015082P02AtanSeries.lo = N3.frac (202922441578662381986271770997156266027979950024953824829440700869862406787319156366080381088322514991591811495472966528961225524986702514647150360537059) (((45045 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_5e125aaaefe8494d
  have hBridge52 : q11EdgeS002G015082P02AtanSeries.hi = N3.frac (202922441580764808499750760513237747259986679951398137909723612066038867867683830285700392667003200514841816823825893534012407676226799461201411917731869) (((45045 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_6b413b78bcfc8d21
  have hInt53 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt54 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt55 : (202922441578662381986271770997156266027979950024953824829440700869862406787319156366080381088322514991591811495472966528961225524986702514647150360537059 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) = (202922441578662381986271770997156266027979950024953824829440700869862406787319156366080381088322514991591811495472966528961225524986702514647150360537059 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS002G015082P02AtanDown * q11EdgeS002G015082P02AtanH0) - ((q11EdgeS002G015082P02AtanDown * q11EdgeS002G015082P02AtanP6) / (13 : Rat))) = q11EdgeS002G015082P02AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt58 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt59 : (202922441580764808499750760513237747259986679951398137909723612066038867867683830285700392667003200514841816823825893534012407676226799461201411917731869 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) = (202922441580764808499750760513237747259986679951398137909723612066038867867683830285700392667003200514841816823825893534012407676226799461201411917731869 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS002G015082P02AtanDown * q11EdgeS002G015082P02AtanH0) + ((q11EdgeS002G015082P02AtanDown * q11EdgeS002G015082P02AtanP6) / (13 : Rat))) + (q11EdgeS002G015082P02AtanUp - q11EdgeS002G015082P02AtanDown)) = q11EdgeS002G015082P02AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_6f575bc684c74c76 : q11EdgeS002G015082P02AtanShifted.lo = N3.frac (202922441578662381986271770997156266027979950024953824829440700869862406787319156366080381088322514991591811495472966528961225524986702514647150360537059) (((45045 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS002G015082P02AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_7f7d11207cb9a575 : q11EdgeS002G015082P02AtanShifted.hi = N3.frac (202922441580764808499750760513237747259986679951398137909723612066038867867683830285700392667003200514841816823825893534012407676226799461201411917731869) (((45045 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS002G015082P02AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G015082P02AtanShifted_exact : atanS q11EdgeS002G015082P02AtanReduced = q11EdgeS002G015082P02AtanShifted := by
  refine q11AtanS082_exact q11EdgeS002G015082P02AtanReduced q11EdgeS002G015082P02AtanRatio q11EdgeS002G015082P02AtanIndex q11EdgeS002G015082P02AtanSeries q11EdgeS002G015082P02AtanShifted
    q11EdgeS002G015082P02AtanIndex_exact q11EdgeS002G015082P02AtanRatio_exact q11EdgeS002G015082P02AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G015082P02AtanSeries.lo = N3.frac (202922441578662381986271770997156266027979950024953824829440700869862406787319156366080381088322514991591811495472966528961225524986702514647150360537059) (((45045 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_5e125aaaefe8494d
  have hBridge5 : q11EdgeS002G015082P02AtanSeries.hi = N3.frac (202922441580764808499750760513237747259986679951398137909723612066038867867683830285700392667003200514841816823825893534012407676226799461201411917731869) (((45045 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_6b413b78bcfc8d21
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt8 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt9 : ((0 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) + (202922441578662381986271770997156266027979950024953824829440700869862406787319156366080381088322514991591811495472966528961225524986702514647150360537059 : Int) * 1) * (((45045 * 2 ^ 494 : Nat) : Int) : Int) = (202922441578662381986271770997156266027979950024953824829440700869862406787319156366080381088322514991591811495472966528961225524986702514647150360537059 : Int) * 1 * ((45045 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS002G015082P02AtanSeries.lo) = N3.frac (202922441578662381986271770997156266027979950024953824829440700869862406787319156366080381088322514991591811495472966528961225524986702514647150360537059) (((45045 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt13 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt14 : ((0 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) + (202922441580764808499750760513237747259986679951398137909723612066038867867683830285700392667003200514841816823825893534012407676226799461201411917731869 : Int) * 1) * (((45045 * 2 ^ 494 : Nat) : Int) : Int) = (202922441580764808499750760513237747259986679951398137909723612066038867867683830285700392667003200514841816823825893534012407676226799461201411917731869 : Int) * 1 * ((45045 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS002G015082P02AtanSeries.hi) = N3.frac (202922441580764808499750760513237747259986679951398137909723612066038867867683830285700392667003200514841816823825893534012407676226799461201411917731869) (((45045 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS002G015082P02AtanShifted.lo = N3.frac (202922441578662381986271770997156266027979950024953824829440700869862406787319156366080381088322514991591811495472966528961225524986702514647150360537059) (((45045 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_6f575bc684c74c76
  have hBridge17 : q11EdgeS002G015082P02AtanShifted.hi = N3.frac (202922441580764808499750760513237747259986679951398137909723612066038867867683830285700392667003200514841816823825893534012407676226799461201411917731869) (((45045 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_7f7d11207cb9a575
  have hInt18 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt19 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt20 : (202922441578662381986271770997156266027979950024953824829440700869862406787319156366080381088322514991591811495472966528961225524986702514647150360537059 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) = (202922441578662381986271770997156266027979950024953824829440700869862406787319156366080381088322514991591811495472966528961225524986702514647150360537059 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS002G015082P02AtanSeries.lo) = q11EdgeS002G015082P02AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt23 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt24 : (202922441580764808499750760513237747259986679951398137909723612066038867867683830285700392667003200514841816823825893534012407676226799461201411917731869 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) = (202922441580764808499750760513237747259986679951398137909723612066038867867683830285700392667003200514841816823825893534012407676226799461201411917731869 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS002G015082P02AtanSeries.hi) = q11EdgeS002G015082P02AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS002G015082P02AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_eae03d1ec799a604 : q11EdgeS002G015082P02AtanPositive.lo = N3.frac (65155832029412991272135268928351035340027564949521358237461898355036879777406230982482801182958682978724507088438771294929235596453787621424838112906011887024298071063) (((859165191650390625 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS002G015082P02AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_4de0c708a29b2672 : q11EdgeS002G015082P02AtanPositive.hi = N3.frac (65155832029453091875715715388804492979102531667706434967771652822457261912426342015575279838335953766712092408779967680586302928456903013624748901521362275804664228841) (((859165191650390625 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS002G015082P02AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G015082P02AtanPositive_exact : atanP q11EdgeS002G015082P02AtanMagnitude = q11EdgeS002G015082P02AtanPositive := by
  refine q11AtanP082_exact q11EdgeS002G015082P02AtanMagnitude q11EdgeS002G015082P02AtanReduced q11EdgeS002G015082P02AtanShifted q11EdgeS002G015082P02AtanPositive
    q11EdgeS002G015082P02AtanReduced_exact q11EdgeS002G015082P02AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G015082P02AtanMagnitude = N3.frac (9514495129507372049429) (840187958450000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (840187958450000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 840187958449999999999 rfl
  have hInt7 : (1 : Int) * 840187958450000000000 < (9514495129507372049429 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 8674307171057372049428 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS002G015082P02AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS002G015082P02AtanShifted.lo = N3.frac (202922441578662381986271770997156266027979950024953824829440700869862406787319156366080381088322514991591811495472966528961225524986702514647150360537059) (((45045 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_6f575bc684c74c76
  have hBridge24 : q11EdgeS002G015082P02AtanShifted.hi = N3.frac (202922441580764808499750760513237747259986679951398137909723612066038867867683830285700392667003200514841816823825893534012407676226799461201411917731869) (((45045 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_7f7d11207cb9a575
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : (((859165191650390625 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt33 : ((157079632679489661923 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) - (202922441580764808499750760513237747259986679951398137909723612066038867867683830285700392667003200514841816823825893534012407676226799461201411917731869 : Int) * 100000000000000000000) * (((859165191650390625 * 2 ^ 494 : Nat) : Int) : Int) = (65155832029412991272135268928351035340027564949521358237461898355036879777406230982482801182958682978724507088438771294929235596453787621424838112906011887024298071063 : Int) * 100000000000000000000 * ((45045 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS002G015082P02AtanShifted.hi) = N3.frac (65155832029412991272135268928351035340027564949521358237461898355036879777406230982482801182958682978724507088438771294929235596453787621424838112906011887024298071063) (((859165191650390625 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt42 : (((859165191650390625 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt43 : ((314159265358979323847 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) - (202922441578662381986271770997156266027979950024953824829440700869862406787319156366080381088322514991591811495472966528961225524986702514647150360537059 : Int) * 200000000000000000000) * (((859165191650390625 * 2 ^ 494 : Nat) : Int) : Int) = (65155832029453091875715715388804492979102531667706434967771652822457261912426342015575279838335953766712092408779967680586302928456903013624748901521362275804664228841 : Int) * 200000000000000000000 * ((45045 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS002G015082P02AtanShifted.lo) = N3.frac (65155832029453091875715715388804492979102531667706434967771652822457261912426342015575279838335953766712092408779967680586302928456903013624748901521362275804664228841) (((859165191650390625 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS002G015082P02AtanPositive.lo = N3.frac (65155832029412991272135268928351035340027564949521358237461898355036879777406230982482801182958682978724507088438771294929235596453787621424838112906011887024298071063) (((859165191650390625 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_eae03d1ec799a604
  have hBridge46 : q11EdgeS002G015082P02AtanPositive.hi = N3.frac (65155832029453091875715715388804492979102531667706434967771652822457261912426342015575279838335953766712092408779967680586302928456903013624748901521362275804664228841) (((859165191650390625 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_4de0c708a29b2672
  have hInt47 : (((859165191650390625 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt48 : (((859165191650390625 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt49 : (65155832029412991272135268928351035340027564949521358237461898355036879777406230982482801182958682978724507088438771294929235596453787621424838112906011887024298071063 : Int) * ((859165191650390625 * 2 ^ 494 : Nat) : Int) = (65155832029412991272135268928351035340027564949521358237461898355036879777406230982482801182958682978724507088438771294929235596453787621424838112906011887024298071063 : Int) * ((859165191650390625 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS002G015082P02AtanShifted.hi) = q11EdgeS002G015082P02AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((859165191650390625 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt52 : (((859165191650390625 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt53 : (65155832029453091875715715388804492979102531667706434967771652822457261912426342015575279838335953766712092408779967680586302928456903013624748901521362275804664228841 : Int) * ((859165191650390625 * 2 ^ 494 : Nat) : Int) = (65155832029453091875715715388804492979102531667706434967771652822457261912426342015575279838335953766712092408779967680586302928456903013624748901521362275804664228841 : Int) * ((859165191650390625 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS002G015082P02AtanShifted.lo) = q11EdgeS002G015082P02AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS002G015082P02AtanValue_exact : atanI q11EdgeS002G015082P02AtanArgument = q11EdgeS002G015082P02AtanValue := by
  refine q11AtanI082_exact q11EdgeS002G015082P02AtanArgument q11EdgeS002G015082P02AtanMagnitude q11EdgeS002G015082P02AtanPositive q11EdgeS002G015082P02AtanValue
    q11EdgeS002G015082P02AtanMagnitude_exact q11EdgeS002G015082P02AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G015082P02AtanArgument = N3.frac (9514495129507372049429) (840187958450000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (840187958450000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 840187958449999999999 rfl
  have hInt7 : (0 : Int) * 840187958450000000000 ≤ (9514495129507372049429 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 9514495129507372049429 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS002G015082P02AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS002G015082P02AtanPositive.lo = N3.frac (65155832029412991272135268928351035340027564949521358237461898355036879777406230982482801182958682978724507088438771294929235596453787621424838112906011887024298071063) (((859165191650390625 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_eae03d1ec799a604
  have hBridge10 : q11EdgeS002G015082P02AtanPositive.hi = N3.frac (65155832029453091875715715388804492979102531667706434967771652822457261912426342015575279838335953766712092408779967680586302928456903013624748901521362275804664228841) (((859165191650390625 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_4de0c708a29b2672
  have hInt11 : 0 < ((859165191650390625 * 2 ^ 494) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt12 : (1630266445662 : Int) * ((859165191650390625 * 2 ^ 494 : Nat) : Int) ≤ (65155832029412991272135268928351035340027564949521358237461898355036879777406230982482801182958682978724507088438771294929235596453787621424838112906011887024298071063 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 28653383231060483787889328547292545882775919191419025101851701780495584023396561308232045285404334032330926390019142872202916353848820732754259291291384978296052645888 rfl
  have hInt13 : (65155832029412991272135268928351035340027564949521358237461898355036879777406230982482801182958682978724507088438771294929235596453787621424838112906011887024298071063 : Int) * 1099511627776 < ((1630266445662 : Int)+1) * ((859165191650390625 * 2 ^ 494 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 15290105346746975606668186207717821692988331851188357863914149858980937843833545678742701093500352167948574895094532542898788041299160770877566014308615021703947354111 rfl
  have hBridge14 : (rdn q11EdgeS002G015082P02AtanPositive.lo) = N3.frac (1630266445662) 1099511627776 := root129_rdn_cert (1630266445662 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((859165191650390625 * 2 ^ 494) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt16 : ((1630266445664 : Int)-1) * ((859165191650390625 * 2 ^ 494 : Nat) : Int) < (65155832029453091875715715388804492979102531667706434967771652822457261912426342015575279838335953766712092408779967680586302928456903013624748901521362275804664228841 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 28800974570789805891330633619060737511710044323149533300358171096931558647934663837656038399063770680082666809995428986280035539585404021570189094186226466087675887615 rfl
  have hInt17 : (65155832029453091875715715388804492979102531667706434967771652822457261912426342015575279838335953766712092408779967680586302928456903013624748901521362275804664228841 : Int) * 1099511627776 ≤ (1630266445664 : Int) * ((859165191650390625 * 2 ^ 494 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 15142514007017653503226881135949630064054206719457849665407680542544963219295443149318707979840915520196834475118246428821668855562577482061636211413773533912324112384 rfl
  have hBridge18 : (rup q11EdgeS002G015082P02AtanPositive.hi) = N3.frac (1630266445664) 1099511627776 := root129_rup_cert (1630266445664 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS002G015082P02AtanValue.lo = N3.frac (815133222831) (549755813888) := rfl
  have hBridge20 : q11EdgeS002G015082P02AtanValue.hi = N3.frac (50945826427) (34359738368) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1630266445662 : Int) * 549755813888 = (815133222831 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS002G015082P02AtanPositive.lo) = q11EdgeS002G015082P02AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1630266445664 : Int) * 34359738368 = (50945826427 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS002G015082P02AtanPositive.hi) = q11EdgeS002G015082P02AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS002G015082P02 : EV := ⟨⟨((-472762504103 : Rat) / 1099511627776), ((-118190626025 : Rat) / 274877906944)⟩, ⟨((1411536257309 : Rat) / 2199023255552), ((1411536257311 : Rat) / 2199023255552)⟩, ⟨((815133222831 : Rat) / 549755813888), ((50945826427 : Rat) / 34359738368)⟩⟩
theorem q11EdgeS002G015082P02AtU_exact : edge q11EdgeS002G015082P02U q11EdgeS002G015082Y = q11EdgeS002G015082P02 := by
  refine q11Edge082_exact q11EdgeS002G015082P02U q11EdgeS002G015082Y q11EdgeS002G015082P02LogArgument q11EdgeS002G015082P02AtanArgument q11EdgeS002G015082P02LogValue q11EdgeS002G015082P02AtanValue q11EdgeS002G015082P02
    q11EdgeS002G015082P02LogArgument_exact q11EdgeS002G015082P02AtanArgument_exact q11EdgeS002G015082P02LogValue_exact q11EdgeS002G015082P02AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G015082P02U = N3.frac (9514495129507372049429) (5026922286208286605000) := rfl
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
  have hInt18 : (0 : Int) * 5026922286208286605000 ≤ (9514495129507372049429 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 9514495129507372049429 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS002G015082P02U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (1005384457241657321 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1005384457241657320 rfl
  have hInt22 : (0 : Int) * 1005384457241657321 ≤ (168037591690000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 168037591690000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS002G015082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS002G015082P02LogValue.lo = N3.frac (1411536257309) (1099511627776) := rfl
  have hBridge25 : q11EdgeS002G015082P02LogValue.hi = N3.frac (1411536257311) (1099511627776) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (1411536257309 : Int) * (2199023255552 : Int) = (1411536257309 : Int) * 2 * 1099511627776 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G015082P02LogValue.lo) = N3.frac (1411536257309) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (1411536257311 : Int) * (2199023255552 : Int) = (1411536257311 : Int) * 2 * 1099511627776 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G015082P02LogValue.hi) = N3.frac (1411536257311) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS002G015082P02AtanValue.lo = N3.frac (815133222831) (549755813888) := rfl
  have hBridge37 : q11EdgeS002G015082P02AtanValue.hi = N3.frac (50945826427) (34359738368) := rfl
  have hInt38 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((1411536257309 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-787486998243 : Int) * 2199023255552 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G015082P02LogValue.lo) - (1 : Rat)) = N3.frac (-787486998243) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (5026922286208286605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (11054319011224649120086973480960000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (9514495129507372049429 : Int) * (-787486998243 : Int) * (11054319011224649120086973480960000 : Int) = (-7492541209333403950544242232153247 : Int) * 5026922286208286605000 * 2199023255552 := rfl
  have hBridge47 : (q11EdgeS002G015082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G015082P02LogValue.lo) - (1 : Rat))) = N3.frac (-7492541209333403950544242232153247) (11054319011224649120086973480960000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (1005384457241657321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (4318093363759628562533974016 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (168037591690000000 : Int) * (815133222831 : Int) * (4318093363759628562533974016 : Int) = (1070101747429916905268671875 : Int) * 1005384457241657321 * 549755813888 := rfl
  have hBridge52 : (q11EdgeS002G015082Y * q11EdgeS002G015082P02AtanValue.lo) = N3.frac (1070101747429916905268671875) (4318093363759628562533974016) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (11054319011224649120086973480960000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (4318093363759628562533974016 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (11054319011224649120086973480960000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-7492541209333403950544242232153247 : Int) * 4318093363759628562533974016 + (1070101747429916905268671875 : Int) * 11054319011224649120086973480960000) * (11054319011224649120086973480960000 : Int) = (-4753080735912816673056442232153247 : Int) * 11054319011224649120086973480960000 * 4318093363759628562533974016 := rfl
  have hBridge57 : ((q11EdgeS002G015082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G015082P02LogValue.lo) - (1 : Rat))) + (q11EdgeS002G015082Y * q11EdgeS002G015082P02AtanValue.lo)) = N3.frac (-4753080735912816673056442232153247) (11054319011224649120086973480960000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((1411536257311 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-787486998241 : Int) * 2199023255552 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G015082P02LogValue.hi) - (1 : Rat)) = N3.frac (-787486998241) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (5026922286208286605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (11054319011224649120086973480960000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (9514495129507372049429 : Int) * (-787486998241 : Int) * (11054319011224649120086973480960000 : Int) = (-7492541209314374960285227488054389 : Int) * 5026922286208286605000 * 2199023255552 := rfl
  have hBridge67 : (q11EdgeS002G015082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G015082P02LogValue.hi) - (1 : Rat))) = N3.frac (-7492541209314374960285227488054389) (11054319011224649120086973480960000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (1005384457241657321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (269880835234976785158373376 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (168037591690000000 : Int) * (50945826427 : Int) * (269880835234976785158373376 : Int) = (66881359214451856184609375 : Int) * 1005384457241657321 * 34359738368 := rfl
  have hBridge72 : (q11EdgeS002G015082Y * q11EdgeS002G015082P02AtanValue.hi) = N3.frac (66881359214451856184609375) (269880835234976785158373376) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (11054319011224649120086973480960000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (269880835234976785158373376 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (181218344446305723280114319360000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-7492541209314374960285227488054389 : Int) * 269880835234976785158373376 + (66881359214451856184609375 : Int) * 11054319011224649120086973480960000) * (181218344446305723280114319360000 : Int) = (-77919356326072572638747991607449 : Int) * 11054319011224649120086973480960000 * 269880835234976785158373376 := rfl
  have hBridge77 : ((q11EdgeS002G015082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G015082P02LogValue.hi) - (1 : Rat))) + (q11EdgeS002G015082Y * q11EdgeS002G015082P02AtanValue.hi)) = N3.frac (-77919356326072572638747991607449) (181218344446305723280114319360000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (11054319011224649120086973480960000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-472762504103 : Int) * 11054319011224649120086973480960000 ≤ (-4753080735912816673056442232153247 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5715041276491540211076697925091328 rfl
  have hInt80 : (-4753080735912816673056442232153247 : Int) * 1099511627776 < ((-472762504103 : Int)+1) * 11054319011224649120086973480960000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5339277734733108909010275555868671 rfl
  have hBridge81 : (rdn ((q11EdgeS002G015082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G015082P02LogValue.lo) - (1 : Rat))) + (q11EdgeS002G015082Y * q11EdgeS002G015082P02AtanValue.lo))) = N3.frac (-472762504103) 1099511627776 := root129_rdn_cert (-472762504103 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (181218344446305723280114319360000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-472762504100 : Int)-1) * 181218344446305723280114319360000 < (-77919356326072572638747991607449 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 134822705377013215223786898456575 rfl
  have hInt84 : (-77919356326072572638747991607449 : Int) * 1099511627776 ≤ (-472762504100 : Int) * 181218344446305723280114319360000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 46395639069292508056327420903424 rfl
  have hBridge85 : (rup ((q11EdgeS002G015082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G015082P02LogValue.hi) - (1 : Rat))) + (q11EdgeS002G015082Y * q11EdgeS002G015082P02AtanValue.hi))) = N3.frac (-472762504100) 1099511627776 := root129_rup_cert (-472762504100 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS002G015082P02.g.lo = N3.frac (-472762504103) (1099511627776) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-472762504103 : Int) * 1099511627776 = (-472762504103 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS002G015082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G015082P02LogValue.lo) - (1 : Rat))) + (q11EdgeS002G015082Y * q11EdgeS002G015082P02AtanValue.lo))) = q11EdgeS002G015082P02.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS002G015082P02.g.hi = N3.frac (-118190626025) (274877906944) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-472762504100 : Int) * 274877906944 = (-118190626025 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS002G015082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G015082P02LogValue.hi) - (1 : Rat))) + (q11EdgeS002G015082Y * q11EdgeS002G015082P02AtanValue.hi))) = q11EdgeS002G015082P02.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS002G015082P02.l.lo = N3.frac (1411536257309) (2199023255552) := rfl
  have hInt97 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (1411536257309 : Int) * 2199023255552 = (1411536257309 : Int) * 2199023255552 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G015082P02LogValue.lo) = q11EdgeS002G015082P02.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS002G015082P02.l.hi = N3.frac (1411536257311) (2199023255552) := rfl
  have hInt102 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1411536257311 : Int) * 2199023255552 = (1411536257311 : Int) * 2199023255552 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G015082P02LogValue.hi) = q11EdgeS002G015082P02.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS002G015082P02.a.lo = N3.frac (815133222831) (549755813888) := rfl
  have hInt107 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (815133222831 : Int) * 549755813888 = (815133222831 : Int) * 549755813888 := rfl
  have hBridge110 : q11EdgeS002G015082P02AtanValue.lo = q11EdgeS002G015082P02.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS002G015082P02.a.hi = N3.frac (50945826427) (34359738368) := rfl
  have hInt112 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (50945826427 : Int) * 34359738368 = (50945826427 : Int) * 34359738368 := rfl
  have hBridge115 : q11EdgeS002G015082P02AtanValue.hi = q11EdgeS002G015082P02.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS002G015082P02_exact : edge (q11EdgeS002G015082X - pinnedEdge 2) q11EdgeS002G015082Y = q11EdgeS002G015082P02 := by
  rw [q11EdgeS002G015082P02U_exact]
  exact q11EdgeS002G015082P02AtU_exact

end Li2Lean.P0.Q11Data
end
