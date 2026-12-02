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
def q11EdgeS002G015082P08U : Rat := ((5744303414851157095679 : Rat) / 5026922286208286605000)
def q11EdgeS002G015082P08LogArgument : Rat := ((33702937527395043544245377097736710360471041 : Rat) / 25269947671577546949142941369822426025000000)
def q11EdgeS002G015082P08AtanArgument : Rat := ((5744303414851157095679 : Rat) / 840187958450000000000)
theorem q11EdgeS002G015082P08U_exact : q11EdgeS002G015082X - pinnedEdge 8 = q11EdgeS002G015082P08U := by
  have hBridge1 : q11EdgeS002G015082X = N3.frac (12027956272611515351929) (5026922286208286605000) := rfl
  have hBridge2 : pinnedEdge 8 = N3.frac (40) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (5026922286208286605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (5026922286208286605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((12027956272611515351929 : Int) * 32 - (40 : Int) * 5026922286208286605000) * (5026922286208286605000 : Int) = (5744303414851157095679 : Int) * 5026922286208286605000 * 32 := rfl
  have hBridge7 : (q11EdgeS002G015082X - pinnedEdge 8) = N3.frac (5744303414851157095679) (5026922286208286605000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS002G015082P08U = N3.frac (5744303414851157095679) (5026922286208286605000) := rfl
  have hInt9 : (5026922286208286605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (5026922286208286605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (5744303414851157095679 : Int) * 5026922286208286605000 = (5744303414851157095679 : Int) * 5026922286208286605000 := rfl
  have hBridge12 : (q11EdgeS002G015082X - pinnedEdge 8) = q11EdgeS002G015082P08U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS002G015082P08LogArgument_exact : q11EdgeS002G015082P08U ^ 2 + q11EdgeS002G015082Y ^ 2 = q11EdgeS002G015082P08LogArgument := by
  have hBridge1 : q11EdgeS002G015082P08U = N3.frac (5744303414851157095679) (5026922286208286605000) := rfl
  have hInt2 : (5026922286208286605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (5026922286208286605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (25269947671577546949142941369822426025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (5744303414851157095679 : Int) * (5744303414851157095679 : Int) * (25269947671577546949142941369822426025000000 : Int) = (32997021721870664617842877097736710360471041 : Int) * 5026922286208286605000 * 5026922286208286605000 := rfl
  have hBridge6 : (q11EdgeS002G015082P08U * q11EdgeS002G015082P08U) = N3.frac (32997021721870664617842877097736710360471041) (25269947671577546949142941369822426025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G015082P08U ^ 2) = (q11EdgeS002G015082P08U * q11EdgeS002G015082P08U) := pow_two q11EdgeS002G015082P08U
  have hBridge8 : (q11EdgeS002G015082P08U ^ 2) = N3.frac (32997021721870664617842877097736710360471041) (25269947671577546949142941369822426025000000) := hBridge7.trans hBridge6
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
  have hInt20 : ((32997021721870664617842877097736710360471041 : Int) * 1010797906863101877965717654792897041 + (28236632220975157056100000000000000 : Int) * 25269947671577546949142941369822426025000000) * (25269947671577546949142941369822426025000000 : Int) = (33702937527395043544245377097736710360471041 : Int) * 25269947671577546949142941369822426025000000 * 1010797906863101877965717654792897041 := rfl
  have hBridge21 : ((q11EdgeS002G015082P08U ^ 2) + (q11EdgeS002G015082Y ^ 2)) = N3.frac (33702937527395043544245377097736710360471041) (25269947671577546949142941369822426025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS002G015082P08LogArgument = N3.frac (33702937527395043544245377097736710360471041) (25269947671577546949142941369822426025000000) := rfl
  have hInt23 : (25269947671577546949142941369822426025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (25269947671577546949142941369822426025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (33702937527395043544245377097736710360471041 : Int) * 25269947671577546949142941369822426025000000 = (33702937527395043544245377097736710360471041 : Int) * 25269947671577546949142941369822426025000000 := rfl
  have hBridge26 : ((q11EdgeS002G015082P08U ^ 2) + (q11EdgeS002G015082Y ^ 2)) = q11EdgeS002G015082P08LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS002G015082P08AtanArgument_exact : q11EdgeS002G015082P08U / q11EdgeS002G015082Y = q11EdgeS002G015082P08AtanArgument := by
  have hBridge1 : q11EdgeS002G015082P08U = N3.frac (5744303414851157095679) (5026922286208286605000) := rfl
  have hBridge2 : q11EdgeS002G015082Y = N3.frac (168037591690000000) (1005384457241657321) := rfl
  have hInt3 : (5026922286208286605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1005384457241657321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (840187958450000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (168037591690000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (5744303414851157095679 : Int) * 1005384457241657321 * (840187958450000000000 : Int) = (5744303414851157095679 : Int) * 5026922286208286605000 * (168037591690000000 : Int) := rfl
  have hBridge8 : (q11EdgeS002G015082P08U / q11EdgeS002G015082Y) = N3.frac (5744303414851157095679) (840187958450000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS002G015082P08AtanArgument = N3.frac (5744303414851157095679) (840187958450000000000) := rfl
  have hInt10 : (840187958450000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (840187958450000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5744303414851157095679 : Int) * 840187958450000000000 = (5744303414851157095679 : Int) * 840187958450000000000 := rfl
  have hBridge13 : (q11EdgeS002G015082P08U / q11EdgeS002G015082Y) = q11EdgeS002G015082P08AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS002G015082P08LogK : Int := 1
def q11EdgeS002G015082P08LogDown : Rat := ((733218212067 : Rat) / 1099511627776)
def q11EdgeS002G015082P08LogUp : Rat := ((183304553017 : Rat) / 274877906944)
def q11EdgeS002G015082P08LogY : Rat := ((-366293415709 : Rat) / 1832729839843)
theorem q11EdgeS002G015082P08LogK_exact : logRed q11EdgeS002G015082P08LogArgument = q11EdgeS002G015082P08LogK := by
  have hBridge1 : q11EdgeS002G015082P08LogArgument = N3.frac (33702937527395043544245377097736710360471041) (25269947671577546949142941369822426025000000) := rfl
  have hInt2 : (25269947671577546949142941369822426025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (-4604586777021602266461744983423385230493439 : Int) * 33702937527395043544245377097736710360471041 + (6141211786519710773833864765201117606929156 : Int) * 25269947671577546949142941369822426025000000 = 1 := rfl
  have hBridge4 : q11EdgeS002G015082P08LogArgument.num = (33702937527395043544245377097736710360471041 : Int) ∧ q11EdgeS002G015082P08LogArgument.den = (25269947671577546949142941369822426025000000 : Nat) := N3.canonical hInt2 (-4604586777021602266461744983423385230493439) (6141211786519710773833864765201117606929156) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 144 ≤ 33702937527395043544245377097736710360471041 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (33702937527395043544245377097736710360471041 : Nat) < 2 ^ (144 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 33702937527395043544245377097736710360471041 = 144 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 144 ≤ 25269947671577546949142941369822426025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (25269947671577546949142941369822426025000000 : Nat) < 2 ^ (144 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 25269947671577546949142941369822426025000000 = 144 := N3.log2 hInt8 hInt9
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : 0 ≤ (0 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 0 rfl
  have hInt13 : ((2 : Int) ^ 0) = 1 := rfl
  have hBridge14 : pow2z (0 : Int) = (1 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (0 : Int) = (1 : Rat) := hBridge14
  have hBridge16 : pow2z (0 : Int) = N3.frac (1) (1) := hBridge15.trans hBridge11
  have hInt17 : (25269947671577546949142941369822426025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (25269947671577546949142941369822426025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (33702937527395043544245377097736710360471041 : Int) * 1 * (25269947671577546949142941369822426025000000 : Int) = (33702937527395043544245377097736710360471041 : Int) * 25269947671577546949142941369822426025000000 * (1 : Int) := rfl
  have hBridge22 : (q11EdgeS002G015082P08LogArgument / pow2z (0 : Int)) = N3.frac (33702937527395043544245377097736710360471041) (25269947671577546949142941369822426025000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt40 : 0 < (25269947671577546949142941369822426025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 25269947671577546949142941369822426024999999 rfl
  have hInt41 : (4 : Int) * 25269947671577546949142941369822426025000000 < (33702937527395043544245377097736710360471041 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 29021895874942836164365813920426981413122 rfl
  have hBridge42 : ((4 : Rat) / (3 : Rat)) < (q11EdgeS002G015082P08LogArgument / pow2z (0 : Int)) := by simpa only [hBridge30, hBridge22] using N3.lt hInt39 hInt40 hInt41
  have hInt43 : (144 : Int) - 144 = 0 := rfl
  have he : (Nat.log2 q11EdgeS002G015082P08LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS002G015082P08LogArgument.den : Int) = 0 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 33702937527395043544245377097736710360471041 : Int) - (Nat.log2 25269947671577546949142941369822426025000000 : Int)) = 0
    rw [hBridge7, hBridge10]
    exact hInt43
  exact root129_logRed_upper q11EdgeS002G015082P08LogArgument (0) he hBridge42
theorem q11EdgeS002G015082P08LogDown_exact : rdn (q11EdgeS002G015082P08LogArgument / pow2z q11EdgeS002G015082P08LogK) = q11EdgeS002G015082P08LogDown := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt3 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS002G015082P08LogK = pow2z (1 : Int) := by simp only [q11EdgeS002G015082P08LogK]
  have hBridge8 : pow2z q11EdgeS002G015082P08LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G015082P08LogArgument = N3.frac (33702937527395043544245377097736710360471041) (25269947671577546949142941369822426025000000) := rfl
  have hInt10 : (25269947671577546949142941369822426025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (50539895343155093898285882739644852050000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (33702937527395043544245377097736710360471041 : Int) * 1 * (50539895343155093898285882739644852050000000 : Int) = (33702937527395043544245377097736710360471041 : Int) * 25269947671577546949142941369822426025000000 * (2 : Int) := rfl
  have hBridge15 : (q11EdgeS002G015082P08LogArgument / pow2z q11EdgeS002G015082P08LogK) = N3.frac (33702937527395043544245377097736710360471041) (50539895343155093898285882739644852050000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (50539895343155093898285882739644852050000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (733218212067 : Int) * 50539895343155093898285882739644852050000000 ≤ (33702937527395043544245377097736710360471041 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 17483545542958751906226975251218328669234816 rfl
  have hInt18 : (33702937527395043544245377097736710360471041 : Int) * 1099511627776 < ((733218212067 : Int)+1) * 50539895343155093898285882739644852050000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 33056349800196341992058907488426523380765183 rfl
  have hBridge19 : (rdn (q11EdgeS002G015082P08LogArgument / pow2z q11EdgeS002G015082P08LogK)) = N3.frac (733218212067) 1099511627776 := root129_rdn_cert (733218212067 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS002G015082P08LogDown = N3.frac (733218212067) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (733218212067 : Int) * 1099511627776 = (733218212067 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS002G015082P08LogArgument / pow2z q11EdgeS002G015082P08LogK)) = q11EdgeS002G015082P08LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS002G015082P08LogUp_exact : rup (q11EdgeS002G015082P08LogArgument / pow2z q11EdgeS002G015082P08LogK) = q11EdgeS002G015082P08LogUp := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt3 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS002G015082P08LogK = pow2z (1 : Int) := by simp only [q11EdgeS002G015082P08LogK]
  have hBridge8 : pow2z q11EdgeS002G015082P08LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G015082P08LogArgument = N3.frac (33702937527395043544245377097736710360471041) (25269947671577546949142941369822426025000000) := rfl
  have hInt10 : (25269947671577546949142941369822426025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (50539895343155093898285882739644852050000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (33702937527395043544245377097736710360471041 : Int) * 1 * (50539895343155093898285882739644852050000000 : Int) = (33702937527395043544245377097736710360471041 : Int) * 25269947671577546949142941369822426025000000 * (2 : Int) := rfl
  have hBridge15 : (q11EdgeS002G015082P08LogArgument / pow2z q11EdgeS002G015082P08LogK) = N3.frac (33702937527395043544245377097736710360471041) (50539895343155093898285882739644852050000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (50539895343155093898285882739644852050000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((733218212068 : Int)-1) * 50539895343155093898285882739644852050000000 < (33702937527395043544245377097736710360471041 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 17483545542958751906226975251218328669234815 rfl
  have hInt18 : (33702937527395043544245377097736710360471041 : Int) * 1099511627776 ≤ (733218212068 : Int) * 50539895343155093898285882739644852050000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 33056349800196341992058907488426523380765184 rfl
  have hBridge19 : (rup (q11EdgeS002G015082P08LogArgument / pow2z q11EdgeS002G015082P08LogK)) = N3.frac (733218212068) 1099511627776 := root129_rup_cert (733218212068 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS002G015082P08LogUp = N3.frac (183304553017) (274877906944) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (733218212068 : Int) * 274877906944 = (183304553017 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS002G015082P08LogArgument / pow2z q11EdgeS002G015082P08LogK)) = q11EdgeS002G015082P08LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS002G015082P08LogY_exact : logCoordinate q11EdgeS002G015082P08LogDown = q11EdgeS002G015082P08LogY := by
  have hBridge1 : q11EdgeS002G015082P08LogDown = N3.frac (733218212067) (1099511627776) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((733218212067 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-366293415709 : Int) * 1099511627776 * 1 := rfl
  have hBridge7 : (q11EdgeS002G015082P08LogDown - (1 : Rat)) = N3.frac (-366293415709) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((733218212067 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (1832729839843 : Int) * 1099511627776 * 1 := rfl
  have hBridge13 : (q11EdgeS002G015082P08LogDown + (1 : Rat)) = N3.frac (1832729839843) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1832729839843 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1832729839843 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-366293415709 : Int) * 1099511627776 * (1832729839843 : Int) = (-366293415709 : Int) * 1099511627776 * (1832729839843 : Int) := rfl
  have hBridge19 : ((q11EdgeS002G015082P08LogDown - (1 : Rat)) / (q11EdgeS002G015082P08LogDown + (1 : Rat))) = N3.frac (-366293415709) (1832729839843) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS002G015082P08LogDown = ((q11EdgeS002G015082P08LogDown - (1 : Rat)) / (q11EdgeS002G015082P08LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS002G015082P08LogDown = N3.frac (-366293415709) (1832729839843) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS002G015082P08LogY = N3.frac (-366293415709) (1832729839843) := rfl
  have hInt23 : (1832729839843 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1832729839843 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-366293415709 : Int) * 1832729839843 = (-366293415709 : Int) * 1832729839843 := rfl
  have hBridge26 : logCoordinate q11EdgeS002G015082P08LogDown = q11EdgeS002G015082P08LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS002G015082P08LogH0 : Rat := ((214523532890476754060679266547029486437760288874475326904623021307254805561563451744717068856316488283547753436315767159523156 : Rat) / 211636079758460468076967605375591739127833199923417054944879018199884411381963406086535352713986802964853134878358470136133255)
def q11EdgeS002G015082P08LogH1 : Rat := ((21520716155958886788268501288872917022320163992998356176582654524220311612566543488438108015322955621 : Rat) / 63007580999721605453816744267154490034083668465748353305049689376108412958492207839803061728991068495)
def q11EdgeS002G015082P08LogH2 : Rat := ((3862158529547103464673842058351481187267535001997931047203529944130164079776 : Rat) / 18758404842725188405953579188561709939007403385407264039093100426386942967255)
def q11EdgeS002G015082P08LogH3 : Rat := ((164681892534675470917803185557905931401071186433065 : Rat) / 1116937824498072850533842684179146980015045730226899)
def q11EdgeS002G015082P08LogH4 : Rat := ((38155423121886329324665268 : Rat) / 332530967919243894596200251)
def q11EdgeS002G015082P08LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS002G015082P08LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS002G015082P08LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS002G015082P08LogP1 : Rat := ((134170866391766287972681 : Rat) / 3358898665850948430264649)
def q11EdgeS002G015082P08LogP2 : Rat := ((18001821388317200407280812615385617557002327761 : Rat) / 11282200247455281318523663476557040202172179093201)
def q11EdgeS002G015082P08LogP3 : Rat := ((2415319972300347803388663745395067765594497238763921694246574575897241 : Rat) / 37895767359040784658492079168811535230317986637186391998167879649266551449)
def q11EdgeS002G015082P08LogP4 : Rat := ((324065573296874616696240703021717169411326586534526583441765368793575453530020205172471273121 : Rat) / 127288042423680011017811604580110080876936703971208794555655938133552349411095369373339518644426401)
def q11EdgeS002G015082P08LogP5 : Rat := ((43480158736986109125808017256484335550790317404453641211597152514609344802630073492788974605197941258141602137607401 : Rat) / 427547635875677713286803243183013614399663030148317282716927309494715982589825062801081520634316773666369969451229232598249)
def q11EdgeS002G015082P08LogP6 : Rat := ((5833770568592952880232146448290455822288986716020079851185836200398183411620222212063005316805496250677149264135018850771412262300191412081 : Rat) / 1436089183730540966741065855239352370732985757762197690985324392899400787467531400237279941456422899586105131814238821120935670532468172476963999601)
theorem q11EdgeS002G015082P08LogH6_exact : hsum (q11EdgeS002G015082P08LogY ^ 2) 6 0 = q11EdgeS002G015082P08LogH6 := by
  have hBridge1 : q11EdgeS002G015082P08LogY = N3.frac (-366293415709) (1832729839843) := rfl
  have hInt2 : (1832729839843 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1832729839843 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3358898665850948430264649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-366293415709 : Int) * (-366293415709 : Int) * (3358898665850948430264649 : Int) = (134170866391766287972681 : Int) * 1832729839843 * 1832729839843 := rfl
  have hBridge6 : (q11EdgeS002G015082P08LogY * q11EdgeS002G015082P08LogY) = N3.frac (134170866391766287972681) (3358898665850948430264649) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G015082P08LogY ^ 2) = (q11EdgeS002G015082P08LogY * q11EdgeS002G015082P08LogY) := pow_two q11EdgeS002G015082P08LogY
  have hBridge8 : (q11EdgeS002G015082P08LogY ^ 2) = N3.frac (134170866391766287972681) (3358898665850948430264649) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G015082P08LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS002G015082P08LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS002G015082P08LogH5_exact : hsum (q11EdgeS002G015082P08LogY ^ 2) 5 1 = q11EdgeS002G015082P08LogH5 := by
  have hBridge1 : q11EdgeS002G015082P08LogY = N3.frac (-366293415709) (1832729839843) := rfl
  have hInt2 : (1832729839843 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1832729839843 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3358898665850948430264649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-366293415709 : Int) * (-366293415709 : Int) * (3358898665850948430264649 : Int) = (134170866391766287972681 : Int) * 1832729839843 * 1832729839843 := rfl
  have hBridge6 : (q11EdgeS002G015082P08LogY * q11EdgeS002G015082P08LogY) = N3.frac (134170866391766287972681) (3358898665850948430264649) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G015082P08LogY ^ 2) = (q11EdgeS002G015082P08LogY * q11EdgeS002G015082P08LogY) := pow_two q11EdgeS002G015082P08LogY
  have hBridge8 : (q11EdgeS002G015082P08LogY ^ 2) = N3.frac (134170866391766287972681) (3358898665850948430264649) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G015082P08LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G015082P08LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (3358898665850948430264649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (134170866391766287972681 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 3358898665850948430264649 * 1 := rfl
  have hBridge23 : ((q11EdgeS002G015082P08LogY ^ 2) * q11EdgeS002G015082P08LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS002G015082P08LogY ^ 2) * q11EdgeS002G015082P08LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS002G015082P08LogY ^ 2) * q11EdgeS002G015082P08LogH6)) = q11EdgeS002G015082P08LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G015082P08LogY ^ 2) 5 0 q11EdgeS002G015082P08LogH6 q11EdgeS002G015082P08LogH5 q11EdgeS002G015082P08LogH6_exact hBridge32
theorem q11EdgeS002G015082P08LogH4_exact : hsum (q11EdgeS002G015082P08LogY ^ 2) 4 2 = q11EdgeS002G015082P08LogH4 := by
  have hBridge1 : q11EdgeS002G015082P08LogY = N3.frac (-366293415709) (1832729839843) := rfl
  have hInt2 : (1832729839843 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1832729839843 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3358898665850948430264649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-366293415709 : Int) * (-366293415709 : Int) * (3358898665850948430264649 : Int) = (134170866391766287972681 : Int) * 1832729839843 * 1832729839843 := rfl
  have hBridge6 : (q11EdgeS002G015082P08LogY * q11EdgeS002G015082P08LogY) = N3.frac (134170866391766287972681) (3358898665850948430264649) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G015082P08LogY ^ 2) = (q11EdgeS002G015082P08LogY * q11EdgeS002G015082P08LogY) := pow_two q11EdgeS002G015082P08LogY
  have hBridge8 : (q11EdgeS002G015082P08LogY ^ 2) = N3.frac (134170866391766287972681) (3358898665850948430264649) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G015082P08LogH4 = N3.frac (38155423121886329324665268) (332530967919243894596200251) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G015082P08LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (3358898665850948430264649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (36947885324360432732911139 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (134170866391766287972681 : Int) * (1 : Int) * (36947885324360432732911139 : Int) = (134170866391766287972681 : Int) * 3358898665850948430264649 * 11 := rfl
  have hBridge23 : ((q11EdgeS002G015082P08LogY ^ 2) * q11EdgeS002G015082P08LogH5) = N3.frac (134170866391766287972681) (36947885324360432732911139) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (36947885324360432732911139 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (332530967919243894596200251 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 36947885324360432732911139 + (134170866391766287972681 : Int) * 9) * (332530967919243894596200251 : Int) = (38155423121886329324665268 : Int) * 9 * 36947885324360432732911139 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS002G015082P08LogY ^ 2) * q11EdgeS002G015082P08LogH5)) = N3.frac (38155423121886329324665268) (332530967919243894596200251) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (332530967919243894596200251 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (332530967919243894596200251 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (38155423121886329324665268 : Int) * 332530967919243894596200251 = (38155423121886329324665268 : Int) * 332530967919243894596200251 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS002G015082P08LogY ^ 2) * q11EdgeS002G015082P08LogH5)) = q11EdgeS002G015082P08LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G015082P08LogY ^ 2) 4 1 q11EdgeS002G015082P08LogH5 q11EdgeS002G015082P08LogH4 q11EdgeS002G015082P08LogH5_exact hBridge32
theorem q11EdgeS002G015082P08LogH3_exact : hsum (q11EdgeS002G015082P08LogY ^ 2) 3 3 = q11EdgeS002G015082P08LogH3 := by
  have hBridge1 : q11EdgeS002G015082P08LogY = N3.frac (-366293415709) (1832729839843) := rfl
  have hInt2 : (1832729839843 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1832729839843 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3358898665850948430264649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-366293415709 : Int) * (-366293415709 : Int) * (3358898665850948430264649 : Int) = (134170866391766287972681 : Int) * 1832729839843 * 1832729839843 := rfl
  have hBridge6 : (q11EdgeS002G015082P08LogY * q11EdgeS002G015082P08LogY) = N3.frac (134170866391766287972681) (3358898665850948430264649) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G015082P08LogY ^ 2) = (q11EdgeS002G015082P08LogY * q11EdgeS002G015082P08LogY) := pow_two q11EdgeS002G015082P08LogY
  have hBridge8 : (q11EdgeS002G015082P08LogY ^ 2) = N3.frac (134170866391766287972681) (3358898665850948430264649) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G015082P08LogH3 = N3.frac (164681892534675470917803185557905931401071186433065) (1116937824498072850533842684179146980015045730226899) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G015082P08LogH4 = N3.frac (38155423121886329324665268) (332530967919243894596200251) := rfl
  have hInt19 : (3358898665850948430264649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (332530967919243894596200251 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1116937824498072850533842684179146980015045730226899 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (134170866391766287972681 : Int) * (38155423121886329324665268 : Int) * (1116937824498072850533842684179146980015045730226899 : Int) = (5119346177807920841539944960884934256064653543508 : Int) * 3358898665850948430264649 * 332530967919243894596200251 := rfl
  have hBridge23 : ((q11EdgeS002G015082P08LogY ^ 2) * q11EdgeS002G015082P08LogH4) = N3.frac (5119346177807920841539944960884934256064653543508) (1116937824498072850533842684179146980015045730226899) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1116937824498072850533842684179146980015045730226899 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1116937824498072850533842684179146980015045730226899 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1116937824498072850533842684179146980015045730226899 + (5119346177807920841539944960884934256064653543508 : Int) * 7) * (1116937824498072850533842684179146980015045730226899 : Int) = (164681892534675470917803185557905931401071186433065 : Int) * 7 * 1116937824498072850533842684179146980015045730226899 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS002G015082P08LogY ^ 2) * q11EdgeS002G015082P08LogH4)) = N3.frac (164681892534675470917803185557905931401071186433065) (1116937824498072850533842684179146980015045730226899) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1116937824498072850533842684179146980015045730226899 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1116937824498072850533842684179146980015045730226899 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (164681892534675470917803185557905931401071186433065 : Int) * 1116937824498072850533842684179146980015045730226899 = (164681892534675470917803185557905931401071186433065 : Int) * 1116937824498072850533842684179146980015045730226899 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS002G015082P08LogY ^ 2) * q11EdgeS002G015082P08LogH4)) = q11EdgeS002G015082P08LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G015082P08LogY ^ 2) 3 2 q11EdgeS002G015082P08LogH4 q11EdgeS002G015082P08LogH3 q11EdgeS002G015082P08LogH4_exact hBridge32
theorem q11EdgeS002G015082P08LogH2_exact : hsum (q11EdgeS002G015082P08LogY ^ 2) 2 4 = q11EdgeS002G015082P08LogH2 := by
  have hBridge1 : q11EdgeS002G015082P08LogY = N3.frac (-366293415709) (1832729839843) := rfl
  have hInt2 : (1832729839843 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1832729839843 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3358898665850948430264649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-366293415709 : Int) * (-366293415709 : Int) * (3358898665850948430264649 : Int) = (134170866391766287972681 : Int) * 1832729839843 * 1832729839843 := rfl
  have hBridge6 : (q11EdgeS002G015082P08LogY * q11EdgeS002G015082P08LogY) = N3.frac (134170866391766287972681) (3358898665850948430264649) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G015082P08LogY ^ 2) = (q11EdgeS002G015082P08LogY * q11EdgeS002G015082P08LogY) := pow_two q11EdgeS002G015082P08LogY
  have hBridge8 : (q11EdgeS002G015082P08LogY ^ 2) = N3.frac (134170866391766287972681) (3358898665850948430264649) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G015082P08LogH2 = N3.frac (3862158529547103464673842058351481187267535001997931047203529944130164079776) (18758404842725188405953579188561709939007403385407264039093100426386942967255) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G015082P08LogH3 = N3.frac (164681892534675470917803185557905931401071186433065) (1116937824498072850533842684179146980015045730226899) := rfl
  have hInt19 : (3358898665850948430264649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1116937824498072850533842684179146980015045730226899 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (3751680968545037681190715837712341987801480677081452807818620085277388593451 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (134170866391766287972681 : Int) * (164681892534675470917803185557905931401071186433065 : Int) * (3751680968545037681190715837712341987801480677081452807818620085277388593451 : Int) = (22095512200413156696625244127827839893210864983295647876981971770555097265 : Int) * 3358898665850948430264649 * 1116937824498072850533842684179146980015045730226899 := rfl
  have hBridge23 : ((q11EdgeS002G015082P08LogY ^ 2) * q11EdgeS002G015082P08LogH3) = N3.frac (22095512200413156696625244127827839893210864983295647876981971770555097265) (3751680968545037681190715837712341987801480677081452807818620085277388593451) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (3751680968545037681190715837712341987801480677081452807818620085277388593451 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (18758404842725188405953579188561709939007403385407264039093100426386942967255 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 3751680968545037681190715837712341987801480677081452807818620085277388593451 + (22095512200413156696625244127827839893210864983295647876981971770555097265 : Int) * 5) * (18758404842725188405953579188561709939007403385407264039093100426386942967255 : Int) = (3862158529547103464673842058351481187267535001997931047203529944130164079776 : Int) * 5 * 3751680968545037681190715837712341987801480677081452807818620085277388593451 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS002G015082P08LogY ^ 2) * q11EdgeS002G015082P08LogH3)) = N3.frac (3862158529547103464673842058351481187267535001997931047203529944130164079776) (18758404842725188405953579188561709939007403385407264039093100426386942967255) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (18758404842725188405953579188561709939007403385407264039093100426386942967255 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (18758404842725188405953579188561709939007403385407264039093100426386942967255 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (3862158529547103464673842058351481187267535001997931047203529944130164079776 : Int) * 18758404842725188405953579188561709939007403385407264039093100426386942967255 = (3862158529547103464673842058351481187267535001997931047203529944130164079776 : Int) * 18758404842725188405953579188561709939007403385407264039093100426386942967255 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS002G015082P08LogY ^ 2) * q11EdgeS002G015082P08LogH3)) = q11EdgeS002G015082P08LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G015082P08LogY ^ 2) 2 3 q11EdgeS002G015082P08LogH3 q11EdgeS002G015082P08LogH2 q11EdgeS002G015082P08LogH3_exact hBridge32
theorem q11EdgeS002G015082P08LogH1_exact : hsum (q11EdgeS002G015082P08LogY ^ 2) 1 5 = q11EdgeS002G015082P08LogH1 := by
  have hBridge1 : q11EdgeS002G015082P08LogY = N3.frac (-366293415709) (1832729839843) := rfl
  have hInt2 : (1832729839843 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1832729839843 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3358898665850948430264649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-366293415709 : Int) * (-366293415709 : Int) * (3358898665850948430264649 : Int) = (134170866391766287972681 : Int) * 1832729839843 * 1832729839843 := rfl
  have hBridge6 : (q11EdgeS002G015082P08LogY * q11EdgeS002G015082P08LogY) = N3.frac (134170866391766287972681) (3358898665850948430264649) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G015082P08LogY ^ 2) = (q11EdgeS002G015082P08LogY * q11EdgeS002G015082P08LogY) := pow_two q11EdgeS002G015082P08LogY
  have hBridge8 : (q11EdgeS002G015082P08LogY ^ 2) = N3.frac (134170866391766287972681) (3358898665850948430264649) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G015082P08LogH1 = N3.frac (21520716155958886788268501288872917022320163992998356176582654524220311612566543488438108015322955621) (63007580999721605453816744267154490034083668465748353305049689376108412958492207839803061728991068495) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G015082P08LogH2 = N3.frac (3862158529547103464673842058351481187267535001997931047203529944130164079776) (18758404842725188405953579188561709939007403385407264039093100426386942967255) := rfl
  have hInt19 : (3358898665850948430264649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (18758404842725188405953579188561709939007403385407264039093100426386942967255 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (63007580999721605453816744267154490034083668465748353305049689376108412958492207839803061728991068495 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (134170866391766287972681 : Int) * (3862158529547103464673842058351481187267535001997931047203529944130164079776 : Int) * (63007580999721605453816744267154490034083668465748353305049689376108412958492207839803061728991068495 : Int) = (518189156051684970329586533154753677625607837748905074899424732184173959735807541837087438992599456 : Int) * 3358898665850948430264649 * 18758404842725188405953579188561709939007403385407264039093100426386942967255 := rfl
  have hBridge23 : ((q11EdgeS002G015082P08LogY ^ 2) * q11EdgeS002G015082P08LogH2) = N3.frac (518189156051684970329586533154753677625607837748905074899424732184173959735807541837087438992599456) (63007580999721605453816744267154490034083668465748353305049689376108412958492207839803061728991068495) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (63007580999721605453816744267154490034083668465748353305049689376108412958492207839803061728991068495 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (63007580999721605453816744267154490034083668465748353305049689376108412958492207839803061728991068495 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 63007580999721605453816744267154490034083668465748353305049689376108412958492207839803061728991068495 + (518189156051684970329586533154753677625607837748905074899424732184173959735807541837087438992599456 : Int) * 3) * (63007580999721605453816744267154490034083668465748353305049689376108412958492207839803061728991068495 : Int) = (21520716155958886788268501288872917022320163992998356176582654524220311612566543488438108015322955621 : Int) * 3 * 63007580999721605453816744267154490034083668465748353305049689376108412958492207839803061728991068495 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS002G015082P08LogY ^ 2) * q11EdgeS002G015082P08LogH2)) = N3.frac (21520716155958886788268501288872917022320163992998356176582654524220311612566543488438108015322955621) (63007580999721605453816744267154490034083668465748353305049689376108412958492207839803061728991068495) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (63007580999721605453816744267154490034083668465748353305049689376108412958492207839803061728991068495 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (63007580999721605453816744267154490034083668465748353305049689376108412958492207839803061728991068495 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (21520716155958886788268501288872917022320163992998356176582654524220311612566543488438108015322955621 : Int) * 63007580999721605453816744267154490034083668465748353305049689376108412958492207839803061728991068495 = (21520716155958886788268501288872917022320163992998356176582654524220311612566543488438108015322955621 : Int) * 63007580999721605453816744267154490034083668465748353305049689376108412958492207839803061728991068495 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS002G015082P08LogY ^ 2) * q11EdgeS002G015082P08LogH2)) = q11EdgeS002G015082P08LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G015082P08LogY ^ 2) 1 4 q11EdgeS002G015082P08LogH2 q11EdgeS002G015082P08LogH1 q11EdgeS002G015082P08LogH2_exact hBridge32
theorem q11EdgeS002G015082P08LogH0_exact : hsum (q11EdgeS002G015082P08LogY ^ 2) 0 6 = q11EdgeS002G015082P08LogH0 := by
  have hBridge1 : q11EdgeS002G015082P08LogY = N3.frac (-366293415709) (1832729839843) := rfl
  have hInt2 : (1832729839843 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1832729839843 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3358898665850948430264649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-366293415709 : Int) * (-366293415709 : Int) * (3358898665850948430264649 : Int) = (134170866391766287972681 : Int) * 1832729839843 * 1832729839843 := rfl
  have hBridge6 : (q11EdgeS002G015082P08LogY * q11EdgeS002G015082P08LogY) = N3.frac (134170866391766287972681) (3358898665850948430264649) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G015082P08LogY ^ 2) = (q11EdgeS002G015082P08LogY * q11EdgeS002G015082P08LogY) := pow_two q11EdgeS002G015082P08LogY
  have hBridge8 : (q11EdgeS002G015082P08LogY ^ 2) = N3.frac (134170866391766287972681) (3358898665850948430264649) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G015082P08LogH0 = N3.frac (214523532890476754060679266547029486437760288874475326904623021307254805561563451744717068856316488283547753436315767159523156) (211636079758460468076967605375591739127833199923417054944879018199884411381963406086535352713986802964853134878358470136133255) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G015082P08LogH1 = N3.frac (21520716155958886788268501288872917022320163992998356176582654524220311612566543488438108015322955621) (63007580999721605453816744267154490034083668465748353305049689376108412958492207839803061728991068495) := rfl
  have hInt19 : (3358898665850948430264649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (63007580999721605453816744267154490034083668465748353305049689376108412958492207839803061728991068495 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (211636079758460468076967605375591739127833199923417054944879018199884411381963406086535352713986802964853134878358470136133255 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (134170866391766287972681 : Int) * (21520716155958886788268501288872917022320163992998356176582654524220311612566543488438108015322955621 : Int) * (211636079758460468076967605375591739127833199923417054944879018199884411381963406086535352713986802964853134878358470136133255 : Int) = (2887453132016285983711661171437747309927088951058271959744003107370394179600045658181716142329685318694618557957297023389901 : Int) * 3358898665850948430264649 * 63007580999721605453816744267154490034083668465748353305049689376108412958492207839803061728991068495 := rfl
  have hBridge23 : ((q11EdgeS002G015082P08LogY ^ 2) * q11EdgeS002G015082P08LogH1) = N3.frac (2887453132016285983711661171437747309927088951058271959744003107370394179600045658181716142329685318694618557957297023389901) (211636079758460468076967605375591739127833199923417054944879018199884411381963406086535352713986802964853134878358470136133255) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (211636079758460468076967605375591739127833199923417054944879018199884411381963406086535352713986802964853134878358470136133255 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (211636079758460468076967605375591739127833199923417054944879018199884411381963406086535352713986802964853134878358470136133255 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 211636079758460468076967605375591739127833199923417054944879018199884411381963406086535352713986802964853134878358470136133255 + (2887453132016285983711661171437747309927088951058271959744003107370394179600045658181716142329685318694618557957297023389901 : Int) * 1) * (211636079758460468076967605375591739127833199923417054944879018199884411381963406086535352713986802964853134878358470136133255 : Int) = (214523532890476754060679266547029486437760288874475326904623021307254805561563451744717068856316488283547753436315767159523156 : Int) * 1 * 211636079758460468076967605375591739127833199923417054944879018199884411381963406086535352713986802964853134878358470136133255 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS002G015082P08LogY ^ 2) * q11EdgeS002G015082P08LogH1)) = N3.frac (214523532890476754060679266547029486437760288874475326904623021307254805561563451744717068856316488283547753436315767159523156) (211636079758460468076967605375591739127833199923417054944879018199884411381963406086535352713986802964853134878358470136133255) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (211636079758460468076967605375591739127833199923417054944879018199884411381963406086535352713986802964853134878358470136133255 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (211636079758460468076967605375591739127833199923417054944879018199884411381963406086535352713986802964853134878358470136133255 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (214523532890476754060679266547029486437760288874475326904623021307254805561563451744717068856316488283547753436315767159523156 : Int) * 211636079758460468076967605375591739127833199923417054944879018199884411381963406086535352713986802964853134878358470136133255 = (214523532890476754060679266547029486437760288874475326904623021307254805561563451744717068856316488283547753436315767159523156 : Int) * 211636079758460468076967605375591739127833199923417054944879018199884411381963406086535352713986802964853134878358470136133255 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS002G015082P08LogY ^ 2) * q11EdgeS002G015082P08LogH1)) = q11EdgeS002G015082P08LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G015082P08LogY ^ 2) 0 5 q11EdgeS002G015082P08LogH1 q11EdgeS002G015082P08LogH0 q11EdgeS002G015082P08LogH1_exact hBridge32
theorem q11EdgeS002G015082P08LogP0_exact : (q11EdgeS002G015082P08LogY ^ 2) ^ (0 : Nat) = q11EdgeS002G015082P08LogP0 := by
  have hBridge1 : q11EdgeS002G015082P08LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS002G015082P08LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS002G015082P08LogP1_exact : (q11EdgeS002G015082P08LogY ^ 2) ^ (1 : Nat) = q11EdgeS002G015082P08LogP1 := by
  have hBridge1 : q11EdgeS002G015082P08LogP1 = N3.frac (134170866391766287972681) (3358898665850948430264649) := rfl
  have hBridge2 : q11EdgeS002G015082P08LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS002G015082P08LogY = N3.frac (-366293415709) (1832729839843) := rfl
  have hInt4 : (1832729839843 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1832729839843 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3358898665850948430264649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-366293415709 : Int) * (-366293415709 : Int) * (3358898665850948430264649 : Int) = (134170866391766287972681 : Int) * 1832729839843 * 1832729839843 := rfl
  have hBridge8 : (q11EdgeS002G015082P08LogY * q11EdgeS002G015082P08LogY) = N3.frac (134170866391766287972681) (3358898665850948430264649) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G015082P08LogY ^ 2) = (q11EdgeS002G015082P08LogY * q11EdgeS002G015082P08LogY) := pow_two q11EdgeS002G015082P08LogY
  have hBridge10 : (q11EdgeS002G015082P08LogY ^ 2) = N3.frac (134170866391766287972681) (3358898665850948430264649) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3358898665850948430264649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (3358898665850948430264649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (134170866391766287972681 : Int) * (3358898665850948430264649 : Int) = (134170866391766287972681 : Int) * 1 * 3358898665850948430264649 := rfl
  have hBridge15 : (q11EdgeS002G015082P08LogP0 * (q11EdgeS002G015082P08LogY ^ 2)) = N3.frac (134170866391766287972681) (3358898665850948430264649) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (3358898665850948430264649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (3358898665850948430264649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (134170866391766287972681 : Int) * 3358898665850948430264649 = (134170866391766287972681 : Int) * 3358898665850948430264649 := rfl
  have hBridge19 : (q11EdgeS002G015082P08LogP0 * (q11EdgeS002G015082P08LogY ^ 2)) = q11EdgeS002G015082P08LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G015082P08LogY ^ 2) 0 q11EdgeS002G015082P08LogP0 q11EdgeS002G015082P08LogP1 q11EdgeS002G015082P08LogP0_exact hBridge19
theorem q11EdgeS002G015082P08LogP2_exact : (q11EdgeS002G015082P08LogY ^ 2) ^ (2 : Nat) = q11EdgeS002G015082P08LogP2 := by
  have hBridge1 : q11EdgeS002G015082P08LogP2 = N3.frac (18001821388317200407280812615385617557002327761) (11282200247455281318523663476557040202172179093201) := rfl
  have hBridge2 : q11EdgeS002G015082P08LogP1 = N3.frac (134170866391766287972681) (3358898665850948430264649) := rfl
  have hBridge3 : q11EdgeS002G015082P08LogY = N3.frac (-366293415709) (1832729839843) := rfl
  have hInt4 : (1832729839843 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1832729839843 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3358898665850948430264649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-366293415709 : Int) * (-366293415709 : Int) * (3358898665850948430264649 : Int) = (134170866391766287972681 : Int) * 1832729839843 * 1832729839843 := rfl
  have hBridge8 : (q11EdgeS002G015082P08LogY * q11EdgeS002G015082P08LogY) = N3.frac (134170866391766287972681) (3358898665850948430264649) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G015082P08LogY ^ 2) = (q11EdgeS002G015082P08LogY * q11EdgeS002G015082P08LogY) := pow_two q11EdgeS002G015082P08LogY
  have hBridge10 : (q11EdgeS002G015082P08LogY ^ 2) = N3.frac (134170866391766287972681) (3358898665850948430264649) := hBridge9.trans hBridge8
  have hInt11 : (3358898665850948430264649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3358898665850948430264649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (11282200247455281318523663476557040202172179093201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (134170866391766287972681 : Int) * (134170866391766287972681 : Int) * (11282200247455281318523663476557040202172179093201 : Int) = (18001821388317200407280812615385617557002327761 : Int) * 3358898665850948430264649 * 3358898665850948430264649 := rfl
  have hBridge15 : (q11EdgeS002G015082P08LogP1 * (q11EdgeS002G015082P08LogY ^ 2)) = N3.frac (18001821388317200407280812615385617557002327761) (11282200247455281318523663476557040202172179093201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (11282200247455281318523663476557040202172179093201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (11282200247455281318523663476557040202172179093201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (18001821388317200407280812615385617557002327761 : Int) * 11282200247455281318523663476557040202172179093201 = (18001821388317200407280812615385617557002327761 : Int) * 11282200247455281318523663476557040202172179093201 := rfl
  have hBridge19 : (q11EdgeS002G015082P08LogP1 * (q11EdgeS002G015082P08LogY ^ 2)) = q11EdgeS002G015082P08LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G015082P08LogY ^ 2) 1 q11EdgeS002G015082P08LogP1 q11EdgeS002G015082P08LogP2 q11EdgeS002G015082P08LogP1_exact hBridge19
theorem q11EdgeS002G015082P08LogP3_exact : (q11EdgeS002G015082P08LogY ^ 2) ^ (3 : Nat) = q11EdgeS002G015082P08LogP3 := by
  have hBridge1 : q11EdgeS002G015082P08LogP3 = N3.frac (2415319972300347803388663745395067765594497238763921694246574575897241) (37895767359040784658492079168811535230317986637186391998167879649266551449) := rfl
  have hBridge2 : q11EdgeS002G015082P08LogP2 = N3.frac (18001821388317200407280812615385617557002327761) (11282200247455281318523663476557040202172179093201) := rfl
  have hBridge3 : q11EdgeS002G015082P08LogY = N3.frac (-366293415709) (1832729839843) := rfl
  have hInt4 : (1832729839843 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1832729839843 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3358898665850948430264649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-366293415709 : Int) * (-366293415709 : Int) * (3358898665850948430264649 : Int) = (134170866391766287972681 : Int) * 1832729839843 * 1832729839843 := rfl
  have hBridge8 : (q11EdgeS002G015082P08LogY * q11EdgeS002G015082P08LogY) = N3.frac (134170866391766287972681) (3358898665850948430264649) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G015082P08LogY ^ 2) = (q11EdgeS002G015082P08LogY * q11EdgeS002G015082P08LogY) := pow_two q11EdgeS002G015082P08LogY
  have hBridge10 : (q11EdgeS002G015082P08LogY ^ 2) = N3.frac (134170866391766287972681) (3358898665850948430264649) := hBridge9.trans hBridge8
  have hInt11 : (11282200247455281318523663476557040202172179093201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3358898665850948430264649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (37895767359040784658492079168811535230317986637186391998167879649266551449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (18001821388317200407280812615385617557002327761 : Int) * (134170866391766287972681 : Int) * (37895767359040784658492079168811535230317986637186391998167879649266551449 : Int) = (2415319972300347803388663745395067765594497238763921694246574575897241 : Int) * 11282200247455281318523663476557040202172179093201 * 3358898665850948430264649 := rfl
  have hBridge15 : (q11EdgeS002G015082P08LogP2 * (q11EdgeS002G015082P08LogY ^ 2)) = N3.frac (2415319972300347803388663745395067765594497238763921694246574575897241) (37895767359040784658492079168811535230317986637186391998167879649266551449) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (37895767359040784658492079168811535230317986637186391998167879649266551449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (37895767359040784658492079168811535230317986637186391998167879649266551449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (2415319972300347803388663745395067765594497238763921694246574575897241 : Int) * 37895767359040784658492079168811535230317986637186391998167879649266551449 = (2415319972300347803388663745395067765594497238763921694246574575897241 : Int) * 37895767359040784658492079168811535230317986637186391998167879649266551449 := rfl
  have hBridge19 : (q11EdgeS002G015082P08LogP2 * (q11EdgeS002G015082P08LogY ^ 2)) = q11EdgeS002G015082P08LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G015082P08LogY ^ 2) 2 q11EdgeS002G015082P08LogP2 q11EdgeS002G015082P08LogP3 q11EdgeS002G015082P08LogP2_exact hBridge19
theorem q11EdgeS002G015082P08LogP4_exact : (q11EdgeS002G015082P08LogY ^ 2) ^ (4 : Nat) = q11EdgeS002G015082P08LogP4 := by
  have hBridge1 : q11EdgeS002G015082P08LogP4 = N3.frac (324065573296874616696240703021717169411326586534526583441765368793575453530020205172471273121) (127288042423680011017811604580110080876936703971208794555655938133552349411095369373339518644426401) := rfl
  have hBridge2 : q11EdgeS002G015082P08LogP3 = N3.frac (2415319972300347803388663745395067765594497238763921694246574575897241) (37895767359040784658492079168811535230317986637186391998167879649266551449) := rfl
  have hBridge3 : q11EdgeS002G015082P08LogY = N3.frac (-366293415709) (1832729839843) := rfl
  have hInt4 : (1832729839843 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1832729839843 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3358898665850948430264649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-366293415709 : Int) * (-366293415709 : Int) * (3358898665850948430264649 : Int) = (134170866391766287972681 : Int) * 1832729839843 * 1832729839843 := rfl
  have hBridge8 : (q11EdgeS002G015082P08LogY * q11EdgeS002G015082P08LogY) = N3.frac (134170866391766287972681) (3358898665850948430264649) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G015082P08LogY ^ 2) = (q11EdgeS002G015082P08LogY * q11EdgeS002G015082P08LogY) := pow_two q11EdgeS002G015082P08LogY
  have hBridge10 : (q11EdgeS002G015082P08LogY ^ 2) = N3.frac (134170866391766287972681) (3358898665850948430264649) := hBridge9.trans hBridge8
  have hInt11 : (37895767359040784658492079168811535230317986637186391998167879649266551449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3358898665850948430264649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (127288042423680011017811604580110080876936703971208794555655938133552349411095369373339518644426401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (2415319972300347803388663745395067765594497238763921694246574575897241 : Int) * (134170866391766287972681 : Int) * (127288042423680011017811604580110080876936703971208794555655938133552349411095369373339518644426401 : Int) = (324065573296874616696240703021717169411326586534526583441765368793575453530020205172471273121 : Int) * 37895767359040784658492079168811535230317986637186391998167879649266551449 * 3358898665850948430264649 := rfl
  have hBridge15 : (q11EdgeS002G015082P08LogP3 * (q11EdgeS002G015082P08LogY ^ 2)) = N3.frac (324065573296874616696240703021717169411326586534526583441765368793575453530020205172471273121) (127288042423680011017811604580110080876936703971208794555655938133552349411095369373339518644426401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (127288042423680011017811604580110080876936703971208794555655938133552349411095369373339518644426401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (127288042423680011017811604580110080876936703971208794555655938133552349411095369373339518644426401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (324065573296874616696240703021717169411326586534526583441765368793575453530020205172471273121 : Int) * 127288042423680011017811604580110080876936703971208794555655938133552349411095369373339518644426401 = (324065573296874616696240703021717169411326586534526583441765368793575453530020205172471273121 : Int) * 127288042423680011017811604580110080876936703971208794555655938133552349411095369373339518644426401 := rfl
  have hBridge19 : (q11EdgeS002G015082P08LogP3 * (q11EdgeS002G015082P08LogY ^ 2)) = q11EdgeS002G015082P08LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G015082P08LogY ^ 2) 3 q11EdgeS002G015082P08LogP3 q11EdgeS002G015082P08LogP4 q11EdgeS002G015082P08LogP3_exact hBridge19
theorem q11EdgeS002G015082P08LogP5_exact : (q11EdgeS002G015082P08LogY ^ 2) ^ (5 : Nat) = q11EdgeS002G015082P08LogP5 := by
  have hBridge1 : q11EdgeS002G015082P08LogP5 = N3.frac (43480158736986109125808017256484335550790317404453641211597152514609344802630073492788974605197941258141602137607401) (427547635875677713286803243183013614399663030148317282716927309494715982589825062801081520634316773666369969451229232598249) := rfl
  have hBridge2 : q11EdgeS002G015082P08LogP4 = N3.frac (324065573296874616696240703021717169411326586534526583441765368793575453530020205172471273121) (127288042423680011017811604580110080876936703971208794555655938133552349411095369373339518644426401) := rfl
  have hBridge3 : q11EdgeS002G015082P08LogY = N3.frac (-366293415709) (1832729839843) := rfl
  have hInt4 : (1832729839843 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1832729839843 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3358898665850948430264649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-366293415709 : Int) * (-366293415709 : Int) * (3358898665850948430264649 : Int) = (134170866391766287972681 : Int) * 1832729839843 * 1832729839843 := rfl
  have hBridge8 : (q11EdgeS002G015082P08LogY * q11EdgeS002G015082P08LogY) = N3.frac (134170866391766287972681) (3358898665850948430264649) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G015082P08LogY ^ 2) = (q11EdgeS002G015082P08LogY * q11EdgeS002G015082P08LogY) := pow_two q11EdgeS002G015082P08LogY
  have hBridge10 : (q11EdgeS002G015082P08LogY ^ 2) = N3.frac (134170866391766287972681) (3358898665850948430264649) := hBridge9.trans hBridge8
  have hInt11 : (127288042423680011017811604580110080876936703971208794555655938133552349411095369373339518644426401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3358898665850948430264649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (427547635875677713286803243183013614399663030148317282716927309494715982589825062801081520634316773666369969451229232598249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (324065573296874616696240703021717169411326586534526583441765368793575453530020205172471273121 : Int) * (134170866391766287972681 : Int) * (427547635875677713286803243183013614399663030148317282716927309494715982589825062801081520634316773666369969451229232598249 : Int) = (43480158736986109125808017256484335550790317404453641211597152514609344802630073492788974605197941258141602137607401 : Int) * 127288042423680011017811604580110080876936703971208794555655938133552349411095369373339518644426401 * 3358898665850948430264649 := rfl
  have hBridge15 : (q11EdgeS002G015082P08LogP4 * (q11EdgeS002G015082P08LogY ^ 2)) = N3.frac (43480158736986109125808017256484335550790317404453641211597152514609344802630073492788974605197941258141602137607401) (427547635875677713286803243183013614399663030148317282716927309494715982589825062801081520634316773666369969451229232598249) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (427547635875677713286803243183013614399663030148317282716927309494715982589825062801081520634316773666369969451229232598249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (427547635875677713286803243183013614399663030148317282716927309494715982589825062801081520634316773666369969451229232598249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (43480158736986109125808017256484335550790317404453641211597152514609344802630073492788974605197941258141602137607401 : Int) * 427547635875677713286803243183013614399663030148317282716927309494715982589825062801081520634316773666369969451229232598249 = (43480158736986109125808017256484335550790317404453641211597152514609344802630073492788974605197941258141602137607401 : Int) * 427547635875677713286803243183013614399663030148317282716927309494715982589825062801081520634316773666369969451229232598249 := rfl
  have hBridge19 : (q11EdgeS002G015082P08LogP4 * (q11EdgeS002G015082P08LogY ^ 2)) = q11EdgeS002G015082P08LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G015082P08LogY ^ 2) 4 q11EdgeS002G015082P08LogP4 q11EdgeS002G015082P08LogP5 q11EdgeS002G015082P08LogP4_exact hBridge19
theorem q11EdgeS002G015082P08LogP6_exact : (q11EdgeS002G015082P08LogY ^ 2) ^ (6 : Nat) = q11EdgeS002G015082P08LogP6 := by
  have hBridge1 : q11EdgeS002G015082P08LogP6 = N3.frac (5833770568592952880232146448290455822288986716020079851185836200398183411620222212063005316805496250677149264135018850771412262300191412081) (1436089183730540966741065855239352370732985757762197690985324392899400787467531400237279941456422899586105131814238821120935670532468172476963999601) := rfl
  have hBridge2 : q11EdgeS002G015082P08LogP5 = N3.frac (43480158736986109125808017256484335550790317404453641211597152514609344802630073492788974605197941258141602137607401) (427547635875677713286803243183013614399663030148317282716927309494715982589825062801081520634316773666369969451229232598249) := rfl
  have hBridge3 : q11EdgeS002G015082P08LogY = N3.frac (-366293415709) (1832729839843) := rfl
  have hInt4 : (1832729839843 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1832729839843 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3358898665850948430264649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-366293415709 : Int) * (-366293415709 : Int) * (3358898665850948430264649 : Int) = (134170866391766287972681 : Int) * 1832729839843 * 1832729839843 := rfl
  have hBridge8 : (q11EdgeS002G015082P08LogY * q11EdgeS002G015082P08LogY) = N3.frac (134170866391766287972681) (3358898665850948430264649) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G015082P08LogY ^ 2) = (q11EdgeS002G015082P08LogY * q11EdgeS002G015082P08LogY) := pow_two q11EdgeS002G015082P08LogY
  have hBridge10 : (q11EdgeS002G015082P08LogY ^ 2) = N3.frac (134170866391766287972681) (3358898665850948430264649) := hBridge9.trans hBridge8
  have hInt11 : (427547635875677713286803243183013614399663030148317282716927309494715982589825062801081520634316773666369969451229232598249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3358898665850948430264649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1436089183730540966741065855239352370732985757762197690985324392899400787467531400237279941456422899586105131814238821120935670532468172476963999601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (43480158736986109125808017256484335550790317404453641211597152514609344802630073492788974605197941258141602137607401 : Int) * (134170866391766287972681 : Int) * (1436089183730540966741065855239352370732985757762197690985324392899400787467531400237279941456422899586105131814238821120935670532468172476963999601 : Int) = (5833770568592952880232146448290455822288986716020079851185836200398183411620222212063005316805496250677149264135018850771412262300191412081 : Int) * 427547635875677713286803243183013614399663030148317282716927309494715982589825062801081520634316773666369969451229232598249 * 3358898665850948430264649 := rfl
  have hBridge15 : (q11EdgeS002G015082P08LogP5 * (q11EdgeS002G015082P08LogY ^ 2)) = N3.frac (5833770568592952880232146448290455822288986716020079851185836200398183411620222212063005316805496250677149264135018850771412262300191412081) (1436089183730540966741065855239352370732985757762197690985324392899400787467531400237279941456422899586105131814238821120935670532468172476963999601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1436089183730540966741065855239352370732985757762197690985324392899400787467531400237279941456422899586105131814238821120935670532468172476963999601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1436089183730540966741065855239352370732985757762197690985324392899400787467531400237279941456422899586105131814238821120935670532468172476963999601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (5833770568592952880232146448290455822288986716020079851185836200398183411620222212063005316805496250677149264135018850771412262300191412081 : Int) * 1436089183730540966741065855239352370732985757762197690985324392899400787467531400237279941456422899586105131814238821120935670532468172476963999601 = (5833770568592952880232146448290455822288986716020079851185836200398183411620222212063005316805496250677149264135018850771412262300191412081 : Int) * 1436089183730540966741065855239352370732985757762197690985324392899400787467531400237279941456422899586105131814238821120935670532468172476963999601 := rfl
  have hBridge19 : (q11EdgeS002G015082P08LogP5 * (q11EdgeS002G015082P08LogY ^ 2)) = q11EdgeS002G015082P08LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G015082P08LogY ^ 2) 5 q11EdgeS002G015082P08LogP5 q11EdgeS002G015082P08LogP6 q11EdgeS002G015082P08LogP5_exact hBridge19
def q11EdgeS002G015082P08LogPositive : QI := ⟨((158312713529 : Rat) / 549755813888), ((79156357695 : Rat) / 274877906944)⟩
theorem q11EdgeS002G015082P08LogPositive_exact : logPos q11EdgeS002G015082P08LogArgument q11EdgeS002G015082P08LogK = q11EdgeS002G015082P08LogPositive := by
  refine q11LogPos082_exact q11EdgeS002G015082P08LogArgument q11EdgeS002G015082P08LogK q11EdgeS002G015082P08LogDown q11EdgeS002G015082P08LogUp q11EdgeS002G015082P08LogY q11EdgeS002G015082P08LogH0 q11EdgeS002G015082P08LogP6 q11EdgeS002G015082P08LogPositive
    q11EdgeS002G015082P08LogDown_exact q11EdgeS002G015082P08LogUp_exact q11EdgeS002G015082P08LogY_exact q11EdgeS002G015082P08LogH0_exact q11EdgeS002G015082P08LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G015082P08LogDown = N3.frac (733218212067) (1099511627776) := rfl
  have hBridge5 : q11EdgeS002G015082P08LogUp = N3.frac (183304553017) (274877906944) := rfl
  have hBridge6 : q11EdgeS002G015082P08LogY = N3.frac (-366293415709) (1832729839843) := rfl
  have hBridge7 : q11EdgeS002G015082P08LogH0 = N3.frac (214523532890476754060679266547029486437760288874475326904623021307254805561563451744717068856316488283547753436315767159523156) (211636079758460468076967605375591739127833199923417054944879018199884411381963406086535352713986802964853134878358470136133255) := rfl
  have hBridge8 : q11EdgeS002G015082P08LogP6 = N3.frac (5833770568592952880232146448290455822288986716020079851185836200398183411620222212063005316805496250677149264135018850771412262300191412081) (1436089183730540966741065855239352370732985757762197690985324392899400787467531400237279941456422899586105131814238821120935670532468172476963999601) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt11 : (0 : Int) * 1099511627776 < (733218212067 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 733218212066 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS002G015082P08LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1832729839843 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1832729839842 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-366293415709 : Int) * 1 < (0 : Int) * 1832729839843 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 366293415708 rfl
  have hBridge16 : q11EdgeS002G015082P08LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS002G015082P08LogY) = N3.frac (366293415709) (1832729839843) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-366293415709) (1832729839843))
  have hInt18 : (1832729839843 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (211636079758460468076967605375591739127833199923417054944879018199884411381963406086535352713986802964853134878358470136133255 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (387871758560723627782947653597107473913107576999262338974422854218485239433178119535862708378262548783790883443630396259337998843456278965 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-366293415709 : Int) * (214523532890476754060679266547029486437760288874475326904623021307254805561563451744717068856316488283547753436315767159523156 : Int) * (387871758560723627782947653597107473913107576999262338974422854218485239433178119535862708378262548783790883443630396259337998843456278965 : Int) = (-78578557612414736042349344392228288674827307047590118637138752537629849111149726621908610647174712633316585114801444557554465498919657604 : Int) * 1832729839843 * 211636079758460468076967605375591739127833199923417054944879018199884411381963406086535352713986802964853134878358470136133255 := rfl
  have hBridge22 : (q11EdgeS002G015082P08LogY * q11EdgeS002G015082P08LogH0) = N3.frac (-78578557612414736042349344392228288674827307047590118637138752537629849111149726621908610647174712633316585114801444557554465498919657604) (387871758560723627782947653597107473913107576999262338974422854218485239433178119535862708378262548783790883443630396259337998843456278965) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (387871758560723627782947653597107473913107576999262338974422854218485239433178119535862708378262548783790883443630396259337998843456278965 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (387871758560723627782947653597107473913107576999262338974422854218485239433178119535862708378262548783790883443630396259337998843456278965 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-78578557612414736042349344392228288674827307047590118637138752537629849111149726621908610647174712633316585114801444557554465498919657604 : Int) * (387871758560723627782947653597107473913107576999262338974422854218485239433178119535862708378262548783790883443630396259337998843456278965 : Int) = (-157157115224829472084698688784456577349654614095180237274277505075259698222299453243817221294349425266633170229602889115108930997839315208 : Int) * 1 * 387871758560723627782947653597107473913107576999262338974422854218485239433178119535862708378262548783790883443630396259337998843456278965 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS002G015082P08LogY * q11EdgeS002G015082P08LogH0)) = N3.frac (-157157115224829472084698688784456577349654614095180237274277505075259698222299453243817221294349425266633170229602889115108930997839315208) (387871758560723627782947653597107473913107576999262338974422854218485239433178119535862708378262548783790883443630396259337998843456278965) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (1832729839843 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1436089183730540966741065855239352370732985757762197690985324392899400787467531400237279941456422899586105131814238821120935670532468172476963999601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (2631963499698738947243104014523934092844507348340712568279237979461920011626036904719443599303386356922120129218070318659925557189276208275201131595617445902643 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (366293415709 : Int) * (5833770568592952880232146448290455822288986716020079851185836200398183411620222212063005316805496250677149264135018850771412262300191412081 : Int) * (2631963499698738947243104014523934092844507348340712568279237979461920011626036904719443599303386356922120129218070318659925557189276208275201131595617445902643 : Int) = (2136871748032547788566722507409023806890799239103521838921788355965232827721033915954149961008512882045325908154851904210164347127744161455657457780429 : Int) * 1832729839843 * 1436089183730540966741065855239352370732985757762197690985324392899400787467531400237279941456422899586105131814238821120935670532468172476963999601 := rfl
  have hBridge32 : ((-q11EdgeS002G015082P08LogY) * q11EdgeS002G015082P08LogP6) = N3.frac (2136871748032547788566722507409023806890799239103521838921788355965232827721033915954149961008512882045325908154851904210164347127744161455657457780429) (2631963499698738947243104014523934092844507348340712568279237979461920011626036904719443599303386356922120129218070318659925557189276208275201131595617445902643) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (1832729839843 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1832729839843 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (3358898665850948430264649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-366293415709 : Int) * (-366293415709 : Int) * (3358898665850948430264649 : Int) = (134170866391766287972681 : Int) * 1832729839843 * 1832729839843 := rfl
  have hBridge37 : (q11EdgeS002G015082P08LogY * q11EdgeS002G015082P08LogY) = N3.frac (134170866391766287972681) (3358898665850948430264649) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS002G015082P08LogY ^ 2) = (q11EdgeS002G015082P08LogY * q11EdgeS002G015082P08LogY) := pow_two q11EdgeS002G015082P08LogY
  have hBridge39 : (q11EdgeS002G015082P08LogY ^ 2) = N3.frac (134170866391766287972681) (3358898665850948430264649) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (3358898665850948430264649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (3358898665850948430264649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 3358898665850948430264649 - (134170866391766287972681 : Int) * 1) * (3358898665850948430264649 : Int) = (3224727799459182142291968 : Int) * 1 * 3358898665850948430264649 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS002G015082P08LogY ^ 2)) = N3.frac (3224727799459182142291968) (3358898665850948430264649) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (2631963499698738947243104014523934092844507348340712568279237979461920011626036904719443599303386356922120129218070318659925557189276208275201131595617445902643 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (3358898665850948430264649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (2526829984759364640602557759182336945307860180662877577799991786365252459132974879039623729975048650180571331458886749256358093889827881546490144928938355326976 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (3224727799459182142291968 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (2136871748032547788566722507409023806890799239103521838921788355965232827721033915954149961008512882045325908154851904210164347127744161455657457780429 : Int) * 3358898665850948430264649 * (2526829984759364640602557759182336945307860180662877577799991786365252459132974879039623729975048650180571331458886749256358093889827881546490144928938355326976 : Int) = (2136871748032547788566722507409023806890799239103521838921788355965232827721033915954149961008512882045325908154851904210164347127744161455657457780429 : Int) * 2631963499698738947243104014523934092844507348340712568279237979461920011626036904719443599303386356922120129218070318659925557189276208275201131595617445902643 * (3224727799459182142291968 : Int) := rfl
  have hBridge50 : (((-q11EdgeS002G015082P08LogY) * q11EdgeS002G015082P08LogP6) / ((1 : Rat) - (q11EdgeS002G015082P08LogY ^ 2))) = N3.frac (2136871748032547788566722507409023806890799239103521838921788355965232827721033915954149961008512882045325908154851904210164347127744161455657457780429) (2526829984759364640602557759182336945307860180662877577799991786365252459132974879039623729975048650180571331458886749256358093889827881546490144928938355326976) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (2526829984759364640602557759182336945307860180662877577799991786365252459132974879039623729975048650180571331458886749256358093889827881546490144928938355326976 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (1263414992379682320301278879591168472653930090331438788899995893182626229566487439519811864987524325090285665729443374628179046944913940773245072464469177663488 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (2136871748032547788566722507409023806890799239103521838921788355965232827721033915954149961008512882045325908154851904210164347127744161455657457780429 : Int) * (1263414992379682320301278879591168472653930090331438788899995893182626229566487439519811864987524325090285665729443374628179046944913940773245072464469177663488 : Int) = (2136871748032547788566722507409023806890799239103521838921788355965232827721033915954149961008512882045325908154851904210164347127744161455657457780429 : Int) * 1 * 2526829984759364640602557759182336945307860180662877577799991786365252459132974879039623729975048650180571331458886749256358093889827881546490144928938355326976 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS002G015082P08LogY) * q11EdgeS002G015082P08LogP6) / ((1 : Rat) - (q11EdgeS002G015082P08LogY ^ 2)))) = N3.frac (2136871748032547788566722507409023806890799239103521838921788355965232827721033915954149961008512882045325908154851904210164347127744161455657457780429) (1263414992379682320301278879591168472653930090331438788899995893182626229566487439519811864987524325090285665729443374628179046944913940773245072464469177663488) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge61 : (q11EdgeS002G015082P08LogK : Rat) = (1 : Rat) := by simp only [q11EdgeS002G015082P08LogK, Int.cast_ofNat, Int.cast_one]
  have hBridge62 : (q11EdgeS002G015082P08LogK : Rat) = N3.frac (1) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (1 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS002G015082P08LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((183304553017 : Int) * 1099511627776 - (733218212067 : Int) * 274877906944) * (1099511627776 : Int) = (1 : Int) * 274877906944 * 1099511627776 := rfl
  have hBridge71 : (q11EdgeS002G015082P08LogUp - q11EdgeS002G015082P08LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (733218212067 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (733218212067 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 1099511627776 * (733218212067 : Int) = (1 : Int) * 1099511627776 * (733218212067 : Int) := rfl
  have hBridge77 : ((q11EdgeS002G015082P08LogUp - q11EdgeS002G015082P08LogDown) / q11EdgeS002G015082P08LogDown) = N3.frac (1) (733218212067) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (387871758560723627782947653597107473913107576999262338974422854218485239433178119535862708378262548783790883443630396259337998843456278965 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (1263414992379682320301278879591168472653930090331438788899995893182626229566487439519811864987524325090285665729443374628179046944913940773245072464469177663488 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (18951224885695234804519183193867527089808951354971581833499938397739393443497311592797177974812864876354284985941650619422685704173709111598676086967037664952320 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-157157115224829472084698688784456577349654614095180237274277505075259698222299453243817221294349425266633170229602889115108930997839315208 : Int) * 1263414992379682320301278879591168472653930090331438788899995893182626229566487439519811864987524325090285665729443374628179046944913940773245072464469177663488 - (2136871748032547788566722507409023806890799239103521838921788355965232827721033915954149961008512882045325908154851904210164347127744161455657457780429 : Int) * 387871758560723627782947653597107473913107576999262338974422854218485239433178119535862708378262548783790883443630396259337998843456278965) * (18951224885695234804519183193867527089808951354971581833499938397739393443497311592797177974812864876354284985941650619422685704173709111598676086967037664952320 : Int) = (-7678620007027583410054659274813425561651848487934234793974204399771766336465913667567638997786742141977741400864279569152086450739831093498575235268191635170819 : Int) * 387871758560723627782947653597107473913107576999262338974422854218485239433178119535862708378262548783790883443630396259337998843456278965 * 1263414992379682320301278879591168472653930090331438788899995893182626229566487439519811864987524325090285665729443374628179046944913940773245072464469177663488 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS002G015082P08LogY * q11EdgeS002G015082P08LogH0)) - ((2 : Rat) * (((-q11EdgeS002G015082P08LogY) * q11EdgeS002G015082P08LogP6) / ((1 : Rat) - (q11EdgeS002G015082P08LogY ^ 2))))) = N3.frac (-7678620007027583410054659274813425561651848487934234793974204399771766336465913667567638997786742141977741400864279569152086450739831093498575235268191635170819) (18951224885695234804519183193867527089808951354971581833499938397739393443497311592797177974812864876354284985941650619422685704173709111598676086967037664952320) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (1 : Int) * (693147180559945309417 : Int) * (1000000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS002G015082P08LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (1000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (18951224885695234804519183193867527089808951354971581833499938397739393443497311592797177974812864876354284985941650619422685704173709111598676086967037664952320 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (1807329643792651634647291488062622746449370513436468299245828475736560196256381186752050206643377769122532366365590154592770166795130644950740441033080832000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-7678620007027583410054659274813425561651848487934234793974204399771766336465913667567638997786742141977741400864279569152086450739831093498575235268191635170819 : Int) * 1000000000000000000000 + (693147180559945309417 : Int) * 18951224885695234804519183193867527089808951354971581833499938397739393443497311592797177974812864876354284985941650619422685704173709111598676086967037664952320) * (1807329643792651634647291488062622746449370513436468299245828475736560196256381186752050206643377769122532366365590154592770166795130644950740441033080832000000000000000000000 : Int) = (520455178322748223932975055856533591997632182668037314217698213748557261083351237832072875389993963663033196823113132058419840272410875690368887229644598034761729129716873069 : Int) * 18951224885695234804519183193867527089808951354971581833499938397739393443497311592797177974812864876354284985941650619422685704173709111598676086967037664952320 * 1000000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS002G015082P08LogY * q11EdgeS002G015082P08LogH0)) - ((2 : Rat) * (((-q11EdgeS002G015082P08LogY) * q11EdgeS002G015082P08LogP6) / ((1 : Rat) - (q11EdgeS002G015082P08LogY ^ 2))))) + ((q11EdgeS002G015082P08LogK : Rat) * L2.lo)) = N3.frac (520455178322748223932975055856533591997632182668037314217698213748557261083351237832072875389993963663033196823113132058419840272410875690368887229644598034761729129716873069) (1807329643792651634647291488062622746449370513436468299245828475736560196256381186752050206643377769122532366365590154592770166795130644950740441033080832000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (387871758560723627782947653597107473913107576999262338974422854218485239433178119535862708378262548783790883443630396259337998843456278965 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (1263414992379682320301278879591168472653930090331438788899995893182626229566487439519811864987524325090285665729443374628179046944913940773245072464469177663488 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (18951224885695234804519183193867527089808951354971581833499938397739393443497311592797177974812864876354284985941650619422685704173709111598676086967037664952320 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-157157115224829472084698688784456577349654614095180237274277505075259698222299453243817221294349425266633170229602889115108930997839315208 : Int) * 1263414992379682320301278879591168472653930090331438788899995893182626229566487439519811864987524325090285665729443374628179046944913940773245072464469177663488 + (2136871748032547788566722507409023806890799239103521838921788355965232827721033915954149961008512882045325908154851904210164347127744161455657457780429 : Int) * 387871758560723627782947653597107473913107576999262338974422854218485239433178119535862708378262548783790883443630396259337998843456278965) * (18951224885695234804519183193867527089808951354971581833499938397739393443497311592797177974812864876354284985941650619422685704173709111598676086967037664952320 : Int) = (-7678619942921430969078225617811750339381134281210257620868549232118115657508928835936621519162243311722354939504502324506529324434900679666250391598467901757949 : Int) * 387871758560723627782947653597107473913107576999262338974422854218485239433178119535862708378262548783790883443630396259337998843456278965 * 1263414992379682320301278879591168472653930090331438788899995893182626229566487439519811864987524325090285665729443374628179046944913940773245072464469177663488 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS002G015082P08LogY * q11EdgeS002G015082P08LogH0)) + ((2 : Rat) * (((-q11EdgeS002G015082P08LogY) * q11EdgeS002G015082P08LogP6) / ((1 : Rat) - (q11EdgeS002G015082P08LogY ^ 2))))) = N3.frac (-7678619942921430969078225617811750339381134281210257620868549232118115657508928835936621519162243311722354939504502324506529324434900679666250391598467901757949) (18951224885695234804519183193867527089808951354971581833499938397739393443497311592797177974812864876354284985941650619422685704173709111598676086967037664952320) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (18951224885695234804519183193867527089808951354971581833499938397739393443497311592797177974812864876354284985941650619422685704173709111598676086967037664952320 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (733218212067 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (18951224885695234804519183193867527089808951354971581833499938397739393443497311592797177974812864876354284985941650619422685704173709111598676086967037664952320 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-7678619942921430969078225617811750339381134281210257620868549232118115657508928835936621519162243311722354939504502324506529324434900679666250391598467901757949 : Int) * 733218212067 + (1 : Int) * 18951224885695234804519183193867527089808951354971581833499938397739393443497311592797177974812864876354284985941650619422685704173709111598676086967037664952320) * (18951224885695234804519183193867527089808951354971581833499938397739393443497311592797177974812864876354284985941650619422685704173709111598676086967037664952320 : Int) = (-7678619942895584332191956472422411387101015770887383901573454796246781066062146856908851653841526759474025275980383262485978103505808763026944996526304562452989 : Int) * 18951224885695234804519183193867527089808951354971581833499938397739393443497311592797177974812864876354284985941650619422685704173709111598676086967037664952320 * 733218212067 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS002G015082P08LogY * q11EdgeS002G015082P08LogH0)) + ((2 : Rat) * (((-q11EdgeS002G015082P08LogY) * q11EdgeS002G015082P08LogP6) / ((1 : Rat) - (q11EdgeS002G015082P08LogY ^ 2))))) + ((q11EdgeS002G015082P08LogUp - q11EdgeS002G015082P08LogDown) / q11EdgeS002G015082P08LogDown)) = N3.frac (-7678619942895584332191956472422411387101015770887383901573454796246781066062146856908851653841526759474025275980383262485978103505808763026944996526304562452989) (18951224885695234804519183193867527089808951354971581833499938397739393443497311592797177974812864876354284985941650619422685704173709111598676086967037664952320) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (1 : Int) * (693147180559945309418 : Int) * (500000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS002G015082P08LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (18951224885695234804519183193867527089808951354971581833499938397739393443497311592797177974812864876354284985941650619422685704173709111598676086967037664952320 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (1807329643792651634647291488062622746449370513436468299245828475736560196256381186752050206643377769122532366365590154592770166795130644950740441033080832000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-7678619942895584332191956472422411387101015770887383901573454796246781066062146856908851653841526759474025275980383262485978103505808763026944996526304562452989 : Int) * 500000000000000000000 + (346573590279972654709 : Int) * 18951224885695234804519183193867527089808951354971581833499938397739393443497311592797177974812864876354284985941650619422685704173709111598676086967037664952320) * (1807329643792651634647291488062622746449370513436468299245828475736560196256381186752050206643377769122532366365590154592770166795130644950740441033080832000000000000000000000 : Int) = (520455184438852261969479231736651905725521424863235222570603349368670333692038328615814515231904582835750606229652016368423371940116791245469607105558292590943510525339797651 : Int) * 18951224885695234804519183193867527089808951354971581833499938397739393443497311592797177974812864876354284985941650619422685704173709111598676086967037664952320 * 500000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS002G015082P08LogY * q11EdgeS002G015082P08LogH0)) + ((2 : Rat) * (((-q11EdgeS002G015082P08LogY) * q11EdgeS002G015082P08LogP6) / ((1 : Rat) - (q11EdgeS002G015082P08LogY ^ 2))))) + ((q11EdgeS002G015082P08LogUp - q11EdgeS002G015082P08LogDown) / q11EdgeS002G015082P08LogDown)) + ((q11EdgeS002G015082P08LogK : Rat) * L2.hi)) = N3.frac (520455184438852261969479231736651905725521424863235222570603349368670333692038328615814515231904582835750606229652016368423371940116791245469607105558292590943510525339797651) (1807329643792651634647291488062622746449370513436468299245828475736560196256381186752050206643377769122532366365590154592770166795130644950740441033080832000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (1807329643792651634647291488062622746449370513436468299245828475736560196256381186752050206643377769122532366365590154592770166795130644950740441033080832000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (316625427058 : Int) * 1807329643792651634647291488062622746449370513436468299245828475736560196256381186752050206643377769122532366365590154592770166795130644950740441033080832000000000000000000000 ≤ (520455178322748223932975055856533591997632182668037314217698213748557261083351237832072875389993963663033196823113132058419840272410875690368887229644598034761729129716873069 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1661906563937907776385535520064016710962979602619170571498213661698750608882211924792438953910689365573813715218753963582269541771919448361825969732127171723394962108966764544 rfl
  have hInt115 : (520455178322748223932975055856533591997632182668037314217698213748557261083351237832072875389993963663033196823113132058419840272410875690368887229644598034761729129716873069 : Int) * 1099511627776 < ((316625427058 : Int)+1) * 1807329643792651634647291488062622746449370513436468299245828475736560196256381186752050206643377769122532366365590154592770166795130644950740441033080832000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 145423079854743858261755967998606035486390910817297727747614814037809587374169261959611252732688403548718651146836191010500625023211196588914471300953660276605037891033235455 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS002G015082P08LogY * q11EdgeS002G015082P08LogH0)) - ((2 : Rat) * (((-q11EdgeS002G015082P08LogY) * q11EdgeS002G015082P08LogP6) / ((1 : Rat) - (q11EdgeS002G015082P08LogY ^ 2))))) + ((q11EdgeS002G015082P08LogK : Rat) * L2.lo))) = N3.frac (316625427058) 1099511627776 := root129_rdn_cert (316625427058 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (1807329643792651634647291488062622746449370513436468299245828475736560196256381186752050206643377769122532366365590154592770166795130644950740441033080832000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((316625430780 : Int)-1) * 1807329643792651634647291488062622746449370513436468299245828475736560196256381186752050206643377769122532366365590154592770166795130644950740441033080832000000000000000000000 < (520455184438852261969479231736651905725521424863235222570603349368670333692038328615814515231904582835750606229652016368423371940116791245469607105558292590943510525339797651 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1315808520364500584384193001464524587536454849093821801951019075112682204757474038824300226396563766468261294788718428152574040743980717051907922395851645380149810765471154175 rfl
  have hInt119 : (520455184438852261969479231736651905725521424863235222570603349368670333692038328615814515231904582835750606229652016368423371940116791245469607105558292590943510525339797651 : Int) * 1099511627776 ≤ (316625430780 : Int) * 1807329643792651634647291488062622746449370513436468299245828475736560196256381186752050206643377769122532366365590154592770166795130644950740441033080832000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 491521123428151050263098486598098158912915664342646497294809400623877991498907147927749980246814002654271071576871726440196126051149927898832518637229186619850189234528845824 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS002G015082P08LogY * q11EdgeS002G015082P08LogH0)) + ((2 : Rat) * (((-q11EdgeS002G015082P08LogY) * q11EdgeS002G015082P08LogP6) / ((1 : Rat) - (q11EdgeS002G015082P08LogY ^ 2))))) + ((q11EdgeS002G015082P08LogUp - q11EdgeS002G015082P08LogDown) / q11EdgeS002G015082P08LogDown)) + ((q11EdgeS002G015082P08LogK : Rat) * L2.hi))) = N3.frac (316625430780) 1099511627776 := root129_rup_cert (316625430780 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS002G015082P08LogPositive.lo = N3.frac (158312713529) (549755813888) := rfl
  have hBridge122 : q11EdgeS002G015082P08LogPositive.hi = N3.frac (79156357695) (274877906944) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (316625427058 : Int) * 549755813888 = (158312713529 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS002G015082P08LogY * q11EdgeS002G015082P08LogH0)) - ((2 : Rat) * (((-q11EdgeS002G015082P08LogY) * q11EdgeS002G015082P08LogP6) / ((1 : Rat) - (q11EdgeS002G015082P08LogY ^ 2))))) + ((q11EdgeS002G015082P08LogK : Rat) * L2.lo))) = q11EdgeS002G015082P08LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (316625430780 : Int) * 274877906944 = (79156357695 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS002G015082P08LogY * q11EdgeS002G015082P08LogH0)) + ((2 : Rat) * (((-q11EdgeS002G015082P08LogY) * q11EdgeS002G015082P08LogP6) / ((1 : Rat) - (q11EdgeS002G015082P08LogY ^ 2))))) + ((q11EdgeS002G015082P08LogUp - q11EdgeS002G015082P08LogDown) / q11EdgeS002G015082P08LogDown)) + ((q11EdgeS002G015082P08LogK : Rat) * L2.hi))) = q11EdgeS002G015082P08LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS002G015082P08LogValue : QI := ⟨((158312713529 : Rat) / 549755813888), ((79156357695 : Rat) / 274877906944)⟩
theorem q11EdgeS002G015082P08LogValue_exact : logI q11EdgeS002G015082P08LogArgument = q11EdgeS002G015082P08LogValue := by
  refine q11LogI082_exact q11EdgeS002G015082P08LogArgument q11EdgeS002G015082P08LogK q11EdgeS002G015082P08LogPositive q11EdgeS002G015082P08LogValue q11EdgeS002G015082P08LogK_exact q11EdgeS002G015082P08LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G015082P08LogArgument = N3.frac (33702937527395043544245377097736710360471041) (25269947671577546949142941369822426025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (25269947671577546949142941369822426025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 25269947671577546949142941369822426024999999 rfl
  have hInt7 : (0 : Int) * 25269947671577546949142941369822426025000000 < (33702937527395043544245377097736710360471041 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 33702937527395043544245377097736710360471040 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS002G015082P08LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS002G015082P08LogPositive.lo = N3.frac (158312713529) (549755813888) := rfl
  have hBridge10 : q11EdgeS002G015082P08LogPositive.hi = N3.frac (79156357695) (274877906944) := rfl
  have hBridge11 : q11EdgeS002G015082P08LogValue.lo = N3.frac (158312713529) (549755813888) := rfl
  have hBridge12 : q11EdgeS002G015082P08LogValue.hi = N3.frac (79156357695) (274877906944) := rfl
  have hInt13 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (158312713529 : Int) * 549755813888 = (158312713529 : Int) * 549755813888 := rfl
  have hBridge16 : q11EdgeS002G015082P08LogPositive.lo = q11EdgeS002G015082P08LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (79156357695 : Int) * 274877906944 = (79156357695 : Int) * 274877906944 := rfl
  have hBridge20 : q11EdgeS002G015082P08LogPositive.hi = q11EdgeS002G015082P08LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS002G015082P08AtanMagnitude : Rat := ((5744303414851157095679 : Rat) / 840187958450000000000)
def q11EdgeS002G015082P08AtanReduced : Rat := ((840187958450000000000 : Rat) / 5744303414851157095679)
def q11EdgeS002G015082P08AtanRatio : Rat := ((-2383551581051157095679 : Rat) / 23817401617854628382716)
def q11EdgeS002G015082P08AtanDown : Rat := ((-110034785525 : Rat) / 1099511627776)
def q11EdgeS002G015082P08AtanUp : Rat := ((-27508696381 : Rat) / 274877906944)
def q11EdgeS002G015082P08AtanIndex : Nat := 1
theorem q11EdgeS002G015082P08AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS002G015082P08AtanArgument = q11EdgeS002G015082P08AtanMagnitude := by
  have hBridge1 : q11EdgeS002G015082P08AtanArgument = N3.frac (5744303414851157095679) (840187958450000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (840187958450000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 840187958449999999999 rfl
  have hInt5 : (0 : Int) * 840187958450000000000 ≤ (5744303414851157095679 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5744303414851157095679 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS002G015082P08AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS002G015082P08AtanMagnitude = N3.frac (5744303414851157095679) (840187958450000000000) := rfl
  have hInt8 : (840187958450000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (840187958450000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (5744303414851157095679 : Int) * 840187958450000000000 = (5744303414851157095679 : Int) * 840187958450000000000 := rfl
  have hBridge11 : q11EdgeS002G015082P08AtanArgument = q11EdgeS002G015082P08AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS002G015082P08AtanReduced_exact : q11AtanPArg082 q11EdgeS002G015082P08AtanMagnitude = q11EdgeS002G015082P08AtanReduced := by
  have hBridge1 : q11EdgeS002G015082P08AtanMagnitude = N3.frac (5744303414851157095679) (840187958450000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (840187958450000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 840187958449999999999 rfl
  have hInt5 : (1 : Int) * 840187958450000000000 < (5744303414851157095679 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4904115456401157095678 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS002G015082P08AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (840187958450000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (5744303414851157095679 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (5744303414851157095679 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 840187958450000000000 * (5744303414851157095679 : Int) = (840187958450000000000 : Int) * 1 * (5744303414851157095679 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS002G015082P08AtanMagnitude) = N3.frac (840187958450000000000) (5744303414851157095679) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS002G015082P08AtanReduced = N3.frac (840187958450000000000) (5744303414851157095679) := rfl
  have hInt14 : (5744303414851157095679 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5744303414851157095679 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (840187958450000000000 : Int) * 5744303414851157095679 = (840187958450000000000 : Int) * 5744303414851157095679 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS002G015082P08AtanMagnitude) = q11EdgeS002G015082P08AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS002G015082P08AtanIndex_exact : atIdx q11EdgeS002G015082P08AtanReduced = q11EdgeS002G015082P08AtanIndex := by
  have hBridge1 : q11EdgeS002G015082P08AtanReduced = N3.frac (840187958450000000000) (5744303414851157095679) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt11 : 0 < (5744303414851157095679 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5744303414851157095678 rfl
  have hInt12 : (1 : Int) * 5744303414851157095679 ≤ (840187958450000000000 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 977200252748842904321 rfl
  have hBridge13 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS002G015082P08AtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt10 hInt11 hInt12
  have hBridge14 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge15 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3 : Int) * 1 * (8 : Int) = (3 : Int) * 1 * (8 : Int) := rfl
  have hBridge21 : ((3 : Rat) / (8 : Rat)) = N3.frac (3) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge14 hBridge15).trans (N3.div hInt16 hInt19 hInt17 hInt18 hInt20)
  have hInt22 : 0 < (5744303414851157095679 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5744303414851157095678 rfl
  have hInt23 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt24 : (840187958450000000000 : Int) * 8 < (3 : Int) * 5744303414851157095679 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 10511406576953471287036 rfl
  have hBridge25 : q11EdgeS002G015082P08AtanReduced < ((3 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge21] using N3.lt hInt22 hInt23 hInt24
  simp only [atIdx, if_neg (not_lt_of_ge hBridge13), if_pos hBridge25, q11EdgeS002G015082P08AtanIndex]
theorem q11EdgeS002G015082P08AtanRatio_exact : (q11EdgeS002G015082P08AtanReduced - (q11EdgeS002G015082P08AtanIndex : Rat) / 4) / (1 + q11EdgeS002G015082P08AtanReduced * ((q11EdgeS002G015082P08AtanIndex : Rat) / 4)) = q11EdgeS002G015082P08AtanRatio := by
  have hBridge1 : q11EdgeS002G015082P08AtanReduced = N3.frac (840187958450000000000) (5744303414851157095679) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (q11EdgeS002G015082P08AtanIndex : Rat) = (1 : Rat) := by simp only [q11EdgeS002G015082P08AtanIndex, Nat.cast_one]
  have hBridge4 : (q11EdgeS002G015082P08AtanIndex : Rat) = N3.frac (1) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) * 1 * (4 : Int) = (1 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS002G015082P08AtanIndex : Rat) / (4 : Rat)) = N3.frac (1) (4) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (5744303414851157095679 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (22977213659404628382716 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((840187958450000000000 : Int) * 4 - (1 : Int) * 5744303414851157095679) * (22977213659404628382716 : Int) = (-2383551581051157095679 : Int) * 5744303414851157095679 * 4 := rfl
  have hBridge16 : (q11EdgeS002G015082P08AtanReduced - ((q11EdgeS002G015082P08AtanIndex : Rat) / (4 : Rat))) = N3.frac (-2383551581051157095679) (22977213659404628382716) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (5744303414851157095679 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (5744303414851157095679 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (840187958450000000000 : Int) * (1 : Int) * (5744303414851157095679 : Int) = (210046989612500000000 : Int) * 5744303414851157095679 * 4 := rfl
  have hBridge22 : (q11EdgeS002G015082P08AtanReduced * ((q11EdgeS002G015082P08AtanIndex : Rat) / (4 : Rat))) = N3.frac (210046989612500000000) (5744303414851157095679) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (5744303414851157095679 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (5744303414851157095679 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 5744303414851157095679 + (210046989612500000000 : Int) * 1) * (5744303414851157095679 : Int) = (5954350404463657095679 : Int) * 1 * 5744303414851157095679 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS002G015082P08AtanReduced * ((q11EdgeS002G015082P08AtanIndex : Rat) / (4 : Rat)))) = N3.frac (5954350404463657095679) (5744303414851157095679) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (22977213659404628382716 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (5744303414851157095679 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (23817401617854628382716 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (5954350404463657095679 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (-2383551581051157095679 : Int) * 5744303414851157095679 * (23817401617854628382716 : Int) = (-2383551581051157095679 : Int) * 22977213659404628382716 * (5954350404463657095679 : Int) := rfl
  have hBridge33 : ((q11EdgeS002G015082P08AtanReduced - ((q11EdgeS002G015082P08AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS002G015082P08AtanReduced * ((q11EdgeS002G015082P08AtanIndex : Rat) / (4 : Rat))))) = N3.frac (-2383551581051157095679) (23817401617854628382716) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS002G015082P08AtanRatio = N3.frac (-2383551581051157095679) (23817401617854628382716) := rfl
  have hInt35 : (23817401617854628382716 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (23817401617854628382716 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (-2383551581051157095679 : Int) * 23817401617854628382716 = (-2383551581051157095679 : Int) * 23817401617854628382716 := rfl
  have hBridge38 : ((q11EdgeS002G015082P08AtanReduced - ((q11EdgeS002G015082P08AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS002G015082P08AtanReduced * ((q11EdgeS002G015082P08AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS002G015082P08AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS002G015082P08AtanDown_exact : rdn q11EdgeS002G015082P08AtanRatio = q11EdgeS002G015082P08AtanDown := by
  have hBridge1 : q11EdgeS002G015082P08AtanRatio = N3.frac (-2383551581051157095679) (23817401617854628382716) := rfl
  have hInt2 : 0 < (23817401617854628382716 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (-110034785525 : Int) * 23817401617854628382716 ≤ (-2383551581051157095679 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 13805909322422811005996 rfl
  have hInt4 : (-2383551581051157095679 : Int) * 1099511627776 < ((-110034785525 : Int)+1) * 23817401617854628382716 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 10011492295431817376719 rfl
  have hBridge5 : (rdn q11EdgeS002G015082P08AtanRatio) = N3.frac (-110034785525) 1099511627776 := root129_rdn_cert (-110034785525 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS002G015082P08AtanDown = N3.frac (-110034785525) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (-110034785525 : Int) * 1099511627776 = (-110034785525 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS002G015082P08AtanRatio) = q11EdgeS002G015082P08AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS002G015082P08AtanUp_exact : rup q11EdgeS002G015082P08AtanRatio = q11EdgeS002G015082P08AtanUp := by
  have hBridge1 : q11EdgeS002G015082P08AtanRatio = N3.frac (-2383551581051157095679) (23817401617854628382716) := rfl
  have hInt2 : 0 < (23817401617854628382716 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((-110034785524 : Int)-1) * 23817401617854628382716 < (-2383551581051157095679 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 13805909322422811005995 rfl
  have hInt4 : (-2383551581051157095679 : Int) * 1099511627776 ≤ (-110034785524 : Int) * 23817401617854628382716 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 10011492295431817376720 rfl
  have hBridge5 : (rup q11EdgeS002G015082P08AtanRatio) = N3.frac (-110034785524) 1099511627776 := root129_rup_cert (-110034785524 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS002G015082P08AtanUp = N3.frac (-27508696381) (274877906944) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (-110034785524 : Int) * 274877906944 = (-27508696381 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS002G015082P08AtanRatio) = q11EdgeS002G015082P08AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS002G015082P08AtanH0 : Rat := ((254794390816286957787699622227623519716322251400883451684318750530701959183445685409989603874166040977061904395755468373599 : Rat) / (99 * 2 ^ 400))
def q11EdgeS002G015082P08AtanH1 : Rat := ((70067009887133310447978657429663328716798592948921266814470319494553964893725730966052345045974633 : Rat) / (99 * 2 ^ 320))
def q11EdgeS002G015082P08AtanH2 : Rat := ((173676212323971276967286145512322577518311345081279303408833619354864554699 : Rat) / (495 * 2 ^ 240))
def q11EdgeS002G015082P08AtanH3 : Rat := ((143570828920162594011982864926564040237194467593999 : Rat) / (693 * 2 ^ 160))
def q11EdgeS002G015082P08AtanH4 : Rat := ((13189215129531126176037311 : Rat) / (99 * 2 ^ 80))
def q11EdgeS002G015082P08AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS002G015082P08AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS002G015082P08AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS002G015082P08AtanP1 : Rat := ((12107654025532749525625 : Rat) / (1 * 2 ^ 80))
def q11EdgeS002G015082P08AtanP2 : Rat := ((146595286001999394501784565838303662531640625 : Rat) / (1 * 2 ^ 160))
def q11EdgeS002G015082P08AtanP3 : Rat := ((1774925004686232695963521148477377799489763159803197254521728515625 : Rat) / (1 * 2 ^ 240))
def q11EdgeS002G015082P08AtanP4 : Rat := ((21490177878007999617635869457277676679593852081809977137007710117869059893579254150390625 : Rat) / (1 * 2 ^ 320))
def q11EdgeS002G015082P08AtanP5 : Rat := ((260195638694078397622773026735033318429682246978536948782300061875783500640723182664644066735477542877197265625 : Rat) / (1 * 2 ^ 400))
def q11EdgeS002G015082P08AtanP6 : Rat := ((3150358772260423157726882429639951224084383380062709763532533841948384430921973929141935118923702632327004057189192831516265869140625 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS002G015082P08AtanH6_exact : hsum (-q11EdgeS002G015082P08AtanDown ^ 2) 6 0 = q11EdgeS002G015082P08AtanH6 := by
  have hBridge1 : q11EdgeS002G015082P08AtanDown = N3.frac (-110034785525) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-110034785525 : Int) * (-110034785525 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (12107654025532749525625 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G015082P08AtanDown * q11EdgeS002G015082P08AtanDown) = N3.frac (12107654025532749525625) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G015082P08AtanDown ^ 2) = (q11EdgeS002G015082P08AtanDown * q11EdgeS002G015082P08AtanDown) := pow_two q11EdgeS002G015082P08AtanDown
  have hBridge8 : (q11EdgeS002G015082P08AtanDown ^ 2) = N3.frac (12107654025532749525625) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G015082P08AtanDown ^ 2)) = N3.frac (-12107654025532749525625) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (12107654025532749525625) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G015082P08AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS002G015082P08AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS002G015082P08AtanH5_exact : hsum (-q11EdgeS002G015082P08AtanDown ^ 2) 5 1 = q11EdgeS002G015082P08AtanH5 := by
  have hBridge1 : q11EdgeS002G015082P08AtanDown = N3.frac (-110034785525) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-110034785525 : Int) * (-110034785525 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (12107654025532749525625 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G015082P08AtanDown * q11EdgeS002G015082P08AtanDown) = N3.frac (12107654025532749525625) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G015082P08AtanDown ^ 2) = (q11EdgeS002G015082P08AtanDown * q11EdgeS002G015082P08AtanDown) := pow_two q11EdgeS002G015082P08AtanDown
  have hBridge8 : (q11EdgeS002G015082P08AtanDown ^ 2) = N3.frac (12107654025532749525625) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G015082P08AtanDown ^ 2)) = N3.frac (-12107654025532749525625) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (12107654025532749525625) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G015082P08AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G015082P08AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-12107654025532749525625 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS002G015082P08AtanDown ^ 2)) * q11EdgeS002G015082P08AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS002G015082P08AtanDown ^ 2)) * q11EdgeS002G015082P08AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS002G015082P08AtanDown ^ 2)) * q11EdgeS002G015082P08AtanH6)) = q11EdgeS002G015082P08AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G015082P08AtanDown ^ 2) 5 0 q11EdgeS002G015082P08AtanH6 q11EdgeS002G015082P08AtanH5 q11EdgeS002G015082P08AtanH6_exact hBridge33
private theorem root158SharedFracBridge_91e96192586e08cc : q11EdgeS002G015082P08AtanH4 = N3.frac (13189215129531126176037311) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS002G015082P08AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G015082P08AtanH4_exact : hsum (-q11EdgeS002G015082P08AtanDown ^ 2) 4 2 = q11EdgeS002G015082P08AtanH4 := by
  have hBridge1 : q11EdgeS002G015082P08AtanDown = N3.frac (-110034785525) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-110034785525 : Int) * (-110034785525 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (12107654025532749525625 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G015082P08AtanDown * q11EdgeS002G015082P08AtanDown) = N3.frac (12107654025532749525625) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G015082P08AtanDown ^ 2) = (q11EdgeS002G015082P08AtanDown * q11EdgeS002G015082P08AtanDown) := pow_two q11EdgeS002G015082P08AtanDown
  have hBridge8 : (q11EdgeS002G015082P08AtanDown ^ 2) = N3.frac (12107654025532749525625) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G015082P08AtanDown ^ 2)) = N3.frac (-12107654025532749525625) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (12107654025532749525625) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G015082P08AtanH4 = N3.frac (13189215129531126176037311) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_91e96192586e08cc
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G015082P08AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-12107654025532749525625 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-12107654025532749525625 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS002G015082P08AtanDown ^ 2)) * q11EdgeS002G015082P08AtanH5) = N3.frac (-12107654025532749525625) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-12107654025532749525625 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13189215129531126176037311 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS002G015082P08AtanDown ^ 2)) * q11EdgeS002G015082P08AtanH5)) = N3.frac (13189215129531126176037311) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (13189215129531126176037311 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13189215129531126176037311 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS002G015082P08AtanDown ^ 2)) * q11EdgeS002G015082P08AtanH5)) = q11EdgeS002G015082P08AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G015082P08AtanDown ^ 2) 4 1 q11EdgeS002G015082P08AtanH5 q11EdgeS002G015082P08AtanH4 q11EdgeS002G015082P08AtanH5_exact hBridge33
private theorem root158SharedFracBridge_1447218506637374 : q11EdgeS002G015082P08AtanH3 = N3.frac (143570828920162594011982864926564040237194467593999) (((693 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS002G015082P08AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G015082P08AtanH3_exact : hsum (-q11EdgeS002G015082P08AtanDown ^ 2) 3 3 = q11EdgeS002G015082P08AtanH3 := by
  have hBridge1 : q11EdgeS002G015082P08AtanDown = N3.frac (-110034785525) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-110034785525 : Int) * (-110034785525 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (12107654025532749525625 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G015082P08AtanDown * q11EdgeS002G015082P08AtanDown) = N3.frac (12107654025532749525625) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G015082P08AtanDown ^ 2) = (q11EdgeS002G015082P08AtanDown * q11EdgeS002G015082P08AtanDown) := pow_two q11EdgeS002G015082P08AtanDown
  have hBridge8 : (q11EdgeS002G015082P08AtanDown ^ 2) = N3.frac (12107654025532749525625) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G015082P08AtanDown ^ 2)) = N3.frac (-12107654025532749525625) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (12107654025532749525625) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G015082P08AtanH3 = N3.frac (143570828920162594011982864926564040237194467593999) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_1447218506637374
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G015082P08AtanH4 = N3.frac (13189215129531126176037311) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_91e96192586e08cc
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-12107654025532749525625 : Int) * (13189215129531126176037311 : Int) * (((99 * 2 ^ 160 : Nat) : Int) : Int) = (-159690453656684984311704787478282672677550594375 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G015082P08AtanDown ^ 2)) * q11EdgeS002G015082P08AtanH4) = N3.frac (-159690453656684984311704787478282672677550594375) (((99 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 160 : Nat) : Int) + (-159690453656684984311704787478282672677550594375 : Int) * 7) * (((693 * 2 ^ 160 : Nat) : Int) : Int) = (143570828920162594011982864926564040237194467593999 : Int) * 7 * ((99 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS002G015082P08AtanDown ^ 2)) * q11EdgeS002G015082P08AtanH4)) = N3.frac (143570828920162594011982864926564040237194467593999) (((693 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (143570828920162594011982864926564040237194467593999 : Int) * ((693 * 2 ^ 160 : Nat) : Int) = (143570828920162594011982864926564040237194467593999 : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS002G015082P08AtanDown ^ 2)) * q11EdgeS002G015082P08AtanH4)) = q11EdgeS002G015082P08AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G015082P08AtanDown ^ 2) 3 2 q11EdgeS002G015082P08AtanH4 q11EdgeS002G015082P08AtanH3 q11EdgeS002G015082P08AtanH4_exact hBridge33
private theorem root158SharedFracBridge_3818ac64c7934f20 : q11EdgeS002G015082P08AtanH2 = N3.frac (173676212323971276967286145512322577518311345081279303408833619354864554699) (((495 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS002G015082P08AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G015082P08AtanH2_exact : hsum (-q11EdgeS002G015082P08AtanDown ^ 2) 2 4 = q11EdgeS002G015082P08AtanH2 := by
  have hBridge1 : q11EdgeS002G015082P08AtanDown = N3.frac (-110034785525) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-110034785525 : Int) * (-110034785525 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (12107654025532749525625 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G015082P08AtanDown * q11EdgeS002G015082P08AtanDown) = N3.frac (12107654025532749525625) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G015082P08AtanDown ^ 2) = (q11EdgeS002G015082P08AtanDown * q11EdgeS002G015082P08AtanDown) := pow_two q11EdgeS002G015082P08AtanDown
  have hBridge8 : (q11EdgeS002G015082P08AtanDown ^ 2) = N3.frac (12107654025532749525625) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G015082P08AtanDown ^ 2)) = N3.frac (-12107654025532749525625) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (12107654025532749525625) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G015082P08AtanH2 = N3.frac (173676212323971276967286145512322577518311345081279303408833619354864554699) (((495 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_3818ac64c7934f20
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G015082P08AtanH3 = N3.frac (143570828920162594011982864926564040237194467593999) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_1447218506637374
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((99 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-12107654025532749525625 : Int) * (143570828920162594011982864926564040237194467593999 : Int) * (((99 * 2 ^ 240 : Nat) : Int) : Int) = (-248329417817754332292061412245271109721912141881394689041078914620960625 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G015082P08AtanDown ^ 2)) * q11EdgeS002G015082P08AtanH3) = N3.frac (-248329417817754332292061412245271109721912141881394689041078914620960625) (((99 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((495 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 240 : Nat) : Int) + (-248329417817754332292061412245271109721912141881394689041078914620960625 : Int) * 5) * (((495 * 2 ^ 240 : Nat) : Int) : Int) = (173676212323971276967286145512322577518311345081279303408833619354864554699 : Int) * 5 * ((99 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS002G015082P08AtanDown ^ 2)) * q11EdgeS002G015082P08AtanH3)) = N3.frac (173676212323971276967286145512322577518311345081279303408833619354864554699) (((495 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((495 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt31 : (((495 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt32 : (173676212323971276967286145512322577518311345081279303408833619354864554699 : Int) * ((495 * 2 ^ 240 : Nat) : Int) = (173676212323971276967286145512322577518311345081279303408833619354864554699 : Int) * ((495 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS002G015082P08AtanDown ^ 2)) * q11EdgeS002G015082P08AtanH3)) = q11EdgeS002G015082P08AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G015082P08AtanDown ^ 2) 2 3 q11EdgeS002G015082P08AtanH3 q11EdgeS002G015082P08AtanH2 q11EdgeS002G015082P08AtanH3_exact hBridge33
private theorem root158SharedFracBridge_a8a06b1b740c8ecb : q11EdgeS002G015082P08AtanH1 = N3.frac (70067009887133310447978657429663328716798592948921266814470319494553964893725730966052345045974633) (((99 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS002G015082P08AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G015082P08AtanH1_exact : hsum (-q11EdgeS002G015082P08AtanDown ^ 2) 1 5 = q11EdgeS002G015082P08AtanH1 := by
  have hBridge1 : q11EdgeS002G015082P08AtanDown = N3.frac (-110034785525) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-110034785525 : Int) * (-110034785525 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (12107654025532749525625 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G015082P08AtanDown * q11EdgeS002G015082P08AtanDown) = N3.frac (12107654025532749525625) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G015082P08AtanDown ^ 2) = (q11EdgeS002G015082P08AtanDown * q11EdgeS002G015082P08AtanDown) := pow_two q11EdgeS002G015082P08AtanDown
  have hBridge8 : (q11EdgeS002G015082P08AtanDown ^ 2) = N3.frac (12107654025532749525625) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G015082P08AtanDown ^ 2)) = N3.frac (-12107654025532749525625) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (12107654025532749525625) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G015082P08AtanH1 = N3.frac (70067009887133310447978657429663328716798592948921266814470319494553964893725730966052345045974633) (((99 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_a8a06b1b740c8ecb
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G015082P08AtanH2 = N3.frac (173676212323971276967286145512322577518311345081279303408833619354864554699) (((495 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_3818ac64c7934f20
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((495 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt22 : (((99 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-12107654025532749525625 : Int) * (173676212323971276967286145512322577518311345081279303408833619354864554699 : Int) * (((99 * 2 ^ 320 : Nat) : Int) : Int) = (-420562298256722271057058873931891065090656288848274593782053563579286057035407184705403822932375 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((495 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G015082P08AtanDown ^ 2)) * q11EdgeS002G015082P08AtanH2) = N3.frac (-420562298256722271057058873931891065090656288848274593782053563579286057035407184705403822932375) (((99 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((99 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 320 : Nat) : Int) + (-420562298256722271057058873931891065090656288848274593782053563579286057035407184705403822932375 : Int) * 3) * (((99 * 2 ^ 320 : Nat) : Int) : Int) = (70067009887133310447978657429663328716798592948921266814470319494553964893725730966052345045974633 : Int) * 3 * ((99 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS002G015082P08AtanDown ^ 2)) * q11EdgeS002G015082P08AtanH2)) = N3.frac (70067009887133310447978657429663328716798592948921266814470319494553964893725730966052345045974633) (((99 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (70067009887133310447978657429663328716798592948921266814470319494553964893725730966052345045974633 : Int) * ((99 * 2 ^ 320 : Nat) : Int) = (70067009887133310447978657429663328716798592948921266814470319494553964893725730966052345045974633 : Int) * ((99 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS002G015082P08AtanDown ^ 2)) * q11EdgeS002G015082P08AtanH2)) = q11EdgeS002G015082P08AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G015082P08AtanDown ^ 2) 1 4 q11EdgeS002G015082P08AtanH2 q11EdgeS002G015082P08AtanH1 q11EdgeS002G015082P08AtanH2_exact hBridge33
private theorem root158SharedFracBridge_afc935a9c761fbba : q11EdgeS002G015082P08AtanH0 = N3.frac (254794390816286957787699622227623519716322251400883451684318750530701959183445685409989603874166040977061904395755468373599) (((99 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS002G015082P08AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G015082P08AtanH0_exact : hsum (-q11EdgeS002G015082P08AtanDown ^ 2) 0 6 = q11EdgeS002G015082P08AtanH0 := by
  have hBridge1 : q11EdgeS002G015082P08AtanDown = N3.frac (-110034785525) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-110034785525 : Int) * (-110034785525 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (12107654025532749525625 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G015082P08AtanDown * q11EdgeS002G015082P08AtanDown) = N3.frac (12107654025532749525625) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G015082P08AtanDown ^ 2) = (q11EdgeS002G015082P08AtanDown * q11EdgeS002G015082P08AtanDown) := pow_two q11EdgeS002G015082P08AtanDown
  have hBridge8 : (q11EdgeS002G015082P08AtanDown ^ 2) = N3.frac (12107654025532749525625) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G015082P08AtanDown ^ 2)) = N3.frac (-12107654025532749525625) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (12107654025532749525625) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G015082P08AtanH0 = N3.frac (254794390816286957787699622227623519716322251400883451684318750530701959183445685409989603874166040977061904395755468373599) (((99 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_afc935a9c761fbba
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G015082P08AtanH1 = N3.frac (70067009887133310447978657429663328716798592948921266814470319494553964893725730966052345045974633) (((99 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_a8a06b1b740c8ecb
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-12107654025532749525625 : Int) * (70067009887133310447978657429663328716798592948921266814470319494553964893725730966052345045974633 : Int) * (((99 * 2 ^ 400 : Nat) : Int) : Int) = (-848347114316992588236375800674655842318622089209676085916525766822155396221592858345286100567604335092509629546533470625 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G015082P08AtanDown ^ 2)) * q11EdgeS002G015082P08AtanH1) = N3.frac (-848347114316992588236375800674655842318622089209676085916525766822155396221592858345286100567604335092509629546533470625) (((99 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((99 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 400 : Nat) : Int) + (-848347114316992588236375800674655842318622089209676085916525766822155396221592858345286100567604335092509629546533470625 : Int) * 1) * (((99 * 2 ^ 400 : Nat) : Int) : Int) = (254794390816286957787699622227623519716322251400883451684318750530701959183445685409989603874166040977061904395755468373599 : Int) * 1 * ((99 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS002G015082P08AtanDown ^ 2)) * q11EdgeS002G015082P08AtanH1)) = N3.frac (254794390816286957787699622227623519716322251400883451684318750530701959183445685409989603874166040977061904395755468373599) (((99 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (254794390816286957787699622227623519716322251400883451684318750530701959183445685409989603874166040977061904395755468373599 : Int) * ((99 * 2 ^ 400 : Nat) : Int) = (254794390816286957787699622227623519716322251400883451684318750530701959183445685409989603874166040977061904395755468373599 : Int) * ((99 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS002G015082P08AtanDown ^ 2)) * q11EdgeS002G015082P08AtanH1)) = q11EdgeS002G015082P08AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G015082P08AtanDown ^ 2) 0 5 q11EdgeS002G015082P08AtanH1 q11EdgeS002G015082P08AtanH0 q11EdgeS002G015082P08AtanH1_exact hBridge33
theorem q11EdgeS002G015082P08AtanP0_exact : (q11EdgeS002G015082P08AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS002G015082P08AtanP0 := by
  have hBridge1 : q11EdgeS002G015082P08AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS002G015082P08AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_0848c2778ac490e5 : q11EdgeS002G015082P08AtanP1 = N3.frac (12107654025532749525625) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS002G015082P08AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G015082P08AtanP1_exact : (q11EdgeS002G015082P08AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS002G015082P08AtanP1 := by
  have hBridge1 : q11EdgeS002G015082P08AtanP1 = N3.frac (12107654025532749525625) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_0848c2778ac490e5
  have hBridge2 : q11EdgeS002G015082P08AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS002G015082P08AtanDown = N3.frac (-110034785525) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-110034785525 : Int) * (-110034785525 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (12107654025532749525625 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G015082P08AtanDown * q11EdgeS002G015082P08AtanDown) = N3.frac (12107654025532749525625) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G015082P08AtanDown ^ 2) = (q11EdgeS002G015082P08AtanDown * q11EdgeS002G015082P08AtanDown) := pow_two q11EdgeS002G015082P08AtanDown
  have hBridge10 : (q11EdgeS002G015082P08AtanDown ^ 2) = N3.frac (12107654025532749525625) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (12107654025532749525625 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (12107654025532749525625 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G015082P08AtanP0 * (q11EdgeS002G015082P08AtanDown ^ 2)) = N3.frac (12107654025532749525625) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (12107654025532749525625 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (12107654025532749525625 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G015082P08AtanP0 * (q11EdgeS002G015082P08AtanDown ^ 2)) = q11EdgeS002G015082P08AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G015082P08AtanDown ^ 2) 0 q11EdgeS002G015082P08AtanP0 q11EdgeS002G015082P08AtanP1 q11EdgeS002G015082P08AtanP0_exact hBridge19
private theorem root158SharedFracBridge_03c500691cd6f0ba : q11EdgeS002G015082P08AtanP2 = N3.frac (146595286001999394501784565838303662531640625) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS002G015082P08AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G015082P08AtanP2_exact : (q11EdgeS002G015082P08AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS002G015082P08AtanP2 := by
  have hBridge1 : q11EdgeS002G015082P08AtanP2 = N3.frac (146595286001999394501784565838303662531640625) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_03c500691cd6f0ba
  have hBridge2 : q11EdgeS002G015082P08AtanP1 = N3.frac (12107654025532749525625) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_0848c2778ac490e5
  have hBridge3 : q11EdgeS002G015082P08AtanDown = N3.frac (-110034785525) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-110034785525 : Int) * (-110034785525 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (12107654025532749525625 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G015082P08AtanDown * q11EdgeS002G015082P08AtanDown) = N3.frac (12107654025532749525625) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G015082P08AtanDown ^ 2) = (q11EdgeS002G015082P08AtanDown * q11EdgeS002G015082P08AtanDown) := pow_two q11EdgeS002G015082P08AtanDown
  have hBridge10 : (q11EdgeS002G015082P08AtanDown ^ 2) = N3.frac (12107654025532749525625) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (12107654025532749525625 : Int) * (12107654025532749525625 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (146595286001999394501784565838303662531640625 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G015082P08AtanP1 * (q11EdgeS002G015082P08AtanDown ^ 2)) = N3.frac (146595286001999394501784565838303662531640625) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (146595286001999394501784565838303662531640625 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (146595286001999394501784565838303662531640625 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G015082P08AtanP1 * (q11EdgeS002G015082P08AtanDown ^ 2)) = q11EdgeS002G015082P08AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G015082P08AtanDown ^ 2) 1 q11EdgeS002G015082P08AtanP1 q11EdgeS002G015082P08AtanP2 q11EdgeS002G015082P08AtanP1_exact hBridge19
private theorem root158SharedFracBridge_02b070d3cbacf1f9 : q11EdgeS002G015082P08AtanP3 = N3.frac (1774925004686232695963521148477377799489763159803197254521728515625) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS002G015082P08AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G015082P08AtanP3_exact : (q11EdgeS002G015082P08AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS002G015082P08AtanP3 := by
  have hBridge1 : q11EdgeS002G015082P08AtanP3 = N3.frac (1774925004686232695963521148477377799489763159803197254521728515625) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_02b070d3cbacf1f9
  have hBridge2 : q11EdgeS002G015082P08AtanP2 = N3.frac (146595286001999394501784565838303662531640625) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_03c500691cd6f0ba
  have hBridge3 : q11EdgeS002G015082P08AtanDown = N3.frac (-110034785525) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-110034785525 : Int) * (-110034785525 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (12107654025532749525625 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G015082P08AtanDown * q11EdgeS002G015082P08AtanDown) = N3.frac (12107654025532749525625) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G015082P08AtanDown ^ 2) = (q11EdgeS002G015082P08AtanDown * q11EdgeS002G015082P08AtanDown) := pow_two q11EdgeS002G015082P08AtanDown
  have hBridge10 : (q11EdgeS002G015082P08AtanDown ^ 2) = N3.frac (12107654025532749525625) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (146595286001999394501784565838303662531640625 : Int) * (12107654025532749525625 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (1774925004686232695963521148477377799489763159803197254521728515625 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G015082P08AtanP2 * (q11EdgeS002G015082P08AtanDown ^ 2)) = N3.frac (1774925004686232695963521148477377799489763159803197254521728515625) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1774925004686232695963521148477377799489763159803197254521728515625 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (1774925004686232695963521148477377799489763159803197254521728515625 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G015082P08AtanP2 * (q11EdgeS002G015082P08AtanDown ^ 2)) = q11EdgeS002G015082P08AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G015082P08AtanDown ^ 2) 2 q11EdgeS002G015082P08AtanP2 q11EdgeS002G015082P08AtanP3 q11EdgeS002G015082P08AtanP2_exact hBridge19
private theorem root158SharedFracBridge_61c9cab6d6f86ad4 : q11EdgeS002G015082P08AtanP4 = N3.frac (21490177878007999617635869457277676679593852081809977137007710117869059893579254150390625) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS002G015082P08AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G015082P08AtanP4_exact : (q11EdgeS002G015082P08AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS002G015082P08AtanP4 := by
  have hBridge1 : q11EdgeS002G015082P08AtanP4 = N3.frac (21490177878007999617635869457277676679593852081809977137007710117869059893579254150390625) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_61c9cab6d6f86ad4
  have hBridge2 : q11EdgeS002G015082P08AtanP3 = N3.frac (1774925004686232695963521148477377799489763159803197254521728515625) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_02b070d3cbacf1f9
  have hBridge3 : q11EdgeS002G015082P08AtanDown = N3.frac (-110034785525) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-110034785525 : Int) * (-110034785525 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (12107654025532749525625 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G015082P08AtanDown * q11EdgeS002G015082P08AtanDown) = N3.frac (12107654025532749525625) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G015082P08AtanDown ^ 2) = (q11EdgeS002G015082P08AtanDown * q11EdgeS002G015082P08AtanDown) := pow_two q11EdgeS002G015082P08AtanDown
  have hBridge10 : (q11EdgeS002G015082P08AtanDown ^ 2) = N3.frac (12107654025532749525625) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1774925004686232695963521148477377799489763159803197254521728515625 : Int) * (12107654025532749525625 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (21490177878007999617635869457277676679593852081809977137007710117869059893579254150390625 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G015082P08AtanP3 * (q11EdgeS002G015082P08AtanDown ^ 2)) = N3.frac (21490177878007999617635869457277676679593852081809977137007710117869059893579254150390625) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (21490177878007999617635869457277676679593852081809977137007710117869059893579254150390625 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (21490177878007999617635869457277676679593852081809977137007710117869059893579254150390625 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G015082P08AtanP3 * (q11EdgeS002G015082P08AtanDown ^ 2)) = q11EdgeS002G015082P08AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G015082P08AtanDown ^ 2) 3 q11EdgeS002G015082P08AtanP3 q11EdgeS002G015082P08AtanP4 q11EdgeS002G015082P08AtanP3_exact hBridge19
private theorem root158SharedFracBridge_a5f89cf0505a2ab5 : q11EdgeS002G015082P08AtanP5 = N3.frac (260195638694078397622773026735033318429682246978536948782300061875783500640723182664644066735477542877197265625) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS002G015082P08AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G015082P08AtanP5_exact : (q11EdgeS002G015082P08AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS002G015082P08AtanP5 := by
  have hBridge1 : q11EdgeS002G015082P08AtanP5 = N3.frac (260195638694078397622773026735033318429682246978536948782300061875783500640723182664644066735477542877197265625) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_a5f89cf0505a2ab5
  have hBridge2 : q11EdgeS002G015082P08AtanP4 = N3.frac (21490177878007999617635869457277676679593852081809977137007710117869059893579254150390625) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_61c9cab6d6f86ad4
  have hBridge3 : q11EdgeS002G015082P08AtanDown = N3.frac (-110034785525) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-110034785525 : Int) * (-110034785525 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (12107654025532749525625 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G015082P08AtanDown * q11EdgeS002G015082P08AtanDown) = N3.frac (12107654025532749525625) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G015082P08AtanDown ^ 2) = (q11EdgeS002G015082P08AtanDown * q11EdgeS002G015082P08AtanDown) := pow_two q11EdgeS002G015082P08AtanDown
  have hBridge10 : (q11EdgeS002G015082P08AtanDown ^ 2) = N3.frac (12107654025532749525625) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (21490177878007999617635869457277676679593852081809977137007710117869059893579254150390625 : Int) * (12107654025532749525625 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (260195638694078397622773026735033318429682246978536948782300061875783500640723182664644066735477542877197265625 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G015082P08AtanP4 * (q11EdgeS002G015082P08AtanDown ^ 2)) = N3.frac (260195638694078397622773026735033318429682246978536948782300061875783500640723182664644066735477542877197265625) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (260195638694078397622773026735033318429682246978536948782300061875783500640723182664644066735477542877197265625 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (260195638694078397622773026735033318429682246978536948782300061875783500640723182664644066735477542877197265625 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G015082P08AtanP4 * (q11EdgeS002G015082P08AtanDown ^ 2)) = q11EdgeS002G015082P08AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G015082P08AtanDown ^ 2) 4 q11EdgeS002G015082P08AtanP4 q11EdgeS002G015082P08AtanP5 q11EdgeS002G015082P08AtanP4_exact hBridge19
private theorem root158SharedFracBridge_b968d639848ecd61 : q11EdgeS002G015082P08AtanP6 = N3.frac (3150358772260423157726882429639951224084383380062709763532533841948384430921973929141935118923702632327004057189192831516265869140625) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS002G015082P08AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G015082P08AtanP6_exact : (q11EdgeS002G015082P08AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS002G015082P08AtanP6 := by
  have hBridge1 : q11EdgeS002G015082P08AtanP6 = N3.frac (3150358772260423157726882429639951224084383380062709763532533841948384430921973929141935118923702632327004057189192831516265869140625) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_b968d639848ecd61
  have hBridge2 : q11EdgeS002G015082P08AtanP5 = N3.frac (260195638694078397622773026735033318429682246978536948782300061875783500640723182664644066735477542877197265625) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_a5f89cf0505a2ab5
  have hBridge3 : q11EdgeS002G015082P08AtanDown = N3.frac (-110034785525) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-110034785525 : Int) * (-110034785525 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (12107654025532749525625 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G015082P08AtanDown * q11EdgeS002G015082P08AtanDown) = N3.frac (12107654025532749525625) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G015082P08AtanDown ^ 2) = (q11EdgeS002G015082P08AtanDown * q11EdgeS002G015082P08AtanDown) := pow_two q11EdgeS002G015082P08AtanDown
  have hBridge10 : (q11EdgeS002G015082P08AtanDown ^ 2) = N3.frac (12107654025532749525625) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (260195638694078397622773026735033318429682246978536948782300061875783500640723182664644066735477542877197265625 : Int) * (12107654025532749525625 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (3150358772260423157726882429639951224084383380062709763532533841948384430921973929141935118923702632327004057189192831516265869140625 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G015082P08AtanP5 * (q11EdgeS002G015082P08AtanDown ^ 2)) = N3.frac (3150358772260423157726882429639951224084383380062709763532533841948384430921973929141935118923702632327004057189192831516265869140625) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (3150358772260423157726882429639951224084383380062709763532533841948384430921973929141935118923702632327004057189192831516265869140625 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (3150358772260423157726882429639951224084383380062709763532533841948384430921973929141935118923702632327004057189192831516265869140625 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G015082P08AtanP5 * (q11EdgeS002G015082P08AtanDown ^ 2)) = q11EdgeS002G015082P08AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G015082P08AtanDown ^ 2) 5 q11EdgeS002G015082P08AtanP5 q11EdgeS002G015082P08AtanP6 q11EdgeS002G015082P08AtanP5_exact hBridge19
def q11EdgeS002G015082P08AtanSeries : QI := ⟨((-440618644069616115667168536544365962309604613455214725003590196138380879389593861505963919763145274268666047017699425762814295812946805184270471220540294448175 : Rat) / (1287 * 2 ^ 520)), ((-440618644065529788770649023902219814965435688478405389098714417450908780468679606321765485191348490987160674323195306497487519191102739204030193452539087272913 : Rat) / (1287 * 2 ^ 520))⟩
def q11EdgeS002G015082P08AtanShifted : QI := ⟨((305926293112315745917302357562510656992257288269492199486564070808073531137685042187956461055889400731146901312539222107488946593548853341384135660125019642605846155767991557 : Rat) / (613689422607421875 * 2 ^ 520)), ((305926293114264258426340570925554557504642957646450612122129610129380013921386428475726841385417048999172827402796586036084755087451489795267332379560159535111865163646612219 : Rat) / (613689422607421875 * 2 ^ 520))⟩
def q11EdgeS002G015082P08AtanPositive : QI := ⟨((3002841275237235302998369233055216650628133158629538896147553579395279579533570950468359722571709715498923862025468141736805132835367380977176063617384832485385980512374246661 : Rat) / (613689422607421875 * 2 ^ 520)), ((3002841275239183815517939580699166387607286265856040109055376164499729623277434826732979413391169404147286709637784102291033919235450441959531416859756358630041084057771684603 : Rat) / (613689422607421875 * 2 ^ 520))⟩
def q11EdgeS002G015082P08AtanValue : QI := ⟨((1567421574027 : Rat) / 1099511627776), ((1567421574029 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_79d8a2e5d75f7f30 : q11EdgeS002G015082P08AtanSeries.lo = N3.frac (-440618644069616115667168536544365962309604613455214725003590196138380879389593861505963919763145274268666047017699425762814295812946805184270471220540294448175) (((1287 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G015082P08AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_7afd0b35f82b3502 : q11EdgeS002G015082P08AtanSeries.hi = N3.frac (-440618644065529788770649023902219814965435688478405389098714417450908780468679606321765485191348490987160674323195306497487519191102739204030193452539087272913) (((1287 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G015082P08AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G015082P08AtanSeries_exact : atser q11EdgeS002G015082P08AtanRatio = q11EdgeS002G015082P08AtanSeries := by
  refine q11Atser082_exact q11EdgeS002G015082P08AtanRatio q11EdgeS002G015082P08AtanDown q11EdgeS002G015082P08AtanUp q11EdgeS002G015082P08AtanH0 q11EdgeS002G015082P08AtanP6 q11EdgeS002G015082P08AtanSeries
    q11EdgeS002G015082P08AtanDown_exact q11EdgeS002G015082P08AtanUp_exact q11EdgeS002G015082P08AtanH0_exact q11EdgeS002G015082P08AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G015082P08AtanDown = N3.frac (-110034785525) (1099511627776) := rfl
  have hBridge5 : q11EdgeS002G015082P08AtanUp = N3.frac (-27508696381) (274877906944) := rfl
  have hBridge6 : q11EdgeS002G015082P08AtanH0 = N3.frac (254794390816286957787699622227623519716322251400883451684318750530701959183445685409989603874166040977061904395755468373599) (((99 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_afc935a9c761fbba
  have hBridge7 : q11EdgeS002G015082P08AtanP6 = N3.frac (3150358772260423157726882429639951224084383380062709763532533841948384430921973929141935118923702632327004057189192831516265869140625) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_b968d639848ecd61
  have hInt8 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : (-110034785525 : Int) * 1 < (0 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 110034785524 rfl
  have hBridge11 : q11EdgeS002G015082P08AtanDown < (0 : Rat) := by simpa only [hBridge4, hBridge1] using N3.lt hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((99 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt14 : (((99 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt15 : (-110034785525 : Int) * (254794390816286957787699622227623519716322251400883451684318750530701959183445685409989603874166040977061904395755468373599 : Int) * (((99 * 2 ^ 440 : Nat) : Int) : Int) = (-28036246146443165077024256414940076722431127774681341401605713720381770006447750124574827754773569407149368094835007682834886537354475 : Int) * 1099511627776 * ((99 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS002G015082P08AtanDown * q11EdgeS002G015082P08AtanH0) = N3.frac (-28036246146443165077024256414940076722431127774681341401605713720381770006447750124574827754773569407149368094835007682834886537354475) (((99 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (-q11EdgeS002G015082P08AtanDown) = N3.frac (110034785525) (1099511627776) := (congrArg (fun a : Rat => -a) hBridge4).trans (N3.neg (-110034785525) (1099511627776))
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (110034785525 : Int) * (3150358772260423157726882429639951224084383380062709763532533841948384430921973929141935118923702632327004057189192831516265869140625 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (346649051832477981606220754672322935913586339727074829880625827658594728976748579302774378094234987986979823098617667563759775459766387939453125 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge22 : ((-q11EdgeS002G015082P08AtanDown) * q11EdgeS002G015082P08AtanP6) = N3.frac (346649051832477981606220754672322935913586339727074829880625827658594728976748579302774378094234987986979823098617667563759775459766387939453125) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hBridge23 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt24 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt27 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (346649051832477981606220754672322935913586339727074829880625827658594728976748579302774378094234987986979823098617667563759775459766387939453125 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (346649051832477981606220754672322935913586339727074829880625827658594728976748579302774378094234987986979823098617667563759775459766387939453125 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge29 : (((-q11EdgeS002G015082P08AtanDown) * q11EdgeS002G015082P08AtanP6) / (13 : Rat)) = N3.frac (346649051832477981606220754672322935913586339727074829880625827658594728976748579302774378094234987986979823098617667563759775459766387939453125) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge22 hBridge23).trans (N3.div hInt24 hInt27 hInt25 hInt26 hInt28)
  have hInt30 : (((99 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt32 : (((1287 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1287 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1286)
  have hInt33 : ((-28036246146443165077024256414940076722431127774681341401605713720381770006447750124574827754773569407149368094835007682834886537354475 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (346649051832477981606220754672322935913586339727074829880625827658594728976748579302774378094234987986979823098617667563759775459766387939453125 : Int) * ((99 * 2 ^ 440 : Nat) : Int)) * (((1287 * 2 ^ 520 : Nat) : Int) : Int) = (-440618644069616115667168536544365962309604613455214725003590196138380879389593861505963919763145274268666047017699425762814295812946805184270471220540294448175 : Int) * ((99 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((q11EdgeS002G015082P08AtanDown * q11EdgeS002G015082P08AtanH0) - (((-q11EdgeS002G015082P08AtanDown) * q11EdgeS002G015082P08AtanP6) / (13 : Rat))) = N3.frac (-440618644069616115667168536544365962309604613455214725003590196138380879389593861505963919763145274268666047017699425762814295812946805184270471220540294448175) (((1287 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge29).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (((99 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt36 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt37 : (((1287 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1287 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1286)
  have hInt38 : ((-28036246146443165077024256414940076722431127774681341401605713720381770006447750124574827754773569407149368094835007682834886537354475 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (346649051832477981606220754672322935913586339727074829880625827658594728976748579302774378094234987986979823098617667563759775459766387939453125 : Int) * ((99 * 2 ^ 440 : Nat) : Int)) * (((1287 * 2 ^ 520 : Nat) : Int) : Int) = (-440618644069547479154905705904007930600179493513903834908324235322064515475717459749626523544443324941803388490078003757840769514769180748729437475728282729425 : Int) * ((99 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge39 : ((q11EdgeS002G015082P08AtanDown * q11EdgeS002G015082P08AtanH0) + (((-q11EdgeS002G015082P08AtanDown) * q11EdgeS002G015082P08AtanP6) / (13 : Rat))) = N3.frac (-440618644069547479154905705904007930600179493513903834908324235322064515475717459749626523544443324941803388490078003757840769514769180748729437475728282729425) (((1287 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge29).trans (N3.add hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((-27508696381 : Int) * 1099511627776 - (-110034785525 : Int) * 274877906944) * (1099511627776 : Int) = (1 : Int) * 274877906944 * 1099511627776 := rfl
  have hBridge44 : (q11EdgeS002G015082P08AtanUp - q11EdgeS002G015082P08AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (((1287 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1287 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1286)
  have hInt46 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (((1287 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1287 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1286)
  have hInt48 : ((-440618644069547479154905705904007930600179493513903834908324235322064515475717459749626523544443324941803388490078003757840769514769180748729437475728282729425 : Int) * 1099511627776 + (1 : Int) * ((1287 * 2 ^ 520 : Nat) : Int)) * (((1287 * 2 ^ 520 : Nat) : Int) : Int) = (-440618644065529788770649023902219814965435688478405389098714417450908780468679606321765485191348490987160674323195306497487519191102739204030193452539087272913 : Int) * ((1287 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge49 : (((q11EdgeS002G015082P08AtanDown * q11EdgeS002G015082P08AtanH0) + (((-q11EdgeS002G015082P08AtanDown) * q11EdgeS002G015082P08AtanP6) / (13 : Rat))) + (q11EdgeS002G015082P08AtanUp - q11EdgeS002G015082P08AtanDown)) = N3.frac (-440618644065529788770649023902219814965435688478405389098714417450908780468679606321765485191348490987160674323195306497487519191102739204030193452539087272913) (((1287 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge39 hBridge44).trans (N3.add hInt45 hInt46 hInt47 hInt48)
  have hInt50 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge51 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt50
  have hBridge52 : q11EdgeS002G015082P08AtanSeries.lo = N3.frac (-440618644069616115667168536544365962309604613455214725003590196138380879389593861505963919763145274268666047017699425762814295812946805184270471220540294448175) (((1287 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_79d8a2e5d75f7f30
  have hBridge53 : q11EdgeS002G015082P08AtanSeries.hi = N3.frac (-440618644065529788770649023902219814965435688478405389098714417450908780468679606321765485191348490987160674323195306497487519191102739204030193452539087272913) (((1287 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_7afd0b35f82b3502
  have hInt54 : (((1287 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1287 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1286)
  have hInt55 : (((1287 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1287 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1286)
  have hInt56 : (-440618644069616115667168536544365962309604613455214725003590196138380879389593861505963919763145274268666047017699425762814295812946805184270471220540294448175 : Int) * ((1287 * 2 ^ 520 : Nat) : Int) = (-440618644069616115667168536544365962309604613455214725003590196138380879389593861505963919763145274268666047017699425762814295812946805184270471220540294448175 : Int) * ((1287 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge57 : ((q11EdgeS002G015082P08AtanDown * q11EdgeS002G015082P08AtanH0) - (((-q11EdgeS002G015082P08AtanDown) * q11EdgeS002G015082P08AtanP6) / (13 : Rat))) = q11EdgeS002G015082P08AtanSeries.lo := by simpa only [hBridge34, hBridge52] using N3.eq hInt54 hInt55 hInt56
  have hInt58 : (((1287 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1287 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1286)
  have hInt59 : (((1287 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1287 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1286)
  have hInt60 : (-440618644065529788770649023902219814965435688478405389098714417450908780468679606321765485191348490987160674323195306497487519191102739204030193452539087272913 : Int) * ((1287 * 2 ^ 520 : Nat) : Int) = (-440618644065529788770649023902219814965435688478405389098714417450908780468679606321765485191348490987160674323195306497487519191102739204030193452539087272913 : Int) * ((1287 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge61 : (((q11EdgeS002G015082P08AtanDown * q11EdgeS002G015082P08AtanH0) + (((-q11EdgeS002G015082P08AtanDown) * q11EdgeS002G015082P08AtanP6) / (13 : Rat))) + (q11EdgeS002G015082P08AtanUp - q11EdgeS002G015082P08AtanDown)) = q11EdgeS002G015082P08AtanSeries.hi := by simpa only [hBridge49, hBridge53] using N3.eq hInt58 hInt59 hInt60
  simp only [q11QIFields082, q11AtserFinish082, abs_of_neg hBridge11, nAtan, hBridge51]
  exact ⟨hBridge57, hBridge61⟩
private theorem root158SharedFracBridge_75d5fab95c52415f : q11EdgeS002G015082P08AtanShifted.lo = N3.frac (305926293112315745917302357562510656992257288269492199486564070808073531137685042187956461055889400731146901312539222107488946593548853341384135660125019642605846155767991557) (((613689422607421875 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G015082P08AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_cb9298f3a4f2f54a : q11EdgeS002G015082P08AtanShifted.hi = N3.frac (305926293114264258426340570925554557504642957646450612122129610129380013921386428475726841385417048999172827402796586036084755087451489795267332379560159535111865163646612219) (((613689422607421875 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G015082P08AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G015082P08AtanShifted_exact : atanS q11EdgeS002G015082P08AtanReduced = q11EdgeS002G015082P08AtanShifted := by
  refine q11AtanS082_exact q11EdgeS002G015082P08AtanReduced q11EdgeS002G015082P08AtanRatio q11EdgeS002G015082P08AtanIndex q11EdgeS002G015082P08AtanSeries q11EdgeS002G015082P08AtanShifted
    q11EdgeS002G015082P08AtanIndex_exact q11EdgeS002G015082P08AtanRatio_exact q11EdgeS002G015082P08AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt4 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge5 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt4
  have hBridge6 : (atTab 1).lo = N3.frac (244978663126864154172) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : (atTab 1).hi = N3.frac (244978663126864154174) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS002G015082P08AtanSeries.lo = N3.frac (-440618644069616115667168536544365962309604613455214725003590196138380879389593861505963919763145274268666047017699425762814295812946805184270471220540294448175) (((1287 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_79d8a2e5d75f7f30
  have hBridge9 : q11EdgeS002G015082P08AtanSeries.hi = N3.frac (-440618644065529788770649023902219814965435688478405389098714417450908780468679606321765485191348490987160674323195306497487519191102739204030193452539087272913) (((1287 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_7afd0b35f82b3502
  have hInt10 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (((1287 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1287 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1286)
  have hInt12 : (((613689422607421875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt13 : ((244978663126864154172 : Int) * ((1287 * 2 ^ 520 : Nat) : Int) + (-440618644069616115667168536544365962309604613455214725003590196138380879389593861505963919763145274268666047017699425762814295812946805184270471220540294448175 : Int) * 1000000000000000000000) * (((613689422607421875 * 2 ^ 520 : Nat) : Int) : Int) = (305926293112315745917302357562510656992257288269492199486564070808073531137685042187956461055889400731146901312539222107488946593548853341384135660125019642605846155767991557 : Int) * 1000000000000000000000 * ((1287 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge14 : ((atTab 1).lo + q11EdgeS002G015082P08AtanSeries.lo) = N3.frac (305926293112315745917302357562510656992257288269492199486564070808073531137685042187956461055889400731146901312539222107488946593548853341384135660125019642605846155767991557) (((613689422607421875 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge6 hBridge8).trans (N3.add hInt10 hInt11 hInt12 hInt13)
  have hInt15 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (((1287 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1287 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1286)
  have hInt17 : (((613689422607421875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt18 : ((244978663126864154174 : Int) * ((1287 * 2 ^ 520 : Nat) : Int) + (-440618644065529788770649023902219814965435688478405389098714417450908780468679606321765485191348490987160674323195306497487519191102739204030193452539087272913 : Int) * 1000000000000000000000) * (((613689422607421875 * 2 ^ 520 : Nat) : Int) : Int) = (305926293114264258426340570925554557504642957646450612122129610129380013921386428475726841385417048999172827402796586036084755087451489795267332379560159535111865163646612219 : Int) * 1000000000000000000000 * ((1287 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge19 : ((atTab 1).hi + q11EdgeS002G015082P08AtanSeries.hi) = N3.frac (305926293114264258426340570925554557504642957646450612122129610129380013921386428475726841385417048999172827402796586036084755087451489795267332379560159535111865163646612219) (((613689422607421875 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge7 hBridge9).trans (N3.add hInt15 hInt16 hInt17 hInt18)
  have hBridge20 : q11EdgeS002G015082P08AtanShifted.lo = N3.frac (305926293112315745917302357562510656992257288269492199486564070808073531137685042187956461055889400731146901312539222107488946593548853341384135660125019642605846155767991557) (((613689422607421875 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_75d5fab95c52415f
  have hBridge21 : q11EdgeS002G015082P08AtanShifted.hi = N3.frac (305926293114264258426340570925554557504642957646450612122129610129380013921386428475726841385417048999172827402796586036084755087451489795267332379560159535111865163646612219) (((613689422607421875 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_cb9298f3a4f2f54a
  have hInt22 : (((613689422607421875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt23 : (((613689422607421875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt24 : (305926293112315745917302357562510656992257288269492199486564070808073531137685042187956461055889400731146901312539222107488946593548853341384135660125019642605846155767991557 : Int) * ((613689422607421875 * 2 ^ 520 : Nat) : Int) = (305926293112315745917302357562510656992257288269492199486564070808073531137685042187956461055889400731146901312539222107488946593548853341384135660125019642605846155767991557 : Int) * ((613689422607421875 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((atTab 1).lo + q11EdgeS002G015082P08AtanSeries.lo) = q11EdgeS002G015082P08AtanShifted.lo := by simpa only [hBridge14, hBridge20] using N3.eq hInt22 hInt23 hInt24
  have hInt26 : (((613689422607421875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt27 : (((613689422607421875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt28 : (305926293114264258426340570925554557504642957646450612122129610129380013921386428475726841385417048999172827402796586036084755087451489795267332379560159535111865163646612219 : Int) * ((613689422607421875 * 2 ^ 520 : Nat) : Int) = (305926293114264258426340570925554557504642957646450612122129610129380013921386428475726841385417048999172827402796586036084755087451489795267332379560159535111865163646612219 : Int) * ((613689422607421875 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge29 : ((atTab 1).hi + q11EdgeS002G015082P08AtanSeries.hi) = q11EdgeS002G015082P08AtanShifted.hi := by simpa only [hBridge19, hBridge21] using N3.eq hInt26 hInt27 hInt28
  simp only [q11QIFields082, q11EdgeS002G015082P08AtanIndex, add]
  exact ⟨hBridge25, hBridge29⟩
private theorem root158SharedFracBridge_0c5efa45b8affb71 : q11EdgeS002G015082P08AtanPositive.lo = N3.frac (3002841275237235302998369233055216650628133158629538896147553579395279579533570950468359722571709715498923862025468141736805132835367380977176063617384832485385980512374246661) (((613689422607421875 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G015082P08AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_e9de34cf9163087c : q11EdgeS002G015082P08AtanPositive.hi = N3.frac (3002841275239183815517939580699166387607286265856040109055376164499729623277434826732979413391169404147286709637784102291033919235450441959531416859756358630041084057771684603) (((613689422607421875 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G015082P08AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G015082P08AtanPositive_exact : atanP q11EdgeS002G015082P08AtanMagnitude = q11EdgeS002G015082P08AtanPositive := by
  refine q11AtanP082_exact q11EdgeS002G015082P08AtanMagnitude q11EdgeS002G015082P08AtanReduced q11EdgeS002G015082P08AtanShifted q11EdgeS002G015082P08AtanPositive
    q11EdgeS002G015082P08AtanReduced_exact q11EdgeS002G015082P08AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G015082P08AtanMagnitude = N3.frac (5744303414851157095679) (840187958450000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (840187958450000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 840187958449999999999 rfl
  have hInt7 : (1 : Int) * 840187958450000000000 < (5744303414851157095679 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4904115456401157095678 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS002G015082P08AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS002G015082P08AtanShifted.lo = N3.frac (305926293112315745917302357562510656992257288269492199486564070808073531137685042187956461055889400731146901312539222107488946593548853341384135660125019642605846155767991557) (((613689422607421875 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_75d5fab95c52415f
  have hBridge24 : q11EdgeS002G015082P08AtanShifted.hi = N3.frac (305926293114264258426340570925554557504642957646450612122129610129380013921386428475726841385417048999172827402796586036084755087451489795267332379560159535111865163646612219) (((613689422607421875 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_cb9298f3a4f2f54a
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((613689422607421875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt32 : (((613689422607421875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt33 : ((157079632679489661923 : Int) * ((613689422607421875 * 2 ^ 520 : Nat) : Int) - (305926293114264258426340570925554557504642957646450612122129610129380013921386428475726841385417048999172827402796586036084755087451489795267332379560159535111865163646612219 : Int) * 100000000000000000000) * (((613689422607421875 * 2 ^ 520 : Nat) : Int) : Int) = (3002841275237235302998369233055216650628133158629538896147553579395279579533570950468359722571709715498923862025468141736805132835367380977176063617384832485385980512374246661 : Int) * 100000000000000000000 * ((613689422607421875 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS002G015082P08AtanShifted.hi) = N3.frac (3002841275237235302998369233055216650628133158629538896147553579395279579533570950468359722571709715498923862025468141736805132835367380977176063617384832485385980512374246661) (((613689422607421875 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((613689422607421875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt42 : (((613689422607421875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt43 : ((314159265358979323847 : Int) * ((613689422607421875 * 2 ^ 520 : Nat) : Int) - (305926293112315745917302357562510656992257288269492199486564070808073531137685042187956461055889400731146901312539222107488946593548853341384135660125019642605846155767991557 : Int) * 200000000000000000000) * (((613689422607421875 * 2 ^ 520 : Nat) : Int) : Int) = (3002841275239183815517939580699166387607286265856040109055376164499729623277434826732979413391169404147286709637784102291033919235450441959531416859756358630041084057771684603 : Int) * 200000000000000000000 * ((613689422607421875 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS002G015082P08AtanShifted.lo) = N3.frac (3002841275239183815517939580699166387607286265856040109055376164499729623277434826732979413391169404147286709637784102291033919235450441959531416859756358630041084057771684603) (((613689422607421875 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS002G015082P08AtanPositive.lo = N3.frac (3002841275237235302998369233055216650628133158629538896147553579395279579533570950468359722571709715498923862025468141736805132835367380977176063617384832485385980512374246661) (((613689422607421875 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_0c5efa45b8affb71
  have hBridge46 : q11EdgeS002G015082P08AtanPositive.hi = N3.frac (3002841275239183815517939580699166387607286265856040109055376164499729623277434826732979413391169404147286709637784102291033919235450441959531416859756358630041084057771684603) (((613689422607421875 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_e9de34cf9163087c
  have hInt47 : (((613689422607421875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt48 : (((613689422607421875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt49 : (3002841275237235302998369233055216650628133158629538896147553579395279579533570950468359722571709715498923862025468141736805132835367380977176063617384832485385980512374246661 : Int) * ((613689422607421875 * 2 ^ 520 : Nat) : Int) = (3002841275237235302998369233055216650628133158629538896147553579395279579533570950468359722571709715498923862025468141736805132835367380977176063617384832485385980512374246661 : Int) * ((613689422607421875 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS002G015082P08AtanShifted.hi) = q11EdgeS002G015082P08AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((613689422607421875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt52 : (((613689422607421875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt53 : (3002841275239183815517939580699166387607286265856040109055376164499729623277434826732979413391169404147286709637784102291033919235450441959531416859756358630041084057771684603 : Int) * ((613689422607421875 * 2 ^ 520 : Nat) : Int) = (3002841275239183815517939580699166387607286265856040109055376164499729623277434826732979413391169404147286709637784102291033919235450441959531416859756358630041084057771684603 : Int) * ((613689422607421875 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS002G015082P08AtanShifted.lo) = q11EdgeS002G015082P08AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS002G015082P08AtanValue_exact : atanI q11EdgeS002G015082P08AtanArgument = q11EdgeS002G015082P08AtanValue := by
  refine q11AtanI082_exact q11EdgeS002G015082P08AtanArgument q11EdgeS002G015082P08AtanMagnitude q11EdgeS002G015082P08AtanPositive q11EdgeS002G015082P08AtanValue
    q11EdgeS002G015082P08AtanMagnitude_exact q11EdgeS002G015082P08AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G015082P08AtanArgument = N3.frac (5744303414851157095679) (840187958450000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (840187958450000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 840187958449999999999 rfl
  have hInt7 : (0 : Int) * 840187958450000000000 ≤ (5744303414851157095679 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5744303414851157095679 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS002G015082P08AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS002G015082P08AtanPositive.lo = N3.frac (3002841275237235302998369233055216650628133158629538896147553579395279579533570950468359722571709715498923862025468141736805132835367380977176063617384832485385980512374246661) (((613689422607421875 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_0c5efa45b8affb71
  have hBridge10 : q11EdgeS002G015082P08AtanPositive.hi = N3.frac (3002841275239183815517939580699166387607286265856040109055376164499729623277434826732979413391169404147286709637784102291033919235450441959531416859756358630041084057771684603) (((613689422607421875 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_e9de34cf9163087c
  have hInt11 : 0 < ((613689422607421875 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 613689422607421875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt12 : (1567421574027 : Int) * ((613689422607421875 * 2 ^ 520 : Nat) : Int) ≤ (3002841275237235302998369233055216650628133158629538896147553579395279579533570950468359722571709715498923862025468141736805132835367380977176063617384832485385980512374246661 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 821835343334786773963564211192813833668088201959355321727696559785196745969413611804693320313014530983759714883124448713521814236511758728544388418465852810422456737842855936 rfl
  have hInt13 : (3002841275237235302998369233055216650628133158629538896147553579395279579533570950468359722571709715498923862025468141736805132835367380977176063617384832485385980512374246661 : Int) * 1099511627776 < ((1567421574027 : Int)+1) * ((613689422607421875 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 1284591512846380519389923358715746220783320954669356870304801435584665352016994464262690984098704794142835866352960456980909490350765491701272519085297603189577543262157144063 rfl
  have hBridge14 : (rdn q11EdgeS002G015082P08AtanPositive.lo) = N3.frac (1567421574027) 1099511627776 := root129_rdn_cert (1567421574027 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((613689422607421875 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 613689422607421875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt16 : ((1567421574029 : Int)-1) * ((613689422607421875 * 2 ^ 520 : Nat) : Int) < (3002841275239183815517939580699166387607286265856040109055376164499729623277434826732979413391169404147286709637784102291033919235450441959531416859756358630041084057771684603 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 857820659288327474751458425159947683755296374848995921705357142505510451460052306223274618476879061557320907852139598091428071963442566286123646777776938116188161206206332927 rfl
  have hInt17 : (3002841275239183815517939580699166387607286265856040109055376164499729623277434826732979413391169404147286709637784102291033919235450441959531416859756358630041084057771684603 : Int) * 1099511627776 ≤ (1567421574029 : Int) * ((613689422607421875 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 1248606196892839818602029144748612370696112781779716270327140852864351646526355769844109685934840263569274673383945307603003232623834684143693260725986517883811838793793667072 rfl
  have hBridge18 : (rup q11EdgeS002G015082P08AtanPositive.hi) = N3.frac (1567421574029) 1099511627776 := root129_rup_cert (1567421574029 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS002G015082P08AtanValue.lo = N3.frac (1567421574027) (1099511627776) := rfl
  have hBridge20 : q11EdgeS002G015082P08AtanValue.hi = N3.frac (1567421574029) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1567421574027 : Int) * 1099511627776 = (1567421574027 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS002G015082P08AtanPositive.lo) = q11EdgeS002G015082P08AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1567421574029 : Int) * 1099511627776 = (1567421574029 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS002G015082P08AtanPositive.hi) = q11EdgeS002G015082P08AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS002G015082P08 : EV := ⟨⟨((-101692526063 : Rat) / 137438953472), ((-101692525797 : Rat) / 137438953472)⟩, ⟨((158312713529 : Rat) / 1099511627776), ((79156357695 : Rat) / 549755813888)⟩, ⟨((1567421574027 : Rat) / 1099511627776), ((1567421574029 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS002G015082P08AtU_exact : edge q11EdgeS002G015082P08U q11EdgeS002G015082Y = q11EdgeS002G015082P08 := by
  refine q11Edge082_exact q11EdgeS002G015082P08U q11EdgeS002G015082Y q11EdgeS002G015082P08LogArgument q11EdgeS002G015082P08AtanArgument q11EdgeS002G015082P08LogValue q11EdgeS002G015082P08AtanValue q11EdgeS002G015082P08
    q11EdgeS002G015082P08LogArgument_exact q11EdgeS002G015082P08AtanArgument_exact q11EdgeS002G015082P08LogValue_exact q11EdgeS002G015082P08AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G015082P08U = N3.frac (5744303414851157095679) (5026922286208286605000) := rfl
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
  have hInt18 : (0 : Int) * 5026922286208286605000 ≤ (5744303414851157095679 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5744303414851157095679 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS002G015082P08U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (1005384457241657321 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1005384457241657320 rfl
  have hInt22 : (0 : Int) * 1005384457241657321 ≤ (168037591690000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 168037591690000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS002G015082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS002G015082P08LogValue.lo = N3.frac (158312713529) (549755813888) := rfl
  have hBridge25 : q11EdgeS002G015082P08LogValue.hi = N3.frac (79156357695) (274877906944) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (158312713529 : Int) * (1099511627776 : Int) = (158312713529 : Int) * 2 * 549755813888 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G015082P08LogValue.lo) = N3.frac (158312713529) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (79156357695 : Int) * (549755813888 : Int) = (79156357695 : Int) * 2 * 274877906944 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G015082P08LogValue.hi) = N3.frac (79156357695) (549755813888) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS002G015082P08AtanValue.lo = N3.frac (1567421574027) (1099511627776) := rfl
  have hBridge37 : q11EdgeS002G015082P08AtanValue.hi = N3.frac (1567421574029) (1099511627776) := rfl
  have hInt38 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((158312713529 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-941198914247 : Int) * 1099511627776 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G015082P08LogValue.lo) - (1 : Rat)) = N3.frac (-941198914247) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (5026922286208286605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (5527159505612324560043486740480000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (5744303414851157095679 : Int) * (-941198914247 : Int) * (5527159505612324560043486740480000 : Int) = (-5406532137163243473564704695238713 : Int) * 5026922286208286605000 * 1099511627776 := rfl
  have hBridge47 : (q11EdgeS002G015082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G015082P08LogValue.lo) - (1 : Rat))) = N3.frac (-5406532137163243473564704695238713) (5527159505612324560043486740480000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (1005384457241657321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (8636186727519257125067948032 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (168037591690000000 : Int) * (1567421574027 : Int) * (8636186727519257125067948032 : Int) = (2057701144237860429965859375 : Int) * 1005384457241657321 * 1099511627776 := rfl
  have hBridge52 : (q11EdgeS002G015082Y * q11EdgeS002G015082P08AtanValue.lo) = N3.frac (2057701144237860429965859375) (8636186727519257125067948032) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (5527159505612324560043486740480000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (8636186727519257125067948032 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (5527159505612324560043486740480000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-5406532137163243473564704695238713 : Int) * 8636186727519257125067948032 + (2057701144237860429965859375 : Int) * 5527159505612324560043486740480000) * (5527159505612324560043486740480000 : Int) = (-4089603404851012798386554695238713 : Int) * 5527159505612324560043486740480000 * 8636186727519257125067948032 := rfl
  have hBridge57 : ((q11EdgeS002G015082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G015082P08LogValue.lo) - (1 : Rat))) + (q11EdgeS002G015082Y * q11EdgeS002G015082P08AtanValue.lo)) = N3.frac (-4089603404851012798386554695238713) (5527159505612324560043486740480000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((79156357695 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (-470599456193 : Int) * 549755813888 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G015082P08LogValue.hi) - (1 : Rat)) = N3.frac (-470599456193) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (5026922286208286605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (2763579752806162280021743370240000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (5744303414851157095679 : Int) * (-470599456193 : Int) * (2763579752806162280021743370240000 : Int) = (-2703266063236547409263350670090047 : Int) * 5026922286208286605000 * 549755813888 := rfl
  have hBridge67 : (q11EdgeS002G015082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G015082P08LogValue.hi) - (1 : Rat))) = N3.frac (-2703266063236547409263350670090047) (2763579752806162280021743370240000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (1005384457241657321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (8636186727519257125067948032 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (168037591690000000 : Int) * (1567421574029 : Int) * (8636186727519257125067948032 : Int) = (2057701144240486017336015625 : Int) * 1005384457241657321 * 1099511627776 := rfl
  have hBridge72 : (q11EdgeS002G015082Y * q11EdgeS002G015082P08AtanValue.hi) = N3.frac (2057701144240486017336015625) (8636186727519257125067948032) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (2763579752806162280021743370240000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (8636186727519257125067948032 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (2763579752806162280021743370240000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-2703266063236547409263350670090047 : Int) * 8636186727519257125067948032 + (2057701144240486017336015625 : Int) * 2763579752806162280021743370240000) * (2763579752806162280021743370240000 : Int) = (-2044801697079591883715825670090047 : Int) * 2763579752806162280021743370240000 * 8636186727519257125067948032 := rfl
  have hBridge77 : ((q11EdgeS002G015082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G015082P08LogValue.hi) - (1 : Rat))) + (q11EdgeS002G015082Y * q11EdgeS002G015082P08AtanValue.hi)) = N3.frac (-2044801697079591883715825670090047) (2763579752806162280021743370240000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (5527159505612324560043486740480000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-813540208504 : Int) * 5527159505612324560043486740480000 ≤ (-4089603404851012798386554695238713 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4707064053688610722885609520627712 rfl
  have hInt80 : (-4089603404851012798386554695238713 : Int) * 1099511627776 < ((-813540208504 : Int)+1) * 5527159505612324560043486740480000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 820095451923713837157877219852287 rfl
  have hBridge81 : (rdn ((q11EdgeS002G015082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G015082P08LogValue.lo) - (1 : Rat))) + (q11EdgeS002G015082Y * q11EdgeS002G015082P08AtanValue.lo))) = N3.frac (-813540208504) 1099511627776 := root129_rdn_cert (-813540208504 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (2763579752806162280021743370240000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-813540206376 : Int)-1) * 2763579752806162280021743370240000 < (-2044801697079591883715825670090047 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2114568672096375539827586554134527 rfl
  have hInt84 : (-2044801697079591883715825670090047 : Int) * 1099511627776 ≤ (-813540206376 : Int) * 2763579752806162280021743370240000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 649011080709786740194156816105472 rfl
  have hBridge85 : (rup ((q11EdgeS002G015082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G015082P08LogValue.hi) - (1 : Rat))) + (q11EdgeS002G015082Y * q11EdgeS002G015082P08AtanValue.hi))) = N3.frac (-813540206376) 1099511627776 := root129_rup_cert (-813540206376 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS002G015082P08.g.lo = N3.frac (-101692526063) (137438953472) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-813540208504 : Int) * 137438953472 = (-101692526063 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS002G015082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G015082P08LogValue.lo) - (1 : Rat))) + (q11EdgeS002G015082Y * q11EdgeS002G015082P08AtanValue.lo))) = q11EdgeS002G015082P08.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS002G015082P08.g.hi = N3.frac (-101692525797) (137438953472) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-813540206376 : Int) * 137438953472 = (-101692525797 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS002G015082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G015082P08LogValue.hi) - (1 : Rat))) + (q11EdgeS002G015082Y * q11EdgeS002G015082P08AtanValue.hi))) = q11EdgeS002G015082P08.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS002G015082P08.l.lo = N3.frac (158312713529) (1099511627776) := rfl
  have hInt97 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (158312713529 : Int) * 1099511627776 = (158312713529 : Int) * 1099511627776 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G015082P08LogValue.lo) = q11EdgeS002G015082P08.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS002G015082P08.l.hi = N3.frac (79156357695) (549755813888) := rfl
  have hInt102 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (79156357695 : Int) * 549755813888 = (79156357695 : Int) * 549755813888 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G015082P08LogValue.hi) = q11EdgeS002G015082P08.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS002G015082P08.a.lo = N3.frac (1567421574027) (1099511627776) := rfl
  have hInt107 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (1567421574027 : Int) * 1099511627776 = (1567421574027 : Int) * 1099511627776 := rfl
  have hBridge110 : q11EdgeS002G015082P08AtanValue.lo = q11EdgeS002G015082P08.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS002G015082P08.a.hi = N3.frac (1567421574029) (1099511627776) := rfl
  have hInt112 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (1567421574029 : Int) * 1099511627776 = (1567421574029 : Int) * 1099511627776 := rfl
  have hBridge115 : q11EdgeS002G015082P08AtanValue.hi = q11EdgeS002G015082P08.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS002G015082P08_exact : edge (q11EdgeS002G015082X - pinnedEdge 8) q11EdgeS002G015082Y = q11EdgeS002G015082P08 := by
  rw [q11EdgeS002G015082P08U_exact]
  exact q11EdgeS002G015082P08AtU_exact

end Li2Lean.P0.Q11Data
end
