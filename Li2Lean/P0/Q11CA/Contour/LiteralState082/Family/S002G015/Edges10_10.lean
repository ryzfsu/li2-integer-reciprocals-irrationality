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
def q11EdgeS002G015082F01U : Rat := ((19568339701923945259429 : Rat) / 5026922286208286605000)
def q11EdgeS002G015082F01LogArgument : Rat := ((383625834495417297731526665423879322113406041 : Rat) / 25269947671577546949142941369822426025000000)
def q11EdgeS002G015082F01AtanArgument : Rat := ((19568339701923945259429 : Rat) / 840187958450000000000)
theorem q11EdgeS002G015082F01U_exact : q11EdgeS002G015082X + frequencyEdge 1 = q11EdgeS002G015082F01U := by
  have hBridge1 : q11EdgeS002G015082X = N3.frac (12027956272611515351929) (5026922286208286605000) := rfl
  have hBridge2 : frequencyEdge 1 = N3.frac (3) (2) := by simp only [frequencyEdge, frequencyEdge2Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (5026922286208286605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (5026922286208286605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((12027956272611515351929 : Int) * 2 + (3 : Int) * 5026922286208286605000) * (5026922286208286605000 : Int) = (19568339701923945259429 : Int) * 5026922286208286605000 * 2 := rfl
  have hBridge7 : (q11EdgeS002G015082X + frequencyEdge 1) = N3.frac (19568339701923945259429) (5026922286208286605000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge2).trans (N3.add hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS002G015082F01U = N3.frac (19568339701923945259429) (5026922286208286605000) := rfl
  have hInt9 : (5026922286208286605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (5026922286208286605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (19568339701923945259429 : Int) * 5026922286208286605000 = (19568339701923945259429 : Int) * 5026922286208286605000 := rfl
  have hBridge12 : (q11EdgeS002G015082X + frequencyEdge 1) = q11EdgeS002G015082F01U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS002G015082F01LogArgument_exact : q11EdgeS002G015082F01U ^ 2 + q11EdgeS002G015082Y ^ 2 = q11EdgeS002G015082F01LogArgument := by
  have hBridge1 : q11EdgeS002G015082F01U = N3.frac (19568339701923945259429) (5026922286208286605000) := rfl
  have hInt2 : (5026922286208286605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (5026922286208286605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (25269947671577546949142941369822426025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (19568339701923945259429 : Int) * (19568339701923945259429 : Int) * (25269947671577546949142941369822426025000000 : Int) = (382919918689892918805124165423879322113406041 : Int) * 5026922286208286605000 * 5026922286208286605000 := rfl
  have hBridge6 : (q11EdgeS002G015082F01U * q11EdgeS002G015082F01U) = N3.frac (382919918689892918805124165423879322113406041) (25269947671577546949142941369822426025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G015082F01U ^ 2) = (q11EdgeS002G015082F01U * q11EdgeS002G015082F01U) := pow_two q11EdgeS002G015082F01U
  have hBridge8 : (q11EdgeS002G015082F01U ^ 2) = N3.frac (382919918689892918805124165423879322113406041) (25269947671577546949142941369822426025000000) := hBridge7.trans hBridge6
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
  have hInt20 : ((382919918689892918805124165423879322113406041 : Int) * 1010797906863101877965717654792897041 + (28236632220975157056100000000000000 : Int) * 25269947671577546949142941369822426025000000) * (25269947671577546949142941369822426025000000 : Int) = (383625834495417297731526665423879322113406041 : Int) * 25269947671577546949142941369822426025000000 * 1010797906863101877965717654792897041 := rfl
  have hBridge21 : ((q11EdgeS002G015082F01U ^ 2) + (q11EdgeS002G015082Y ^ 2)) = N3.frac (383625834495417297731526665423879322113406041) (25269947671577546949142941369822426025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS002G015082F01LogArgument = N3.frac (383625834495417297731526665423879322113406041) (25269947671577546949142941369822426025000000) := rfl
  have hInt23 : (25269947671577546949142941369822426025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (25269947671577546949142941369822426025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (383625834495417297731526665423879322113406041 : Int) * 25269947671577546949142941369822426025000000 = (383625834495417297731526665423879322113406041 : Int) * 25269947671577546949142941369822426025000000 := rfl
  have hBridge26 : ((q11EdgeS002G015082F01U ^ 2) + (q11EdgeS002G015082Y ^ 2)) = q11EdgeS002G015082F01LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS002G015082F01AtanArgument_exact : q11EdgeS002G015082F01U / q11EdgeS002G015082Y = q11EdgeS002G015082F01AtanArgument := by
  have hBridge1 : q11EdgeS002G015082F01U = N3.frac (19568339701923945259429) (5026922286208286605000) := rfl
  have hBridge2 : q11EdgeS002G015082Y = N3.frac (168037591690000000) (1005384457241657321) := rfl
  have hInt3 : (5026922286208286605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1005384457241657321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (840187958450000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (168037591690000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (19568339701923945259429 : Int) * 1005384457241657321 * (840187958450000000000 : Int) = (19568339701923945259429 : Int) * 5026922286208286605000 * (168037591690000000 : Int) := rfl
  have hBridge8 : (q11EdgeS002G015082F01U / q11EdgeS002G015082Y) = N3.frac (19568339701923945259429) (840187958450000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS002G015082F01AtanArgument = N3.frac (19568339701923945259429) (840187958450000000000) := rfl
  have hInt10 : (840187958450000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (840187958450000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (19568339701923945259429 : Int) * 840187958450000000000 = (19568339701923945259429 : Int) * 840187958450000000000 := rfl
  have hBridge13 : (q11EdgeS002G015082F01U / q11EdgeS002G015082Y) = q11EdgeS002G015082F01AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS002G015082F01LogK : Int := 4
def q11EdgeS002G015082F01LogDown : Rat := ((130404734863 : Rat) / 137438953472)
def q11EdgeS002G015082F01LogUp : Rat := ((1043237878905 : Rat) / 1099511627776)
def q11EdgeS002G015082F01LogY : Rat := ((-7034218609 : Rat) / 267843688335)
theorem q11EdgeS002G015082F01LogK_exact : logRed q11EdgeS002G015082F01LogArgument = q11EdgeS002G015082F01LogK := by
  have hBridge1 : q11EdgeS002G015082F01LogArgument = N3.frac (383625834495417297731526665423879322113406041) (25269947671577546949142941369822426025000000) := rfl
  have hInt2 : (25269947671577546949142941369822426025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (-2220642820238948168069555196773903581628439 : Int) * 383625834495417297731526665423879322113406041 + (33711821096827837434409610429427155363037424 : Int) * 25269947671577546949142941369822426025000000 = 1 := rfl
  have hBridge4 : q11EdgeS002G015082F01LogArgument.num = (383625834495417297731526665423879322113406041 : Int) ∧ q11EdgeS002G015082F01LogArgument.den = (25269947671577546949142941369822426025000000 : Nat) := N3.canonical hInt2 (-2220642820238948168069555196773903581628439) (33711821096827837434409610429427155363037424) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 148 ≤ 383625834495417297731526665423879322113406041 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (383625834495417297731526665423879322113406041 : Nat) < 2 ^ (148 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 383625834495417297731526665423879322113406041 = 148 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 144 ≤ 25269947671577546949142941369822426025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (25269947671577546949142941369822426025000000 : Nat) < 2 ^ (144 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 25269947671577546949142941369822426025000000 = 144 := N3.log2 hInt8 hInt9
  have hBridge11 : (16 : Rat) = N3.frac (16) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (16 : Int)
  have hInt12 : 0 ≤ (4 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4 rfl
  have hInt13 : ((2 : Int) ^ 4) = 16 := rfl
  have hBridge14 : pow2z (4 : Int) = (16 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (4 : Int) = (16 : Rat) := hBridge14
  have hBridge16 : pow2z (4 : Int) = N3.frac (16) (1) := hBridge15.trans hBridge11
  have hInt17 : (25269947671577546949142941369822426025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (404319162745240751186287061917158816400000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (16 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (383625834495417297731526665423879322113406041 : Int) * 1 * (404319162745240751186287061917158816400000000 : Int) = (383625834495417297731526665423879322113406041 : Int) * 25269947671577546949142941369822426025000000 * (16 : Int) := rfl
  have hBridge22 : (q11EdgeS002G015082F01LogArgument / pow2z (4 : Int)) = N3.frac (383625834495417297731526665423879322113406041) (404319162745240751186287061917158816400000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (404319162745240751186287061917158816400000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 404319162745240751186287061917158816399999999 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (383625834495417297731526665423879322113406041 : Int) * 3 ≤ (4 : Int) * 404319162745240751186287061917158816400000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 466399147494711111550568251396997299259781877 rfl
  have hBridge42 : (q11EdgeS002G015082F01LogArgument / pow2z (4 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (404319162745240751186287061917158816400000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 404319162745240751186287061917158816399999999 rfl
  have hInt45 : (2 : Int) * 404319162745240751186287061917158816400000000 ≤ (383625834495417297731526665423879322113406041 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 342239177995770390822005872437320333540218123 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS002G015082F01LogArgument / pow2z (4 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (148 : Int) - 144 = 4 := rfl
  have he : (Nat.log2 q11EdgeS002G015082F01LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS002G015082F01LogArgument.den : Int) = 4 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 383625834495417297731526665423879322113406041 : Int) - (Nat.log2 25269947671577546949142941369822426025000000 : Int)) = 4
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS002G015082F01LogArgument (4) he hBridge42 hBridge46
theorem q11EdgeS002G015082F01LogDown_exact : rdn (q11EdgeS002G015082F01LogArgument / pow2z q11EdgeS002G015082F01LogK) = q11EdgeS002G015082F01LogDown := by
  have hBridge1 : (16 : Rat) = N3.frac (16) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (16 : Int)
  have hInt2 : 0 ≤ (4 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4 rfl
  have hInt3 : ((2 : Int) ^ 4) = 16 := rfl
  have hBridge4 : pow2z (4 : Int) = (16 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (4 : Int) = (16 : Rat) := hBridge4
  have hBridge6 : pow2z (4 : Int) = N3.frac (16) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS002G015082F01LogK = pow2z (4 : Int) := by simp only [q11EdgeS002G015082F01LogK]
  have hBridge8 : pow2z q11EdgeS002G015082F01LogK = N3.frac (16) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G015082F01LogArgument = N3.frac (383625834495417297731526665423879322113406041) (25269947671577546949142941369822426025000000) := rfl
  have hInt10 : (25269947671577546949142941369822426025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (404319162745240751186287061917158816400000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (16 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (383625834495417297731526665423879322113406041 : Int) * 1 * (404319162745240751186287061917158816400000000 : Int) = (383625834495417297731526665423879322113406041 : Int) * 25269947671577546949142941369822426025000000 * (16 : Int) := rfl
  have hBridge15 : (q11EdgeS002G015082F01LogArgument / pow2z q11EdgeS002G015082F01LogK) = N3.frac (383625834495417297731526665423879322113406041) (404319162745240751186287061917158816400000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (404319162745240751186287061917158816400000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (1043237878904 : Int) * 404319162745240751186287061917158816400000000 ≤ (383625834495417297731526665423879322113406041 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 396505652772379888044011094259339385941794816 rfl
  have hInt18 : (383625834495417297731526665423879322113406041 : Int) * 1099511627776 < ((1043237878904 : Int)+1) * 404319162745240751186287061917158816400000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7813509972860863142275967657819430458205183 rfl
  have hBridge19 : (rdn (q11EdgeS002G015082F01LogArgument / pow2z q11EdgeS002G015082F01LogK)) = N3.frac (1043237878904) 1099511627776 := root129_rdn_cert (1043237878904 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS002G015082F01LogDown = N3.frac (130404734863) (137438953472) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1043237878904 : Int) * 137438953472 = (130404734863 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS002G015082F01LogArgument / pow2z q11EdgeS002G015082F01LogK)) = q11EdgeS002G015082F01LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS002G015082F01LogUp_exact : rup (q11EdgeS002G015082F01LogArgument / pow2z q11EdgeS002G015082F01LogK) = q11EdgeS002G015082F01LogUp := by
  have hBridge1 : (16 : Rat) = N3.frac (16) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (16 : Int)
  have hInt2 : 0 ≤ (4 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4 rfl
  have hInt3 : ((2 : Int) ^ 4) = 16 := rfl
  have hBridge4 : pow2z (4 : Int) = (16 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (4 : Int) = (16 : Rat) := hBridge4
  have hBridge6 : pow2z (4 : Int) = N3.frac (16) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS002G015082F01LogK = pow2z (4 : Int) := by simp only [q11EdgeS002G015082F01LogK]
  have hBridge8 : pow2z q11EdgeS002G015082F01LogK = N3.frac (16) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G015082F01LogArgument = N3.frac (383625834495417297731526665423879322113406041) (25269947671577546949142941369822426025000000) := rfl
  have hInt10 : (25269947671577546949142941369822426025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (404319162745240751186287061917158816400000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (16 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (383625834495417297731526665423879322113406041 : Int) * 1 * (404319162745240751186287061917158816400000000 : Int) = (383625834495417297731526665423879322113406041 : Int) * 25269947671577546949142941369822426025000000 * (16 : Int) := rfl
  have hBridge15 : (q11EdgeS002G015082F01LogArgument / pow2z q11EdgeS002G015082F01LogK) = N3.frac (383625834495417297731526665423879322113406041) (404319162745240751186287061917158816400000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (404319162745240751186287061917158816400000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((1043237878905 : Int)-1) * 404319162745240751186287061917158816400000000 < (383625834495417297731526665423879322113406041 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 396505652772379888044011094259339385941794815 rfl
  have hInt18 : (383625834495417297731526665423879322113406041 : Int) * 1099511627776 ≤ (1043237878905 : Int) * 404319162745240751186287061917158816400000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 7813509972860863142275967657819430458205184 rfl
  have hBridge19 : (rup (q11EdgeS002G015082F01LogArgument / pow2z q11EdgeS002G015082F01LogK)) = N3.frac (1043237878905) 1099511627776 := root129_rup_cert (1043237878905 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS002G015082F01LogUp = N3.frac (1043237878905) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1043237878905 : Int) * 1099511627776 = (1043237878905 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS002G015082F01LogArgument / pow2z q11EdgeS002G015082F01LogK)) = q11EdgeS002G015082F01LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS002G015082F01LogY_exact : logCoordinate q11EdgeS002G015082F01LogDown = q11EdgeS002G015082F01LogY := by
  have hBridge1 : q11EdgeS002G015082F01LogDown = N3.frac (130404734863) (137438953472) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((130404734863 : Int) * 1 - (1 : Int) * 137438953472) * (137438953472 : Int) = (-7034218609 : Int) * 137438953472 * 1 := rfl
  have hBridge7 : (q11EdgeS002G015082F01LogDown - (1 : Rat)) = N3.frac (-7034218609) (137438953472) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((130404734863 : Int) * 1 + (1 : Int) * 137438953472) * (137438953472 : Int) = (267843688335 : Int) * 137438953472 * 1 := rfl
  have hBridge13 : (q11EdgeS002G015082F01LogDown + (1 : Rat)) = N3.frac (267843688335) (137438953472) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (267843688335 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (267843688335 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-7034218609 : Int) * 137438953472 * (267843688335 : Int) = (-7034218609 : Int) * 137438953472 * (267843688335 : Int) := rfl
  have hBridge19 : ((q11EdgeS002G015082F01LogDown - (1 : Rat)) / (q11EdgeS002G015082F01LogDown + (1 : Rat))) = N3.frac (-7034218609) (267843688335) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS002G015082F01LogDown = ((q11EdgeS002G015082F01LogDown - (1 : Rat)) / (q11EdgeS002G015082F01LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS002G015082F01LogDown = N3.frac (-7034218609) (267843688335) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS002G015082F01LogY = N3.frac (-7034218609) (267843688335) := rfl
  have hInt23 : (267843688335 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (267843688335 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-7034218609 : Int) * 267843688335 = (-7034218609 : Int) * 267843688335 := rfl
  have hBridge26 : logCoordinate q11EdgeS002G015082F01LogDown = q11EdgeS002G015082F01LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS002G015082F01LogH0 : Rat := ((13304914380106640753890149602240973383778507803353377359528427167654416896556597448366372668837891021040470185446612 : Rat) / 13301854956476751717732302614697479550576897618294904839923874793482267793852160597446976532187915087463224052734375)
def q11EdgeS002G015082F01LogH1 : Rat := ((61831231198832565120694761255962317370378319581217406698062965258570173826051023292210934477 : Rat) / 185416925012170959998528757952645058445877328689950738950343974254503867557064596423940234375)
def q11EdgeS002G015082F01LogH2 : Rat := ((517166702026334362758298034785577706812090331692664203642917121823392 : Rat) / 2584559536505055525128698208861590470981471704866785533682128899734375)
def q11EdgeS002G015082F01LogH3 : Rat := ((5149424687641831183025382687363577934503484357 : Rat) / 36026635633725177474694774301501187293765154375)
def q11EdgeS002G015082F01LogH4 : Rat := ((7975636134068844271196 : Rat) / 71740241380896615072225)
def q11EdgeS002G015082F01LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS002G015082F01LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS002G015082F01LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS002G015082F01LogP1 : Rat := ((49480231439201894881 : Rat) / 71740241380896615072225)
def q11EdgeS002G015082F01LogP2 : Rat := ((2448293303276983621597499489060974004161 : Rat) / 5146662233389311067813539185928741041966450625)
def q11EdgeS002G015082F01LogP3 : Rat := ((121142119277193264603574877140742618697890355165993178599841 : Rat) / 369222790929293646446956886980227210140210243552397933383161271390625)
def q11EdgeS002G015082F01LogP4 : Rat := ((5994140098870924100672408247861075611497463445912890687622680576641425645313921 : Rat) / 26488132144595851428361251136092151206553904098564391278620567750643409651009228060562890625)
def q11EdgeS002G015082F01LogP5 : Rat := ((296591439371133853291032569081323785859558271030327572471292520639531307512964768898893321287938401 : Rat) / 1900264993782393102533186087813925650082413945470700691417696399068895399121737228206710933169702155351889150390625)
def q11EdgeS002G015082F01LogP6 : Rat := ((14675413062969719970045617125575921015728416945955882273704832837348803867598484475396495156272612208788712129205225281 : Rat) / 136325469341616886604424698967790037136870441480255648976958993584816198477459148827516093507915512558224436134229131049930184121337890625)
theorem q11EdgeS002G015082F01LogH6_exact : hsum (q11EdgeS002G015082F01LogY ^ 2) 6 0 = q11EdgeS002G015082F01LogH6 := by
  have hBridge1 : q11EdgeS002G015082F01LogY = N3.frac (-7034218609) (267843688335) := rfl
  have hInt2 : (267843688335 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (267843688335 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (71740241380896615072225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-7034218609 : Int) * (-7034218609 : Int) * (71740241380896615072225 : Int) = (49480231439201894881 : Int) * 267843688335 * 267843688335 := rfl
  have hBridge6 : (q11EdgeS002G015082F01LogY * q11EdgeS002G015082F01LogY) = N3.frac (49480231439201894881) (71740241380896615072225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G015082F01LogY ^ 2) = (q11EdgeS002G015082F01LogY * q11EdgeS002G015082F01LogY) := pow_two q11EdgeS002G015082F01LogY
  have hBridge8 : (q11EdgeS002G015082F01LogY ^ 2) = N3.frac (49480231439201894881) (71740241380896615072225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G015082F01LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS002G015082F01LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS002G015082F01LogH5_exact : hsum (q11EdgeS002G015082F01LogY ^ 2) 5 1 = q11EdgeS002G015082F01LogH5 := by
  have hBridge1 : q11EdgeS002G015082F01LogY = N3.frac (-7034218609) (267843688335) := rfl
  have hInt2 : (267843688335 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (267843688335 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (71740241380896615072225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-7034218609 : Int) * (-7034218609 : Int) * (71740241380896615072225 : Int) = (49480231439201894881 : Int) * 267843688335 * 267843688335 := rfl
  have hBridge6 : (q11EdgeS002G015082F01LogY * q11EdgeS002G015082F01LogY) = N3.frac (49480231439201894881) (71740241380896615072225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G015082F01LogY ^ 2) = (q11EdgeS002G015082F01LogY * q11EdgeS002G015082F01LogY) := pow_two q11EdgeS002G015082F01LogY
  have hBridge8 : (q11EdgeS002G015082F01LogY ^ 2) = N3.frac (49480231439201894881) (71740241380896615072225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G015082F01LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G015082F01LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (71740241380896615072225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (49480231439201894881 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 71740241380896615072225 * 1 := rfl
  have hBridge23 : ((q11EdgeS002G015082F01LogY ^ 2) * q11EdgeS002G015082F01LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS002G015082F01LogY ^ 2) * q11EdgeS002G015082F01LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS002G015082F01LogY ^ 2) * q11EdgeS002G015082F01LogH6)) = q11EdgeS002G015082F01LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G015082F01LogY ^ 2) 5 0 q11EdgeS002G015082F01LogH6 q11EdgeS002G015082F01LogH5 q11EdgeS002G015082F01LogH6_exact hBridge32
theorem q11EdgeS002G015082F01LogH4_exact : hsum (q11EdgeS002G015082F01LogY ^ 2) 4 2 = q11EdgeS002G015082F01LogH4 := by
  have hBridge1 : q11EdgeS002G015082F01LogY = N3.frac (-7034218609) (267843688335) := rfl
  have hInt2 : (267843688335 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (267843688335 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (71740241380896615072225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-7034218609 : Int) * (-7034218609 : Int) * (71740241380896615072225 : Int) = (49480231439201894881 : Int) * 267843688335 * 267843688335 := rfl
  have hBridge6 : (q11EdgeS002G015082F01LogY * q11EdgeS002G015082F01LogY) = N3.frac (49480231439201894881) (71740241380896615072225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G015082F01LogY ^ 2) = (q11EdgeS002G015082F01LogY * q11EdgeS002G015082F01LogY) := pow_two q11EdgeS002G015082F01LogY
  have hBridge8 : (q11EdgeS002G015082F01LogY ^ 2) = N3.frac (49480231439201894881) (71740241380896615072225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G015082F01LogH4 = N3.frac (7975636134068844271196) (71740241380896615072225) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G015082F01LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (71740241380896615072225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (71740241380896615072225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (49480231439201894881 : Int) * (1 : Int) * (71740241380896615072225 : Int) = (4498202858109263171 : Int) * 71740241380896615072225 * 11 := rfl
  have hBridge23 : ((q11EdgeS002G015082F01LogY ^ 2) * q11EdgeS002G015082F01LogH5) = N3.frac (4498202858109263171) (71740241380896615072225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (71740241380896615072225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (71740241380896615072225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 71740241380896615072225 + (4498202858109263171 : Int) * 9) * (71740241380896615072225 : Int) = (7975636134068844271196 : Int) * 9 * 71740241380896615072225 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS002G015082F01LogY ^ 2) * q11EdgeS002G015082F01LogH5)) = N3.frac (7975636134068844271196) (71740241380896615072225) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (71740241380896615072225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (71740241380896615072225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (7975636134068844271196 : Int) * 71740241380896615072225 = (7975636134068844271196 : Int) * 71740241380896615072225 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS002G015082F01LogY ^ 2) * q11EdgeS002G015082F01LogH5)) = q11EdgeS002G015082F01LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G015082F01LogY ^ 2) 4 1 q11EdgeS002G015082F01LogH5 q11EdgeS002G015082F01LogH4 q11EdgeS002G015082F01LogH5_exact hBridge32
theorem q11EdgeS002G015082F01LogH3_exact : hsum (q11EdgeS002G015082F01LogY ^ 2) 3 3 = q11EdgeS002G015082F01LogH3 := by
  have hBridge1 : q11EdgeS002G015082F01LogY = N3.frac (-7034218609) (267843688335) := rfl
  have hInt2 : (267843688335 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (267843688335 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (71740241380896615072225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-7034218609 : Int) * (-7034218609 : Int) * (71740241380896615072225 : Int) = (49480231439201894881 : Int) * 267843688335 * 267843688335 := rfl
  have hBridge6 : (q11EdgeS002G015082F01LogY * q11EdgeS002G015082F01LogY) = N3.frac (49480231439201894881) (71740241380896615072225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G015082F01LogY ^ 2) = (q11EdgeS002G015082F01LogY * q11EdgeS002G015082F01LogY) := pow_two q11EdgeS002G015082F01LogY
  have hBridge8 : (q11EdgeS002G015082F01LogY ^ 2) = N3.frac (49480231439201894881) (71740241380896615072225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G015082F01LogH3 = N3.frac (5149424687641831183025382687363577934503484357) (36026635633725177474694774301501187293765154375) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G015082F01LogH4 = N3.frac (7975636134068844271196) (71740241380896615072225) := rfl
  have hInt19 : (71740241380896615072225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (71740241380896615072225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (5146662233389311067813539185928741041966450625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (49480231439201894881 : Int) * (7975636134068844271196 : Int) * (5146662233389311067813539185928741041966450625 : Int) = (394636321788587887406214490690984648147676 : Int) * 71740241380896615072225 * 71740241380896615072225 := rfl
  have hBridge23 : ((q11EdgeS002G015082F01LogY ^ 2) * q11EdgeS002G015082F01LogH4) = N3.frac (394636321788587887406214490690984648147676) (5146662233389311067813539185928741041966450625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (5146662233389311067813539185928741041966450625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (36026635633725177474694774301501187293765154375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 5146662233389311067813539185928741041966450625 + (394636321788587887406214490690984648147676 : Int) * 7) * (36026635633725177474694774301501187293765154375 : Int) = (5149424687641831183025382687363577934503484357 : Int) * 7 * 5146662233389311067813539185928741041966450625 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS002G015082F01LogY ^ 2) * q11EdgeS002G015082F01LogH4)) = N3.frac (5149424687641831183025382687363577934503484357) (36026635633725177474694774301501187293765154375) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (36026635633725177474694774301501187293765154375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (36026635633725177474694774301501187293765154375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (5149424687641831183025382687363577934503484357 : Int) * 36026635633725177474694774301501187293765154375 = (5149424687641831183025382687363577934503484357 : Int) * 36026635633725177474694774301501187293765154375 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS002G015082F01LogY ^ 2) * q11EdgeS002G015082F01LogH4)) = q11EdgeS002G015082F01LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G015082F01LogY ^ 2) 3 2 q11EdgeS002G015082F01LogH4 q11EdgeS002G015082F01LogH3 q11EdgeS002G015082F01LogH4_exact hBridge32
theorem q11EdgeS002G015082F01LogH2_exact : hsum (q11EdgeS002G015082F01LogY ^ 2) 2 4 = q11EdgeS002G015082F01LogH2 := by
  have hBridge1 : q11EdgeS002G015082F01LogY = N3.frac (-7034218609) (267843688335) := rfl
  have hInt2 : (267843688335 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (267843688335 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (71740241380896615072225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-7034218609 : Int) * (-7034218609 : Int) * (71740241380896615072225 : Int) = (49480231439201894881 : Int) * 267843688335 * 267843688335 := rfl
  have hBridge6 : (q11EdgeS002G015082F01LogY * q11EdgeS002G015082F01LogY) = N3.frac (49480231439201894881) (71740241380896615072225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G015082F01LogY ^ 2) = (q11EdgeS002G015082F01LogY * q11EdgeS002G015082F01LogY) := pow_two q11EdgeS002G015082F01LogY
  have hBridge8 : (q11EdgeS002G015082F01LogY ^ 2) = N3.frac (49480231439201894881) (71740241380896615072225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G015082F01LogH2 = N3.frac (517166702026334362758298034785577706812090331692664203642917121823392) (2584559536505055525128698208861590470981471704866785533682128899734375) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G015082F01LogH3 = N3.frac (5149424687641831183025382687363577934503484357) (36026635633725177474694774301501187293765154375) := rfl
  have hInt19 : (71740241380896615072225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (36026635633725177474694774301501187293765154375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (2584559536505055525128698208861590470981471704866785533682128899734375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (49480231439201894881 : Int) * (5149424687641831183025382687363577934503484357 : Int) * (2584559536505055525128698208861590470981471704866785533682128899734375 : Int) = (254794725323257732558393013259612615795990719307096906491341876517 : Int) * 71740241380896615072225 * 36026635633725177474694774301501187293765154375 := rfl
  have hBridge23 : ((q11EdgeS002G015082F01LogY ^ 2) * q11EdgeS002G015082F01LogH3) = N3.frac (254794725323257732558393013259612615795990719307096906491341876517) (2584559536505055525128698208861590470981471704866785533682128899734375) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2584559536505055525128698208861590470981471704866785533682128899734375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2584559536505055525128698208861590470981471704866785533682128899734375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 2584559536505055525128698208861590470981471704866785533682128899734375 + (254794725323257732558393013259612615795990719307096906491341876517 : Int) * 5) * (2584559536505055525128698208861590470981471704866785533682128899734375 : Int) = (517166702026334362758298034785577706812090331692664203642917121823392 : Int) * 5 * 2584559536505055525128698208861590470981471704866785533682128899734375 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS002G015082F01LogY ^ 2) * q11EdgeS002G015082F01LogH3)) = N3.frac (517166702026334362758298034785577706812090331692664203642917121823392) (2584559536505055525128698208861590470981471704866785533682128899734375) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (2584559536505055525128698208861590470981471704866785533682128899734375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (2584559536505055525128698208861590470981471704866785533682128899734375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (517166702026334362758298034785577706812090331692664203642917121823392 : Int) * 2584559536505055525128698208861590470981471704866785533682128899734375 = (517166702026334362758298034785577706812090331692664203642917121823392 : Int) * 2584559536505055525128698208861590470981471704866785533682128899734375 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS002G015082F01LogY ^ 2) * q11EdgeS002G015082F01LogH3)) = q11EdgeS002G015082F01LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G015082F01LogY ^ 2) 2 3 q11EdgeS002G015082F01LogH3 q11EdgeS002G015082F01LogH2 q11EdgeS002G015082F01LogH3_exact hBridge32
theorem q11EdgeS002G015082F01LogH1_exact : hsum (q11EdgeS002G015082F01LogY ^ 2) 1 5 = q11EdgeS002G015082F01LogH1 := by
  have hBridge1 : q11EdgeS002G015082F01LogY = N3.frac (-7034218609) (267843688335) := rfl
  have hInt2 : (267843688335 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (267843688335 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (71740241380896615072225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-7034218609 : Int) * (-7034218609 : Int) * (71740241380896615072225 : Int) = (49480231439201894881 : Int) * 267843688335 * 267843688335 := rfl
  have hBridge6 : (q11EdgeS002G015082F01LogY * q11EdgeS002G015082F01LogY) = N3.frac (49480231439201894881) (71740241380896615072225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G015082F01LogY ^ 2) = (q11EdgeS002G015082F01LogY * q11EdgeS002G015082F01LogY) := pow_two q11EdgeS002G015082F01LogY
  have hBridge8 : (q11EdgeS002G015082F01LogY ^ 2) = N3.frac (49480231439201894881) (71740241380896615072225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G015082F01LogH1 = N3.frac (61831231198832565120694761255962317370378319581217406698062965258570173826051023292210934477) (185416925012170959998528757952645058445877328689950738950343974254503867557064596423940234375) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G015082F01LogH2 = N3.frac (517166702026334362758298034785577706812090331692664203642917121823392) (2584559536505055525128698208861590470981471704866785533682128899734375) := rfl
  have hInt19 : (71740241380896615072225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (2584559536505055525128698208861590470981471704866785533682128899734375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (185416925012170959998528757952645058445877328689950738950343974254503867557064596423940234375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (49480231439201894881 : Int) * (517166702026334362758298034785577706812090331692664203642917121823392 : Int) * (185416925012170959998528757952645058445877328689950738950343974254503867557064596423940234375 : Int) = (25589528108911787851841938413964555085876684567160381281640507068884640362824484230856352 : Int) * 71740241380896615072225 * 2584559536505055525128698208861590470981471704866785533682128899734375 := rfl
  have hBridge23 : ((q11EdgeS002G015082F01LogY ^ 2) * q11EdgeS002G015082F01LogH2) = N3.frac (25589528108911787851841938413964555085876684567160381281640507068884640362824484230856352) (185416925012170959998528757952645058445877328689950738950343974254503867557064596423940234375) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (185416925012170959998528757952645058445877328689950738950343974254503867557064596423940234375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (185416925012170959998528757952645058445877328689950738950343974254503867557064596423940234375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 185416925012170959998528757952645058445877328689950738950343974254503867557064596423940234375 + (25589528108911787851841938413964555085876684567160381281640507068884640362824484230856352 : Int) * 3) * (185416925012170959998528757952645058445877328689950738950343974254503867557064596423940234375 : Int) = (61831231198832565120694761255962317370378319581217406698062965258570173826051023292210934477 : Int) * 3 * 185416925012170959998528757952645058445877328689950738950343974254503867557064596423940234375 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS002G015082F01LogY ^ 2) * q11EdgeS002G015082F01LogH2)) = N3.frac (61831231198832565120694761255962317370378319581217406698062965258570173826051023292210934477) (185416925012170959998528757952645058445877328689950738950343974254503867557064596423940234375) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (185416925012170959998528757952645058445877328689950738950343974254503867557064596423940234375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (185416925012170959998528757952645058445877328689950738950343974254503867557064596423940234375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (61831231198832565120694761255962317370378319581217406698062965258570173826051023292210934477 : Int) * 185416925012170959998528757952645058445877328689950738950343974254503867557064596423940234375 = (61831231198832565120694761255962317370378319581217406698062965258570173826051023292210934477 : Int) * 185416925012170959998528757952645058445877328689950738950343974254503867557064596423940234375 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS002G015082F01LogY ^ 2) * q11EdgeS002G015082F01LogH2)) = q11EdgeS002G015082F01LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G015082F01LogY ^ 2) 1 4 q11EdgeS002G015082F01LogH2 q11EdgeS002G015082F01LogH1 q11EdgeS002G015082F01LogH2_exact hBridge32
theorem q11EdgeS002G015082F01LogH0_exact : hsum (q11EdgeS002G015082F01LogY ^ 2) 0 6 = q11EdgeS002G015082F01LogH0 := by
  have hBridge1 : q11EdgeS002G015082F01LogY = N3.frac (-7034218609) (267843688335) := rfl
  have hInt2 : (267843688335 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (267843688335 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (71740241380896615072225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-7034218609 : Int) * (-7034218609 : Int) * (71740241380896615072225 : Int) = (49480231439201894881 : Int) * 267843688335 * 267843688335 := rfl
  have hBridge6 : (q11EdgeS002G015082F01LogY * q11EdgeS002G015082F01LogY) = N3.frac (49480231439201894881) (71740241380896615072225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G015082F01LogY ^ 2) = (q11EdgeS002G015082F01LogY * q11EdgeS002G015082F01LogY) := pow_two q11EdgeS002G015082F01LogY
  have hBridge8 : (q11EdgeS002G015082F01LogY ^ 2) = N3.frac (49480231439201894881) (71740241380896615072225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G015082F01LogH0 = N3.frac (13304914380106640753890149602240973383778507803353377359528427167654416896556597448366372668837891021040470185446612) (13301854956476751717732302614697479550576897618294904839923874793482267793852160597446976532187915087463224052734375) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G015082F01LogH1 = N3.frac (61831231198832565120694761255962317370378319581217406698062965258570173826051023292210934477) (185416925012170959998528757952645058445877328689950738950343974254503867557064596423940234375) := rfl
  have hInt19 : (71740241380896615072225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (185416925012170959998528757952645058445877328689950738950343974254503867557064596423940234375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (13301854956476751717732302614697479550576897618294904839923874793482267793852160597446976532187915087463224052734375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (49480231439201894881 : Int) * (61831231198832565120694761255962317370378319581217406698062965258570173826051023292210934477 : Int) * (13301854956476751717732302614697479550576897618294904839923874793482267793852160597446976532187915087463224052734375 : Int) = (3059423629889036157846987543493833201610185058472519604552374172149102704436850919396136649975933577246132712237 : Int) * 71740241380896615072225 * 185416925012170959998528757952645058445877328689950738950343974254503867557064596423940234375 := rfl
  have hBridge23 : ((q11EdgeS002G015082F01LogY ^ 2) * q11EdgeS002G015082F01LogH1) = N3.frac (3059423629889036157846987543493833201610185058472519604552374172149102704436850919396136649975933577246132712237) (13301854956476751717732302614697479550576897618294904839923874793482267793852160597446976532187915087463224052734375) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (13301854956476751717732302614697479550576897618294904839923874793482267793852160597446976532187915087463224052734375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (13301854956476751717732302614697479550576897618294904839923874793482267793852160597446976532187915087463224052734375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 13301854956476751717732302614697479550576897618294904839923874793482267793852160597446976532187915087463224052734375 + (3059423629889036157846987543493833201610185058472519604552374172149102704436850919396136649975933577246132712237 : Int) * 1) * (13301854956476751717732302614697479550576897618294904839923874793482267793852160597446976532187915087463224052734375 : Int) = (13304914380106640753890149602240973383778507803353377359528427167654416896556597448366372668837891021040470185446612 : Int) * 1 * 13301854956476751717732302614697479550576897618294904839923874793482267793852160597446976532187915087463224052734375 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS002G015082F01LogY ^ 2) * q11EdgeS002G015082F01LogH1)) = N3.frac (13304914380106640753890149602240973383778507803353377359528427167654416896556597448366372668837891021040470185446612) (13301854956476751717732302614697479550576897618294904839923874793482267793852160597446976532187915087463224052734375) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (13301854956476751717732302614697479550576897618294904839923874793482267793852160597446976532187915087463224052734375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (13301854956476751717732302614697479550576897618294904839923874793482267793852160597446976532187915087463224052734375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (13304914380106640753890149602240973383778507803353377359528427167654416896556597448366372668837891021040470185446612 : Int) * 13301854956476751717732302614697479550576897618294904839923874793482267793852160597446976532187915087463224052734375 = (13304914380106640753890149602240973383778507803353377359528427167654416896556597448366372668837891021040470185446612 : Int) * 13301854956476751717732302614697479550576897618294904839923874793482267793852160597446976532187915087463224052734375 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS002G015082F01LogY ^ 2) * q11EdgeS002G015082F01LogH1)) = q11EdgeS002G015082F01LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G015082F01LogY ^ 2) 0 5 q11EdgeS002G015082F01LogH1 q11EdgeS002G015082F01LogH0 q11EdgeS002G015082F01LogH1_exact hBridge32
theorem q11EdgeS002G015082F01LogP0_exact : (q11EdgeS002G015082F01LogY ^ 2) ^ (0 : Nat) = q11EdgeS002G015082F01LogP0 := by
  have hBridge1 : q11EdgeS002G015082F01LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS002G015082F01LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS002G015082F01LogP1_exact : (q11EdgeS002G015082F01LogY ^ 2) ^ (1 : Nat) = q11EdgeS002G015082F01LogP1 := by
  have hBridge1 : q11EdgeS002G015082F01LogP1 = N3.frac (49480231439201894881) (71740241380896615072225) := rfl
  have hBridge2 : q11EdgeS002G015082F01LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS002G015082F01LogY = N3.frac (-7034218609) (267843688335) := rfl
  have hInt4 : (267843688335 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (267843688335 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (71740241380896615072225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-7034218609 : Int) * (-7034218609 : Int) * (71740241380896615072225 : Int) = (49480231439201894881 : Int) * 267843688335 * 267843688335 := rfl
  have hBridge8 : (q11EdgeS002G015082F01LogY * q11EdgeS002G015082F01LogY) = N3.frac (49480231439201894881) (71740241380896615072225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G015082F01LogY ^ 2) = (q11EdgeS002G015082F01LogY * q11EdgeS002G015082F01LogY) := pow_two q11EdgeS002G015082F01LogY
  have hBridge10 : (q11EdgeS002G015082F01LogY ^ 2) = N3.frac (49480231439201894881) (71740241380896615072225) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (71740241380896615072225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (71740241380896615072225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (49480231439201894881 : Int) * (71740241380896615072225 : Int) = (49480231439201894881 : Int) * 1 * 71740241380896615072225 := rfl
  have hBridge15 : (q11EdgeS002G015082F01LogP0 * (q11EdgeS002G015082F01LogY ^ 2)) = N3.frac (49480231439201894881) (71740241380896615072225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (71740241380896615072225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (71740241380896615072225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (49480231439201894881 : Int) * 71740241380896615072225 = (49480231439201894881 : Int) * 71740241380896615072225 := rfl
  have hBridge19 : (q11EdgeS002G015082F01LogP0 * (q11EdgeS002G015082F01LogY ^ 2)) = q11EdgeS002G015082F01LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G015082F01LogY ^ 2) 0 q11EdgeS002G015082F01LogP0 q11EdgeS002G015082F01LogP1 q11EdgeS002G015082F01LogP0_exact hBridge19
theorem q11EdgeS002G015082F01LogP2_exact : (q11EdgeS002G015082F01LogY ^ 2) ^ (2 : Nat) = q11EdgeS002G015082F01LogP2 := by
  have hBridge1 : q11EdgeS002G015082F01LogP2 = N3.frac (2448293303276983621597499489060974004161) (5146662233389311067813539185928741041966450625) := rfl
  have hBridge2 : q11EdgeS002G015082F01LogP1 = N3.frac (49480231439201894881) (71740241380896615072225) := rfl
  have hBridge3 : q11EdgeS002G015082F01LogY = N3.frac (-7034218609) (267843688335) := rfl
  have hInt4 : (267843688335 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (267843688335 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (71740241380896615072225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-7034218609 : Int) * (-7034218609 : Int) * (71740241380896615072225 : Int) = (49480231439201894881 : Int) * 267843688335 * 267843688335 := rfl
  have hBridge8 : (q11EdgeS002G015082F01LogY * q11EdgeS002G015082F01LogY) = N3.frac (49480231439201894881) (71740241380896615072225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G015082F01LogY ^ 2) = (q11EdgeS002G015082F01LogY * q11EdgeS002G015082F01LogY) := pow_two q11EdgeS002G015082F01LogY
  have hBridge10 : (q11EdgeS002G015082F01LogY ^ 2) = N3.frac (49480231439201894881) (71740241380896615072225) := hBridge9.trans hBridge8
  have hInt11 : (71740241380896615072225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (71740241380896615072225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (5146662233389311067813539185928741041966450625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (49480231439201894881 : Int) * (49480231439201894881 : Int) * (5146662233389311067813539185928741041966450625 : Int) = (2448293303276983621597499489060974004161 : Int) * 71740241380896615072225 * 71740241380896615072225 := rfl
  have hBridge15 : (q11EdgeS002G015082F01LogP1 * (q11EdgeS002G015082F01LogY ^ 2)) = N3.frac (2448293303276983621597499489060974004161) (5146662233389311067813539185928741041966450625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (5146662233389311067813539185928741041966450625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (5146662233389311067813539185928741041966450625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (2448293303276983621597499489060974004161 : Int) * 5146662233389311067813539185928741041966450625 = (2448293303276983621597499489060974004161 : Int) * 5146662233389311067813539185928741041966450625 := rfl
  have hBridge19 : (q11EdgeS002G015082F01LogP1 * (q11EdgeS002G015082F01LogY ^ 2)) = q11EdgeS002G015082F01LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G015082F01LogY ^ 2) 1 q11EdgeS002G015082F01LogP1 q11EdgeS002G015082F01LogP2 q11EdgeS002G015082F01LogP1_exact hBridge19
theorem q11EdgeS002G015082F01LogP3_exact : (q11EdgeS002G015082F01LogY ^ 2) ^ (3 : Nat) = q11EdgeS002G015082F01LogP3 := by
  have hBridge1 : q11EdgeS002G015082F01LogP3 = N3.frac (121142119277193264603574877140742618697890355165993178599841) (369222790929293646446956886980227210140210243552397933383161271390625) := rfl
  have hBridge2 : q11EdgeS002G015082F01LogP2 = N3.frac (2448293303276983621597499489060974004161) (5146662233389311067813539185928741041966450625) := rfl
  have hBridge3 : q11EdgeS002G015082F01LogY = N3.frac (-7034218609) (267843688335) := rfl
  have hInt4 : (267843688335 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (267843688335 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (71740241380896615072225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-7034218609 : Int) * (-7034218609 : Int) * (71740241380896615072225 : Int) = (49480231439201894881 : Int) * 267843688335 * 267843688335 := rfl
  have hBridge8 : (q11EdgeS002G015082F01LogY * q11EdgeS002G015082F01LogY) = N3.frac (49480231439201894881) (71740241380896615072225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G015082F01LogY ^ 2) = (q11EdgeS002G015082F01LogY * q11EdgeS002G015082F01LogY) := pow_two q11EdgeS002G015082F01LogY
  have hBridge10 : (q11EdgeS002G015082F01LogY ^ 2) = N3.frac (49480231439201894881) (71740241380896615072225) := hBridge9.trans hBridge8
  have hInt11 : (5146662233389311067813539185928741041966450625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (71740241380896615072225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (369222790929293646446956886980227210140210243552397933383161271390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (2448293303276983621597499489060974004161 : Int) * (49480231439201894881 : Int) * (369222790929293646446956886980227210140210243552397933383161271390625 : Int) = (121142119277193264603574877140742618697890355165993178599841 : Int) * 5146662233389311067813539185928741041966450625 * 71740241380896615072225 := rfl
  have hBridge15 : (q11EdgeS002G015082F01LogP2 * (q11EdgeS002G015082F01LogY ^ 2)) = N3.frac (121142119277193264603574877140742618697890355165993178599841) (369222790929293646446956886980227210140210243552397933383161271390625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (369222790929293646446956886980227210140210243552397933383161271390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (369222790929293646446956886980227210140210243552397933383161271390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (121142119277193264603574877140742618697890355165993178599841 : Int) * 369222790929293646446956886980227210140210243552397933383161271390625 = (121142119277193264603574877140742618697890355165993178599841 : Int) * 369222790929293646446956886980227210140210243552397933383161271390625 := rfl
  have hBridge19 : (q11EdgeS002G015082F01LogP2 * (q11EdgeS002G015082F01LogY ^ 2)) = q11EdgeS002G015082F01LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G015082F01LogY ^ 2) 2 q11EdgeS002G015082F01LogP2 q11EdgeS002G015082F01LogP3 q11EdgeS002G015082F01LogP2_exact hBridge19
theorem q11EdgeS002G015082F01LogP4_exact : (q11EdgeS002G015082F01LogY ^ 2) ^ (4 : Nat) = q11EdgeS002G015082F01LogP4 := by
  have hBridge1 : q11EdgeS002G015082F01LogP4 = N3.frac (5994140098870924100672408247861075611497463445912890687622680576641425645313921) (26488132144595851428361251136092151206553904098564391278620567750643409651009228060562890625) := rfl
  have hBridge2 : q11EdgeS002G015082F01LogP3 = N3.frac (121142119277193264603574877140742618697890355165993178599841) (369222790929293646446956886980227210140210243552397933383161271390625) := rfl
  have hBridge3 : q11EdgeS002G015082F01LogY = N3.frac (-7034218609) (267843688335) := rfl
  have hInt4 : (267843688335 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (267843688335 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (71740241380896615072225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-7034218609 : Int) * (-7034218609 : Int) * (71740241380896615072225 : Int) = (49480231439201894881 : Int) * 267843688335 * 267843688335 := rfl
  have hBridge8 : (q11EdgeS002G015082F01LogY * q11EdgeS002G015082F01LogY) = N3.frac (49480231439201894881) (71740241380896615072225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G015082F01LogY ^ 2) = (q11EdgeS002G015082F01LogY * q11EdgeS002G015082F01LogY) := pow_two q11EdgeS002G015082F01LogY
  have hBridge10 : (q11EdgeS002G015082F01LogY ^ 2) = N3.frac (49480231439201894881) (71740241380896615072225) := hBridge9.trans hBridge8
  have hInt11 : (369222790929293646446956886980227210140210243552397933383161271390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (71740241380896615072225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (26488132144595851428361251136092151206553904098564391278620567750643409651009228060562890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (121142119277193264603574877140742618697890355165993178599841 : Int) * (49480231439201894881 : Int) * (26488132144595851428361251136092151206553904098564391278620567750643409651009228060562890625 : Int) = (5994140098870924100672408247861075611497463445912890687622680576641425645313921 : Int) * 369222790929293646446956886980227210140210243552397933383161271390625 * 71740241380896615072225 := rfl
  have hBridge15 : (q11EdgeS002G015082F01LogP3 * (q11EdgeS002G015082F01LogY ^ 2)) = N3.frac (5994140098870924100672408247861075611497463445912890687622680576641425645313921) (26488132144595851428361251136092151206553904098564391278620567750643409651009228060562890625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (26488132144595851428361251136092151206553904098564391278620567750643409651009228060562890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (26488132144595851428361251136092151206553904098564391278620567750643409651009228060562890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (5994140098870924100672408247861075611497463445912890687622680576641425645313921 : Int) * 26488132144595851428361251136092151206553904098564391278620567750643409651009228060562890625 = (5994140098870924100672408247861075611497463445912890687622680576641425645313921 : Int) * 26488132144595851428361251136092151206553904098564391278620567750643409651009228060562890625 := rfl
  have hBridge19 : (q11EdgeS002G015082F01LogP3 * (q11EdgeS002G015082F01LogY ^ 2)) = q11EdgeS002G015082F01LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G015082F01LogY ^ 2) 3 q11EdgeS002G015082F01LogP3 q11EdgeS002G015082F01LogP4 q11EdgeS002G015082F01LogP3_exact hBridge19
theorem q11EdgeS002G015082F01LogP5_exact : (q11EdgeS002G015082F01LogY ^ 2) ^ (5 : Nat) = q11EdgeS002G015082F01LogP5 := by
  have hBridge1 : q11EdgeS002G015082F01LogP5 = N3.frac (296591439371133853291032569081323785859558271030327572471292520639531307512964768898893321287938401) (1900264993782393102533186087813925650082413945470700691417696399068895399121737228206710933169702155351889150390625) := rfl
  have hBridge2 : q11EdgeS002G015082F01LogP4 = N3.frac (5994140098870924100672408247861075611497463445912890687622680576641425645313921) (26488132144595851428361251136092151206553904098564391278620567750643409651009228060562890625) := rfl
  have hBridge3 : q11EdgeS002G015082F01LogY = N3.frac (-7034218609) (267843688335) := rfl
  have hInt4 : (267843688335 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (267843688335 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (71740241380896615072225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-7034218609 : Int) * (-7034218609 : Int) * (71740241380896615072225 : Int) = (49480231439201894881 : Int) * 267843688335 * 267843688335 := rfl
  have hBridge8 : (q11EdgeS002G015082F01LogY * q11EdgeS002G015082F01LogY) = N3.frac (49480231439201894881) (71740241380896615072225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G015082F01LogY ^ 2) = (q11EdgeS002G015082F01LogY * q11EdgeS002G015082F01LogY) := pow_two q11EdgeS002G015082F01LogY
  have hBridge10 : (q11EdgeS002G015082F01LogY ^ 2) = N3.frac (49480231439201894881) (71740241380896615072225) := hBridge9.trans hBridge8
  have hInt11 : (26488132144595851428361251136092151206553904098564391278620567750643409651009228060562890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (71740241380896615072225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1900264993782393102533186087813925650082413945470700691417696399068895399121737228206710933169702155351889150390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5994140098870924100672408247861075611497463445912890687622680576641425645313921 : Int) * (49480231439201894881 : Int) * (1900264993782393102533186087813925650082413945470700691417696399068895399121737228206710933169702155351889150390625 : Int) = (296591439371133853291032569081323785859558271030327572471292520639531307512964768898893321287938401 : Int) * 26488132144595851428361251136092151206553904098564391278620567750643409651009228060562890625 * 71740241380896615072225 := rfl
  have hBridge15 : (q11EdgeS002G015082F01LogP4 * (q11EdgeS002G015082F01LogY ^ 2)) = N3.frac (296591439371133853291032569081323785859558271030327572471292520639531307512964768898893321287938401) (1900264993782393102533186087813925650082413945470700691417696399068895399121737228206710933169702155351889150390625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1900264993782393102533186087813925650082413945470700691417696399068895399121737228206710933169702155351889150390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1900264993782393102533186087813925650082413945470700691417696399068895399121737228206710933169702155351889150390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (296591439371133853291032569081323785859558271030327572471292520639531307512964768898893321287938401 : Int) * 1900264993782393102533186087813925650082413945470700691417696399068895399121737228206710933169702155351889150390625 = (296591439371133853291032569081323785859558271030327572471292520639531307512964768898893321287938401 : Int) * 1900264993782393102533186087813925650082413945470700691417696399068895399121737228206710933169702155351889150390625 := rfl
  have hBridge19 : (q11EdgeS002G015082F01LogP4 * (q11EdgeS002G015082F01LogY ^ 2)) = q11EdgeS002G015082F01LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G015082F01LogY ^ 2) 4 q11EdgeS002G015082F01LogP4 q11EdgeS002G015082F01LogP5 q11EdgeS002G015082F01LogP4_exact hBridge19
theorem q11EdgeS002G015082F01LogP6_exact : (q11EdgeS002G015082F01LogY ^ 2) ^ (6 : Nat) = q11EdgeS002G015082F01LogP6 := by
  have hBridge1 : q11EdgeS002G015082F01LogP6 = N3.frac (14675413062969719970045617125575921015728416945955882273704832837348803867598484475396495156272612208788712129205225281) (136325469341616886604424698967790037136870441480255648976958993584816198477459148827516093507915512558224436134229131049930184121337890625) := rfl
  have hBridge2 : q11EdgeS002G015082F01LogP5 = N3.frac (296591439371133853291032569081323785859558271030327572471292520639531307512964768898893321287938401) (1900264993782393102533186087813925650082413945470700691417696399068895399121737228206710933169702155351889150390625) := rfl
  have hBridge3 : q11EdgeS002G015082F01LogY = N3.frac (-7034218609) (267843688335) := rfl
  have hInt4 : (267843688335 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (267843688335 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (71740241380896615072225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-7034218609 : Int) * (-7034218609 : Int) * (71740241380896615072225 : Int) = (49480231439201894881 : Int) * 267843688335 * 267843688335 := rfl
  have hBridge8 : (q11EdgeS002G015082F01LogY * q11EdgeS002G015082F01LogY) = N3.frac (49480231439201894881) (71740241380896615072225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G015082F01LogY ^ 2) = (q11EdgeS002G015082F01LogY * q11EdgeS002G015082F01LogY) := pow_two q11EdgeS002G015082F01LogY
  have hBridge10 : (q11EdgeS002G015082F01LogY ^ 2) = N3.frac (49480231439201894881) (71740241380896615072225) := hBridge9.trans hBridge8
  have hInt11 : (1900264993782393102533186087813925650082413945470700691417696399068895399121737228206710933169702155351889150390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (71740241380896615072225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (136325469341616886604424698967790037136870441480255648976958993584816198477459148827516093507915512558224436134229131049930184121337890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (296591439371133853291032569081323785859558271030327572471292520639531307512964768898893321287938401 : Int) * (49480231439201894881 : Int) * (136325469341616886604424698967790037136870441480255648976958993584816198477459148827516093507915512558224436134229131049930184121337890625 : Int) = (14675413062969719970045617125575921015728416945955882273704832837348803867598484475396495156272612208788712129205225281 : Int) * 1900264993782393102533186087813925650082413945470700691417696399068895399121737228206710933169702155351889150390625 * 71740241380896615072225 := rfl
  have hBridge15 : (q11EdgeS002G015082F01LogP5 * (q11EdgeS002G015082F01LogY ^ 2)) = N3.frac (14675413062969719970045617125575921015728416945955882273704832837348803867598484475396495156272612208788712129205225281) (136325469341616886604424698967790037136870441480255648976958993584816198477459148827516093507915512558224436134229131049930184121337890625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (136325469341616886604424698967790037136870441480255648976958993584816198477459148827516093507915512558224436134229131049930184121337890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (136325469341616886604424698967790037136870441480255648976958993584816198477459148827516093507915512558224436134229131049930184121337890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (14675413062969719970045617125575921015728416945955882273704832837348803867598484475396495156272612208788712129205225281 : Int) * 136325469341616886604424698967790037136870441480255648976958993584816198477459148827516093507915512558224436134229131049930184121337890625 = (14675413062969719970045617125575921015728416945955882273704832837348803867598484475396495156272612208788712129205225281 : Int) * 136325469341616886604424698967790037136870441480255648976958993584816198477459148827516093507915512558224436134229131049930184121337890625 := rfl
  have hBridge19 : (q11EdgeS002G015082F01LogP5 * (q11EdgeS002G015082F01LogY ^ 2)) = q11EdgeS002G015082F01LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G015082F01LogY ^ 2) 5 q11EdgeS002G015082F01LogP5 q11EdgeS002G015082F01LogP6 q11EdgeS002G015082F01LogP5_exact hBridge19
def q11EdgeS002G015082F01LogPositive : QI := ⟨((2990728623595 : Rat) / 1099511627776), ((2990728623597 : Rat) / 1099511627776)⟩
theorem q11EdgeS002G015082F01LogPositive_exact : logPos q11EdgeS002G015082F01LogArgument q11EdgeS002G015082F01LogK = q11EdgeS002G015082F01LogPositive := by
  refine q11LogPos082_exact q11EdgeS002G015082F01LogArgument q11EdgeS002G015082F01LogK q11EdgeS002G015082F01LogDown q11EdgeS002G015082F01LogUp q11EdgeS002G015082F01LogY q11EdgeS002G015082F01LogH0 q11EdgeS002G015082F01LogP6 q11EdgeS002G015082F01LogPositive
    q11EdgeS002G015082F01LogDown_exact q11EdgeS002G015082F01LogUp_exact q11EdgeS002G015082F01LogY_exact q11EdgeS002G015082F01LogH0_exact q11EdgeS002G015082F01LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G015082F01LogDown = N3.frac (130404734863) (137438953472) := rfl
  have hBridge5 : q11EdgeS002G015082F01LogUp = N3.frac (1043237878905) (1099511627776) := rfl
  have hBridge6 : q11EdgeS002G015082F01LogY = N3.frac (-7034218609) (267843688335) := rfl
  have hBridge7 : q11EdgeS002G015082F01LogH0 = N3.frac (13304914380106640753890149602240973383778507803353377359528427167654416896556597448366372668837891021040470185446612) (13301854956476751717732302614697479550576897618294904839923874793482267793852160597446976532187915087463224052734375) := rfl
  have hBridge8 : q11EdgeS002G015082F01LogP6 = N3.frac (14675413062969719970045617125575921015728416945955882273704832837348803867598484475396495156272612208788712129205225281) (136325469341616886604424698967790037136870441480255648976958993584816198477459148827516093507915512558224436134229131049930184121337890625) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (137438953472 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 137438953471 rfl
  have hInt11 : (0 : Int) * 137438953472 < (130404734863 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 130404734862 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS002G015082F01LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (267843688335 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 267843688334 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-7034218609 : Int) * 1 < (0 : Int) * 267843688335 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7034218608 rfl
  have hBridge16 : q11EdgeS002G015082F01LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS002G015082F01LogY) = N3.frac (7034218609) (267843688335) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-7034218609) (267843688335))
  have hInt18 : (267843688335 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (13301854956476751717732302614697479550576897618294904839923874793482267793852160597446976532187915087463224052734375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3562817893239934076757466754492937303054754435125784286063053385311027024325546132128955378975399024339944048954861542041015625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-7034218609 : Int) * (13304914380106640753890149602240973383778507803353377359528427167654416896556597448366372668837891021040470185446612 : Int) * (3562817893239934076757466754492937303054754435125784286063053385311027024325546132128955378975399024339944048954861542041015625 : Int) = (-93589676323697831795491879473877403078448478324600039625394145847215862214802445793020655276968487424516885920578239106402708 : Int) * 267843688335 * 13301854956476751717732302614697479550576897618294904839923874793482267793852160597446976532187915087463224052734375 := rfl
  have hBridge22 : (q11EdgeS002G015082F01LogY * q11EdgeS002G015082F01LogH0) = N3.frac (-93589676323697831795491879473877403078448478324600039625394145847215862214802445793020655276968487424516885920578239106402708) (3562817893239934076757466754492937303054754435125784286063053385311027024325546132128955378975399024339944048954861542041015625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (3562817893239934076757466754492937303054754435125784286063053385311027024325546132128955378975399024339944048954861542041015625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (3562817893239934076757466754492937303054754435125784286063053385311027024325546132128955378975399024339944048954861542041015625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-93589676323697831795491879473877403078448478324600039625394145847215862214802445793020655276968487424516885920578239106402708 : Int) * (3562817893239934076757466754492937303054754435125784286063053385311027024325546132128955378975399024339944048954861542041015625 : Int) = (-187179352647395663590983758947754806156896956649200079250788291694431724429604891586041310553936974849033771841156478212805416 : Int) * 1 * 3562817893239934076757466754492937303054754435125784286063053385311027024325546132128955378975399024339944048954861542041015625 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS002G015082F01LogY * q11EdgeS002G015082F01LogH0)) = N3.frac (-187179352647395663590983758947754806156896956649200079250788291694431724429604891586041310553936974849033771841156478212805416) (3562817893239934076757466754492937303054754435125784286063053385311027024325546132128955378975399024339944048954861542041015625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (267843688335 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (136325469341616886604424698967790037136870441480255648976958993584816198477459148827516093507915512558224436134229131049930184121337890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (36513916522458631020648565502304950910606002265111450100707766273806774253256069781251601221730839401156844412917579602415371559304791799788818359375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (7034218609 : Int) * (14675413062969719970045617125575921015728416945955882273704832837348803867598484475396495156272612208788712129205225281 : Int) * (36513916522458631020648565502304950910606002265111450100707766273806774253256069781251601221730839401156844412917579602415371559304791799788818359375 : Int) = (103230063662303293016813802563615233451151012171353814382707766517713226389352431637031628881631171876102152208399408051647454129 : Int) * 267843688335 * 136325469341616886604424698967790037136870441480255648976958993584816198477459148827516093507915512558224436134229131049930184121337890625 := rfl
  have hBridge32 : ((-q11EdgeS002G015082F01LogY) * q11EdgeS002G015082F01LogP6) = N3.frac (103230063662303293016813802563615233451151012171353814382707766517713226389352431637031628881631171876102152208399408051647454129) (36513916522458631020648565502304950910606002265111450100707766273806774253256069781251601221730839401156844412917579602415371559304791799788818359375) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (267843688335 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (267843688335 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (71740241380896615072225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-7034218609 : Int) * (-7034218609 : Int) * (71740241380896615072225 : Int) = (49480231439201894881 : Int) * 267843688335 * 267843688335 := rfl
  have hBridge37 : (q11EdgeS002G015082F01LogY * q11EdgeS002G015082F01LogY) = N3.frac (49480231439201894881) (71740241380896615072225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS002G015082F01LogY ^ 2) = (q11EdgeS002G015082F01LogY * q11EdgeS002G015082F01LogY) := pow_two q11EdgeS002G015082F01LogY
  have hBridge39 : (q11EdgeS002G015082F01LogY ^ 2) = N3.frac (49480231439201894881) (71740241380896615072225) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (71740241380896615072225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (71740241380896615072225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 71740241380896615072225 - (49480231439201894881 : Int) * 1) * (71740241380896615072225 : Int) = (71690761149457413177344 : Int) * 1 * 71740241380896615072225 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS002G015082F01LogY ^ 2)) = N3.frac (71690761149457413177344) (71740241380896615072225) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (36513916522458631020648565502304950910606002265111450100707766273806774253256069781251601221730839401156844412917579602415371559304791799788818359375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (71740241380896615072225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (36488732371896739356881473703322303264254241473835524926688630101508107334644050420902047510847037560566186159511501898947985804804646502400000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (71690761149457413177344 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (103230063662303293016813802563615233451151012171353814382707766517713226389352431637031628881631171876102152208399408051647454129 : Int) * 71740241380896615072225 * (36488732371896739356881473703322303264254241473835524926688630101508107334644050420902047510847037560566186159511501898947985804804646502400000000000 : Int) = (103230063662303293016813802563615233451151012171353814382707766517713226389352431637031628881631171876102152208399408051647454129 : Int) * 36513916522458631020648565502304950910606002265111450100707766273806774253256069781251601221730839401156844412917579602415371559304791799788818359375 * (71690761149457413177344 : Int) := rfl
  have hBridge50 : (((-q11EdgeS002G015082F01LogY) * q11EdgeS002G015082F01LogP6) / ((1 : Rat) - (q11EdgeS002G015082F01LogY ^ 2))) = N3.frac (103230063662303293016813802563615233451151012171353814382707766517713226389352431637031628881631171876102152208399408051647454129) (36488732371896739356881473703322303264254241473835524926688630101508107334644050420902047510847037560566186159511501898947985804804646502400000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (36488732371896739356881473703322303264254241473835524926688630101508107334644050420902047510847037560566186159511501898947985804804646502400000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (18244366185948369678440736851661151632127120736917762463344315050754053667322025210451023755423518780283093079755750949473992902402323251200000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (103230063662303293016813802563615233451151012171353814382707766517713226389352431637031628881631171876102152208399408051647454129 : Int) * (18244366185948369678440736851661151632127120736917762463344315050754053667322025210451023755423518780283093079755750949473992902402323251200000000000 : Int) = (103230063662303293016813802563615233451151012171353814382707766517713226389352431637031628881631171876102152208399408051647454129 : Int) * 1 * 36488732371896739356881473703322303264254241473835524926688630101508107334644050420902047510847037560566186159511501898947985804804646502400000000000 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS002G015082F01LogY) * q11EdgeS002G015082F01LogP6) / ((1 : Rat) - (q11EdgeS002G015082F01LogY ^ 2)))) = N3.frac (103230063662303293016813802563615233451151012171353814382707766517713226389352431637031628881631171876102152208399408051647454129) (18244366185948369678440736851661151632127120736917762463344315050754053667322025210451023755423518780283093079755750949473992902402323251200000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hBridge61 : (q11EdgeS002G015082F01LogK : Rat) = (4 : Rat) := by simp only [q11EdgeS002G015082F01LogK, Int.cast_ofNat]
  have hBridge62 : (q11EdgeS002G015082F01LogK : Rat) = N3.frac (4) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (4 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS002G015082F01LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((1043237878905 : Int) * 137438953472 - (130404734863 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 137438953472 := rfl
  have hBridge71 : (q11EdgeS002G015082F01LogUp - q11EdgeS002G015082F01LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (1043237878904 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (130404734863 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 137438953472 * (1043237878904 : Int) = (1 : Int) * 1099511627776 * (130404734863 : Int) := rfl
  have hBridge77 : ((q11EdgeS002G015082F01LogUp - q11EdgeS002G015082F01LogDown) / q11EdgeS002G015082F01LogDown) = N3.frac (1) (1043237878904) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (3562817893239934076757466754492937303054754435125784286063053385311027024325546132128955378975399024339944048954861542041015625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (18244366185948369678440736851661151632127120736917762463344315050754053667322025210451023755423518780283093079755750949473992902402323251200000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (25542112660327717549817031592325612284977969031684867448682041071055675134250835294631433257592926292396330311658051329263590063363252551680000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-187179352647395663590983758947754806156896956649200079250788291694431724429604891586041310553936974849033771841156478212805416 : Int) * 18244366185948369678440736851661151632127120736917762463344315050754053667322025210451023755423518780283093079755750949473992902402323251200000000000 - (103230063662303293016813802563615233451151012171353814382707766517713226389352431637031628881631171876102152208399408051647454129 : Int) * 3562817893239934076757466754492937303054754435125784286063053385311027024325546132128955378975399024339944048954861542041015625) * (25542112660327717549817031592325612284977969031684867448682041071055675134250835294631433257592926292396330311658051329263590063363252551680000000000 : Int) = (-1341903026275450163927243149250380669825728069001269658251676289607627833024952517900873114633905839583946142719576740605990974415398313264363605291 : Int) * 3562817893239934076757466754492937303054754435125784286063053385311027024325546132128955378975399024339944048954861542041015625 * 18244366185948369678440736851661151632127120736917762463344315050754053667322025210451023755423518780283093079755750949473992902402323251200000000000 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS002G015082F01LogY * q11EdgeS002G015082F01LogH0)) - ((2 : Rat) * (((-q11EdgeS002G015082F01LogY) * q11EdgeS002G015082F01LogP6) / ((1 : Rat) - (q11EdgeS002G015082F01LogY ^ 2))))) = N3.frac (-1341903026275450163927243149250380669825728069001269658251676289607627833024952517900873114633905839583946142719576740605990974415398313264363605291) (25542112660327717549817031592325612284977969031684867448682041071055675134250835294631433257592926292396330311658051329263590063363252551680000000000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (4 : Int) * (693147180559945309417 : Int) * (250000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS002G015082F01LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (250000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (25542112660327717549817031592325612284977969031684867448682041071055675134250835294631433257592926292396330311658051329263590063363252551680000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (1247173469742564333487159745719024037352439894125237668392677786672640387414591567120675452030904604120914565998928287561698733562658816000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-1341903026275450163927243149250380669825728069001269658251676289607627833024952517900873114633905839583946142719576740605990974415398313264363605291 : Int) * 250000000000000000000 + (693147180559945309417 : Int) * 25542112660327717549817031592325612284977969031684867448682041071055675134250835294631433257592926292396330311658051329263590063363252551680000000000) * (1247173469742564333487159745719024037352439894125237668392677786672640387414591567120675452030904604120914565998928287561698733562658816000000000000000000000 : Int) = (3392376488180034947512002148619627245380982959514715694656222537701838035240082395219715977879565672270203249925926368902248980343003775056814149764691871713 : Int) * 25542112660327717549817031592325612284977969031684867448682041071055675134250835294631433257592926292396330311658051329263590063363252551680000000000 * 250000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS002G015082F01LogY * q11EdgeS002G015082F01LogH0)) - ((2 : Rat) * (((-q11EdgeS002G015082F01LogY) * q11EdgeS002G015082F01LogP6) / ((1 : Rat) - (q11EdgeS002G015082F01LogY ^ 2))))) + ((q11EdgeS002G015082F01LogK : Rat) * L2.lo)) = N3.frac (3392376488180034947512002148619627245380982959514715694656222537701838035240082395219715977879565672270203249925926368902248980343003775056814149764691871713) (1247173469742564333487159745719024037352439894125237668392677786672640387414591567120675452030904604120914565998928287561698733562658816000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (3562817893239934076757466754492937303054754435125784286063053385311027024325546132128955378975399024339944048954861542041015625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (18244366185948369678440736851661151632127120736917762463344315050754053667322025210451023755423518780283093079755750949473992902402323251200000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (42570187767212862583028385987209353808296615052808112414470068451759458557084725491052388762654877153993883852763418882105983438938754252800000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-187179352647395663590983758947754806156896956649200079250788291694431724429604891586041310553936974849033771841156478212805416 : Int) * 18244366185948369678440736851661151632127120736917762463344315050754053667322025210451023755423518780283093079755750949473992902402323251200000000000 + (103230063662303293016813802563615233451151012171353814382707766517713226389352431637031628881631171876102152208399408051647454129 : Int) * 3562817893239934076757466754492937303054754435125784286063053385311027024325546132128955378975399024339944048954861542041015625) * (42570187767212862583028385987209353808296615052808112414470068451759458557084725491052388762654877153993883852763418882105983438938754252800000000000 : Int) = (-2236505043792416939396998284993219082297749036371911674314089092546395254588951286085460134572865051667095969751682432254841580386466617866251222883 : Int) * 3562817893239934076757466754492937303054754435125784286063053385311027024325546132128955378975399024339944048954861542041015625 * 18244366185948369678440736851661151632127120736917762463344315050754053667322025210451023755423518780283093079755750949473992902402323251200000000000 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS002G015082F01LogY * q11EdgeS002G015082F01LogH0)) + ((2 : Rat) * (((-q11EdgeS002G015082F01LogY) * q11EdgeS002G015082F01LogP6) / ((1 : Rat) - (q11EdgeS002G015082F01LogY ^ 2))))) = N3.frac (-2236505043792416939396998284993219082297749036371911674314089092546395254588951286085460134572865051667095969751682432254841580386466617866251222883) (42570187767212862583028385987209353808296615052808112414470068451759458557084725491052388762654877153993883852763418882105983438938754252800000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (42570187767212862583028385987209353808296615052808112414470068451759458557084725491052388762654877153993883852763418882105983438938754252800000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (1043237878904 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (42570187767212862583028385987209353808296615052808112414470068451759458557084725491052388762654877153993883852763418882105983438938754252800000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-2236505043792416939396998284993219082297749036371911674314089092546395254588951286085460134572865051667095969751682432254841580386466617866251222883 : Int) * 1043237878904 + (1 : Int) * 42570187767212862583028385987209353808296615052808112414470068451759458557084725491052388762654877153993883852763418882105983438938754252800000000000) * (42570187767212862583028385987209353808296615052808112414470068451759458557084725491052388762654877153993883852763418882105983438938754252800000000000 : Int) = (-2236505043751611109175480588084234353139470564959648711124285900133084526898783425131725688986643296447515636956774785116892371577735174666251222883 : Int) * 42570187767212862583028385987209353808296615052808112414470068451759458557084725491052388762654877153993883852763418882105983438938754252800000000000 * 1043237878904 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS002G015082F01LogY * q11EdgeS002G015082F01LogH0)) + ((2 : Rat) * (((-q11EdgeS002G015082F01LogY) * q11EdgeS002G015082F01LogP6) / ((1 : Rat) - (q11EdgeS002G015082F01LogY ^ 2))))) + ((q11EdgeS002G015082F01LogUp - q11EdgeS002G015082F01LogDown) / q11EdgeS002G015082F01LogDown)) = N3.frac (-2236505043751611109175480588084234353139470564959648711124285900133084526898783425131725688986643296447515636956774785116892371577735174666251222883) (42570187767212862583028385987209353808296615052808112414470068451759458557084725491052388762654877153993883852763418882105983438938754252800000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (125000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (4 : Int) * (693147180559945309418 : Int) * (125000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS002G015082F01LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (125000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (42570187767212862583028385987209353808296615052808112414470068451759458557084725491052388762654877153993883852763418882105983438938754252800000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (125000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (415724489914188111162386581906341345784146631375079222797559262224213462471530522373558484010301534706971521999642762520566244520886272000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-2236505043751611109175480588084234353139470564959648711124285900133084526898783425131725688986643296447515636956774785116892371577735174666251222883 : Int) * 125000000000000000000 + (346573590279972654709 : Int) * 42570187767212862583028385987209353808296615052808112414470068451759458557084725491052388762654877153993883852763418882105983438938754252800000000000) * (415724489914188111162386581906341345784146631375079222797559262224213462471530522373558484010301534706971521999642762520566244520886272000000000000000000000 : Int) = (1130792162727076810279458451347186147681377683386330734167911038375458325983028940123793027811725718928836670769187103024471028485353299592207373356047241909 : Int) * 42570187767212862583028385987209353808296615052808112414470068451759458557084725491052388762654877153993883852763418882105983438938754252800000000000 * 125000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS002G015082F01LogY * q11EdgeS002G015082F01LogH0)) + ((2 : Rat) * (((-q11EdgeS002G015082F01LogY) * q11EdgeS002G015082F01LogP6) / ((1 : Rat) - (q11EdgeS002G015082F01LogY ^ 2))))) + ((q11EdgeS002G015082F01LogUp - q11EdgeS002G015082F01LogDown) / q11EdgeS002G015082F01LogDown)) + ((q11EdgeS002G015082F01LogK : Rat) * L2.hi)) = N3.frac (1130792162727076810279458451347186147681377683386330734167911038375458325983028940123793027811725718928836670769187103024471028485353299592207373356047241909) (415724489914188111162386581906341345784146631375079222797559262224213462471530522373558484010301534706971521999642762520566244520886272000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (1247173469742564333487159745719024037352439894125237668392677786672640387414591567120675452030904604120914565998928287561698733562658816000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (2990728623595 : Int) * 1247173469742564333487159745719024037352439894125237668392677786672640387414591567120675452030904604120914565998928287561698733562658816000000000000000000000 ≤ (3392376488180034947512002148619627245380982959514715694656222537701838035240082395219715977879565672270203249925926368902248980343003775056814149764691871713 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 480840807696370805428871193421118618803381913037554244048647577083647174479124087665087120411735705859069591923230536267076061758309168485807238236799500288 rfl
  have hInt115 : (3392376488180034947512002148619627245380982959514715694656222537701838035240082395219715977879565672270203249925926368902248980343003775056814149764691871713 : Int) * 1099511627776 < ((2990728623595 : Int)+1) * 1247173469742564333487159745719024037352439894125237668392677786672640387414591567120675452030904604120914565998928287561698733562658816000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 766332662046193528058288552297905418549057981087683424344030209588993212935467479455588331619168898261844974075697751294622671804349647514192761763200499711 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS002G015082F01LogY * q11EdgeS002G015082F01LogH0)) - ((2 : Rat) * (((-q11EdgeS002G015082F01LogY) * q11EdgeS002G015082F01LogP6) / ((1 : Rat) - (q11EdgeS002G015082F01LogY ^ 2))))) + ((q11EdgeS002G015082F01LogK : Rat) * L2.lo))) = N3.frac (2990728623595) 1099511627776 := root129_rdn_cert (2990728623595 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (415724489914188111162386581906341345784146631375079222797559262224213462471530522373558484010301534706971521999642762520566244520886272000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((2990728623597 : Int)-1) * 415724489914188111162386581906341345784146631375079222797559262224213462471530522373558484010301534706971521999642762520566244520886272000000000000000000000 < (1130792162727076810279458451347186147681377683386330734167911038375458325983028940123793027811725718928836670769187103024471028485353299592207373356047241909 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 182705052037825545293370493263152692513784580055169849695420490478305792652263127852701299981699807908676873905773172794693476468851971656874964519835664383 rfl
  have hInt119 : (1130792162727076810279458451347186147681377683386330734167911038375458325983028940123793027811725718928836670769187103024471028485353299592207373356047241909 : Int) * 1099511627776 ≤ (2990728623597 : Int) * 415724489914188111162386581906341345784146631375079222797559262224213462471530522373558484010301534706971521999642762520566244520886272000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 233019437876362565869016088643188653270362051319909373102138771745907669819267394520857184028601726798294648093869589725872768052034300343125035480164335616 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS002G015082F01LogY * q11EdgeS002G015082F01LogH0)) + ((2 : Rat) * (((-q11EdgeS002G015082F01LogY) * q11EdgeS002G015082F01LogP6) / ((1 : Rat) - (q11EdgeS002G015082F01LogY ^ 2))))) + ((q11EdgeS002G015082F01LogUp - q11EdgeS002G015082F01LogDown) / q11EdgeS002G015082F01LogDown)) + ((q11EdgeS002G015082F01LogK : Rat) * L2.hi))) = N3.frac (2990728623597) 1099511627776 := root129_rup_cert (2990728623597 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS002G015082F01LogPositive.lo = N3.frac (2990728623595) (1099511627776) := rfl
  have hBridge122 : q11EdgeS002G015082F01LogPositive.hi = N3.frac (2990728623597) (1099511627776) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (2990728623595 : Int) * 1099511627776 = (2990728623595 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS002G015082F01LogY * q11EdgeS002G015082F01LogH0)) - ((2 : Rat) * (((-q11EdgeS002G015082F01LogY) * q11EdgeS002G015082F01LogP6) / ((1 : Rat) - (q11EdgeS002G015082F01LogY ^ 2))))) + ((q11EdgeS002G015082F01LogK : Rat) * L2.lo))) = q11EdgeS002G015082F01LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (2990728623597 : Int) * 1099511627776 = (2990728623597 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS002G015082F01LogY * q11EdgeS002G015082F01LogH0)) + ((2 : Rat) * (((-q11EdgeS002G015082F01LogY) * q11EdgeS002G015082F01LogP6) / ((1 : Rat) - (q11EdgeS002G015082F01LogY ^ 2))))) + ((q11EdgeS002G015082F01LogUp - q11EdgeS002G015082F01LogDown) / q11EdgeS002G015082F01LogDown)) + ((q11EdgeS002G015082F01LogK : Rat) * L2.hi))) = q11EdgeS002G015082F01LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS002G015082F01LogValue : QI := ⟨((2990728623595 : Rat) / 1099511627776), ((2990728623597 : Rat) / 1099511627776)⟩
theorem q11EdgeS002G015082F01LogValue_exact : logI q11EdgeS002G015082F01LogArgument = q11EdgeS002G015082F01LogValue := by
  refine q11LogI082_exact q11EdgeS002G015082F01LogArgument q11EdgeS002G015082F01LogK q11EdgeS002G015082F01LogPositive q11EdgeS002G015082F01LogValue q11EdgeS002G015082F01LogK_exact q11EdgeS002G015082F01LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G015082F01LogArgument = N3.frac (383625834495417297731526665423879322113406041) (25269947671577546949142941369822426025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (25269947671577546949142941369822426025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 25269947671577546949142941369822426024999999 rfl
  have hInt7 : (0 : Int) * 25269947671577546949142941369822426025000000 < (383625834495417297731526665423879322113406041 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 383625834495417297731526665423879322113406040 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS002G015082F01LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS002G015082F01LogPositive.lo = N3.frac (2990728623595) (1099511627776) := rfl
  have hBridge10 : q11EdgeS002G015082F01LogPositive.hi = N3.frac (2990728623597) (1099511627776) := rfl
  have hBridge11 : q11EdgeS002G015082F01LogValue.lo = N3.frac (2990728623595) (1099511627776) := rfl
  have hBridge12 : q11EdgeS002G015082F01LogValue.hi = N3.frac (2990728623597) (1099511627776) := rfl
  have hInt13 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (2990728623595 : Int) * 1099511627776 = (2990728623595 : Int) * 1099511627776 := rfl
  have hBridge16 : q11EdgeS002G015082F01LogPositive.lo = q11EdgeS002G015082F01LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (2990728623597 : Int) * 1099511627776 = (2990728623597 : Int) * 1099511627776 := rfl
  have hBridge20 : q11EdgeS002G015082F01LogPositive.hi = q11EdgeS002G015082F01LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS002G015082F01AtanMagnitude : Rat := ((19568339701923945259429 : Rat) / 840187958450000000000)
def q11EdgeS002G015082F01AtanReduced : Rat := ((840187958450000000000 : Rat) / 19568339701923945259429)
def q11EdgeS002G015082F01AtanRatio : Rat := ((840187958450000000000 : Rat) / 19568339701923945259429)
def q11EdgeS002G015082F01AtanDown : Rat := ((47208728175 : Rat) / 1099511627776)
def q11EdgeS002G015082F01AtanUp : Rat := ((2950545511 : Rat) / 68719476736)
def q11EdgeS002G015082F01AtanIndex : Nat := 0
theorem q11EdgeS002G015082F01AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS002G015082F01AtanArgument = q11EdgeS002G015082F01AtanMagnitude := by
  have hBridge1 : q11EdgeS002G015082F01AtanArgument = N3.frac (19568339701923945259429) (840187958450000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (840187958450000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 840187958449999999999 rfl
  have hInt5 : (0 : Int) * 840187958450000000000 ≤ (19568339701923945259429 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 19568339701923945259429 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS002G015082F01AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS002G015082F01AtanMagnitude = N3.frac (19568339701923945259429) (840187958450000000000) := rfl
  have hInt8 : (840187958450000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (840187958450000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (19568339701923945259429 : Int) * 840187958450000000000 = (19568339701923945259429 : Int) * 840187958450000000000 := rfl
  have hBridge11 : q11EdgeS002G015082F01AtanArgument = q11EdgeS002G015082F01AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS002G015082F01AtanReduced_exact : q11AtanPArg082 q11EdgeS002G015082F01AtanMagnitude = q11EdgeS002G015082F01AtanReduced := by
  have hBridge1 : q11EdgeS002G015082F01AtanMagnitude = N3.frac (19568339701923945259429) (840187958450000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (840187958450000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 840187958449999999999 rfl
  have hInt5 : (1 : Int) * 840187958450000000000 < (19568339701923945259429 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 18728151743473945259428 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS002G015082F01AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (840187958450000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (19568339701923945259429 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (19568339701923945259429 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 840187958450000000000 * (19568339701923945259429 : Int) = (840187958450000000000 : Int) * 1 * (19568339701923945259429 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS002G015082F01AtanMagnitude) = N3.frac (840187958450000000000) (19568339701923945259429) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS002G015082F01AtanReduced = N3.frac (840187958450000000000) (19568339701923945259429) := rfl
  have hInt14 : (19568339701923945259429 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (19568339701923945259429 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (840187958450000000000 : Int) * 19568339701923945259429 = (840187958450000000000 : Int) * 19568339701923945259429 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS002G015082F01AtanMagnitude) = q11EdgeS002G015082F01AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS002G015082F01AtanIndex_exact : atIdx q11EdgeS002G015082F01AtanReduced = q11EdgeS002G015082F01AtanIndex := by
  have hBridge1 : q11EdgeS002G015082F01AtanReduced = N3.frac (840187958450000000000) (19568339701923945259429) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (19568339701923945259429 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 19568339701923945259428 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (840187958450000000000 : Int) * 8 < (1 : Int) * 19568339701923945259429 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 12846836034323945259428 rfl
  have hBridge13 : q11EdgeS002G015082F01AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS002G015082F01AtanIndex]
theorem q11EdgeS002G015082F01AtanRatio_exact : (q11EdgeS002G015082F01AtanReduced - (q11EdgeS002G015082F01AtanIndex : Rat) / 4) / (1 + q11EdgeS002G015082F01AtanReduced * ((q11EdgeS002G015082F01AtanIndex : Rat) / 4)) = q11EdgeS002G015082F01AtanRatio := by
  have hBridge1 : q11EdgeS002G015082F01AtanReduced = N3.frac (840187958450000000000) (19568339701923945259429) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS002G015082F01AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS002G015082F01AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS002G015082F01AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS002G015082F01AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (19568339701923945259429 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (19568339701923945259429 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((840187958450000000000 : Int) * 1 - (0 : Int) * 19568339701923945259429) * (19568339701923945259429 : Int) = (840187958450000000000 : Int) * 19568339701923945259429 * 1 := rfl
  have hBridge16 : (q11EdgeS002G015082F01AtanReduced - ((q11EdgeS002G015082F01AtanIndex : Rat) / (4 : Rat))) = N3.frac (840187958450000000000) (19568339701923945259429) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (19568339701923945259429 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (840187958450000000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 19568339701923945259429 * 1 := rfl
  have hBridge22 : (q11EdgeS002G015082F01AtanReduced * ((q11EdgeS002G015082F01AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS002G015082F01AtanReduced * ((q11EdgeS002G015082F01AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (19568339701923945259429 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (19568339701923945259429 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (840187958450000000000 : Int) * 1 * (19568339701923945259429 : Int) = (840187958450000000000 : Int) * 19568339701923945259429 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS002G015082F01AtanReduced - ((q11EdgeS002G015082F01AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS002G015082F01AtanReduced * ((q11EdgeS002G015082F01AtanIndex : Rat) / (4 : Rat))))) = N3.frac (840187958450000000000) (19568339701923945259429) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS002G015082F01AtanRatio = N3.frac (840187958450000000000) (19568339701923945259429) := rfl
  have hInt35 : (19568339701923945259429 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (19568339701923945259429 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (840187958450000000000 : Int) * 19568339701923945259429 = (840187958450000000000 : Int) * 19568339701923945259429 := rfl
  have hBridge38 : ((q11EdgeS002G015082F01AtanReduced - ((q11EdgeS002G015082F01AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS002G015082F01AtanReduced * ((q11EdgeS002G015082F01AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS002G015082F01AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS002G015082F01AtanDown_exact : rdn q11EdgeS002G015082F01AtanRatio = q11EdgeS002G015082F01AtanDown := by
  have hBridge1 : q11EdgeS002G015082F01AtanRatio = N3.frac (840187958450000000000) (19568339701923945259429) := rfl
  have hInt2 : 0 < (19568339701923945259429 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (47208728175 : Int) * 19568339701923945259429 ≤ (840187958450000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 8965697631236483287925 rfl
  have hInt4 : (840187958450000000000 : Int) * 1099511627776 < ((47208728175 : Int)+1) * 19568339701923945259429 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 10602642070687461971503 rfl
  have hBridge5 : (rdn q11EdgeS002G015082F01AtanRatio) = N3.frac (47208728175) 1099511627776 := root129_rdn_cert (47208728175 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS002G015082F01AtanDown = N3.frac (47208728175) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (47208728175 : Int) * 1099511627776 = (47208728175 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS002G015082F01AtanRatio) = q11EdgeS002G015082F01AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS002G015082F01AtanUp_exact : rup q11EdgeS002G015082F01AtanRatio = q11EdgeS002G015082F01AtanUp := by
  have hBridge1 : q11EdgeS002G015082F01AtanRatio = N3.frac (840187958450000000000) (19568339701923945259429) := rfl
  have hInt2 : 0 < (19568339701923945259429 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((47208728176 : Int)-1) * 19568339701923945259429 < (840187958450000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 8965697631236483287924 rfl
  have hInt4 : (840187958450000000000 : Int) * 1099511627776 ≤ (47208728176 : Int) * 19568339701923945259429 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 10602642070687461971504 rfl
  have hBridge5 : (rup q11EdgeS002G015082F01AtanRatio) = N3.frac (47208728176) 1099511627776 := root129_rup_cert (47208728176 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS002G015082F01AtanUp = N3.frac (2950545511) (68719476736) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (47208728176 : Int) * 68719476736 = (2950545511 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS002G015082F01AtanRatio) = q11EdgeS002G015082F01AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS002G015082F01AtanH0 : Rat := ((28387313149760449264416100626692548407164797001863936638610750819845006477124617320201943772424065674528501405845401756511 : Rat) / (11 * 2 ^ 400))
def q11EdgeS002G015082F01AtanH1 : Rat := ((23469902692123995065463850149013068497192561587625668102844914848562469776778369817459925134670211 : Rat) / (33 * 2 ^ 320))
def q11EdgeS002G015082F01AtanH2 : Rat := ((19409762097258426573325896570948259660394202546829455163484323314701264411 : Rat) / (55 * 2 ^ 240))
def q11EdgeS002G015082F01AtanH3 : Rat := ((16053501635981969487224207684364073255006498887111 : Rat) / (77 * 2 ^ 160))
def q11EdgeS002G015082F01AtanH4 : Rat := ((13278126039617811572292311 : Rat) / (99 * 2 ^ 80))
def q11EdgeS002G015082F01AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS002G015082F01AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS002G015082F01AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS002G015082F01AtanP1 : Rat := ((2228664015901038830625 : Rat) / (1 * 2 ^ 80))
def q11EdgeS002G015082F01AtanP2 : Rat := ((4966943295772145861675105893044067437890625 : Rat) / (1 * 2 ^ 160))
def q11EdgeS002G015082F01AtanP3 : Rat := ((11069647792308291900249693938792422325601556289189983566650390625 : Rat) / (1 * 2 ^ 240))
def q11EdgeS002G015082F01AtanP4 : Rat := ((24670525703415866446414538599442427563874476266585819151926936792988494091949462890625 : Rat) / (1 * 2 ^ 320))
def q11EdgeS002G015082F01AtanP5 : Rat := ((54982312888564605759879845820354367459491689441476087642726184189572937435160509558603683628940582275390625 : Rat) / (1 * 2 ^ 400))
def q11EdgeS002G015082F01AtanP6 : Rat := ((122537102245755840769876061412218209123533491528585148923583296585065157668829786267046875642127886295147984666883945465087890625 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS002G015082F01AtanH6_exact : hsum (-q11EdgeS002G015082F01AtanDown ^ 2) 6 0 = q11EdgeS002G015082F01AtanH6 := by
  have hBridge1 : q11EdgeS002G015082F01AtanDown = N3.frac (47208728175) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (47208728175 : Int) * (47208728175 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2228664015901038830625 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G015082F01AtanDown * q11EdgeS002G015082F01AtanDown) = N3.frac (2228664015901038830625) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G015082F01AtanDown ^ 2) = (q11EdgeS002G015082F01AtanDown * q11EdgeS002G015082F01AtanDown) := pow_two q11EdgeS002G015082F01AtanDown
  have hBridge8 : (q11EdgeS002G015082F01AtanDown ^ 2) = N3.frac (2228664015901038830625) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G015082F01AtanDown ^ 2)) = N3.frac (-2228664015901038830625) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2228664015901038830625) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G015082F01AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS002G015082F01AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS002G015082F01AtanH5_exact : hsum (-q11EdgeS002G015082F01AtanDown ^ 2) 5 1 = q11EdgeS002G015082F01AtanH5 := by
  have hBridge1 : q11EdgeS002G015082F01AtanDown = N3.frac (47208728175) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (47208728175 : Int) * (47208728175 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2228664015901038830625 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G015082F01AtanDown * q11EdgeS002G015082F01AtanDown) = N3.frac (2228664015901038830625) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G015082F01AtanDown ^ 2) = (q11EdgeS002G015082F01AtanDown * q11EdgeS002G015082F01AtanDown) := pow_two q11EdgeS002G015082F01AtanDown
  have hBridge8 : (q11EdgeS002G015082F01AtanDown ^ 2) = N3.frac (2228664015901038830625) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G015082F01AtanDown ^ 2)) = N3.frac (-2228664015901038830625) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2228664015901038830625) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G015082F01AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G015082F01AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-2228664015901038830625 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS002G015082F01AtanDown ^ 2)) * q11EdgeS002G015082F01AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS002G015082F01AtanDown ^ 2)) * q11EdgeS002G015082F01AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS002G015082F01AtanDown ^ 2)) * q11EdgeS002G015082F01AtanH6)) = q11EdgeS002G015082F01AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G015082F01AtanDown ^ 2) 5 0 q11EdgeS002G015082F01AtanH6 q11EdgeS002G015082F01AtanH5 q11EdgeS002G015082F01AtanH6_exact hBridge33
private theorem root158SharedFracBridge_7f586732cb2a78f2 : q11EdgeS002G015082F01AtanH4 = N3.frac (13278126039617811572292311) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS002G015082F01AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G015082F01AtanH4_exact : hsum (-q11EdgeS002G015082F01AtanDown ^ 2) 4 2 = q11EdgeS002G015082F01AtanH4 := by
  have hBridge1 : q11EdgeS002G015082F01AtanDown = N3.frac (47208728175) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (47208728175 : Int) * (47208728175 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2228664015901038830625 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G015082F01AtanDown * q11EdgeS002G015082F01AtanDown) = N3.frac (2228664015901038830625) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G015082F01AtanDown ^ 2) = (q11EdgeS002G015082F01AtanDown * q11EdgeS002G015082F01AtanDown) := pow_two q11EdgeS002G015082F01AtanDown
  have hBridge8 : (q11EdgeS002G015082F01AtanDown ^ 2) = N3.frac (2228664015901038830625) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G015082F01AtanDown ^ 2)) = N3.frac (-2228664015901038830625) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2228664015901038830625) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G015082F01AtanH4 = N3.frac (13278126039617811572292311) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_7f586732cb2a78f2
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G015082F01AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-2228664015901038830625 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-2228664015901038830625 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS002G015082F01AtanDown ^ 2)) * q11EdgeS002G015082F01AtanH5) = N3.frac (-2228664015901038830625) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-2228664015901038830625 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13278126039617811572292311 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS002G015082F01AtanDown ^ 2)) * q11EdgeS002G015082F01AtanH5)) = N3.frac (13278126039617811572292311) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (13278126039617811572292311 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13278126039617811572292311 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS002G015082F01AtanDown ^ 2)) * q11EdgeS002G015082F01AtanH5)) = q11EdgeS002G015082F01AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G015082F01AtanDown ^ 2) 4 1 q11EdgeS002G015082F01AtanH5 q11EdgeS002G015082F01AtanH4 q11EdgeS002G015082F01AtanH5_exact hBridge33
private theorem root158SharedFracBridge_299d1fdf135c0590 : q11EdgeS002G015082F01AtanH3 = N3.frac (16053501635981969487224207684364073255006498887111) (((77 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS002G015082F01AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G015082F01AtanH3_exact : hsum (-q11EdgeS002G015082F01AtanDown ^ 2) 3 3 = q11EdgeS002G015082F01AtanH3 := by
  have hBridge1 : q11EdgeS002G015082F01AtanDown = N3.frac (47208728175) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (47208728175 : Int) * (47208728175 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2228664015901038830625 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G015082F01AtanDown * q11EdgeS002G015082F01AtanDown) = N3.frac (2228664015901038830625) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G015082F01AtanDown ^ 2) = (q11EdgeS002G015082F01AtanDown * q11EdgeS002G015082F01AtanDown) := pow_two q11EdgeS002G015082F01AtanDown
  have hBridge8 : (q11EdgeS002G015082F01AtanDown ^ 2) = N3.frac (2228664015901038830625) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G015082F01AtanDown ^ 2)) = N3.frac (-2228664015901038830625) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2228664015901038830625) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G015082F01AtanH3 = N3.frac (16053501635981969487224207684364073255006498887111) (((77 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_299d1fdf135c0590
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G015082F01AtanH4 = N3.frac (13278126039617811572292311) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_7f586732cb2a78f2
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((11 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-2228664015901038830625 : Int) * (13278126039617811572292311 : Int) * (((11 * 2 ^ 160 : Nat) : Int) : Int) = (-3288053522566087573760782216434280172679869375 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G015082F01AtanDown ^ 2)) * q11EdgeS002G015082F01AtanH4) = N3.frac (-3288053522566087573760782216434280172679869375) (((11 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 160 : Nat) : Int) + (-3288053522566087573760782216434280172679869375 : Int) * 7) * (((77 * 2 ^ 160 : Nat) : Int) : Int) = (16053501635981969487224207684364073255006498887111 : Int) * 7 * ((11 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS002G015082F01AtanDown ^ 2)) * q11EdgeS002G015082F01AtanH4)) = N3.frac (16053501635981969487224207684364073255006498887111) (((77 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt31 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt32 : (16053501635981969487224207684364073255006498887111 : Int) * ((77 * 2 ^ 160 : Nat) : Int) = (16053501635981969487224207684364073255006498887111 : Int) * ((77 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS002G015082F01AtanDown ^ 2)) * q11EdgeS002G015082F01AtanH4)) = q11EdgeS002G015082F01AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G015082F01AtanDown ^ 2) 3 2 q11EdgeS002G015082F01AtanH4 q11EdgeS002G015082F01AtanH3 q11EdgeS002G015082F01AtanH4_exact hBridge33
private theorem root158SharedFracBridge_6d348fa6cb7cad27 : q11EdgeS002G015082F01AtanH2 = N3.frac (19409762097258426573325896570948259660394202546829455163484323314701264411) (((55 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS002G015082F01AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G015082F01AtanH2_exact : hsum (-q11EdgeS002G015082F01AtanDown ^ 2) 2 4 = q11EdgeS002G015082F01AtanH2 := by
  have hBridge1 : q11EdgeS002G015082F01AtanDown = N3.frac (47208728175) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (47208728175 : Int) * (47208728175 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2228664015901038830625 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G015082F01AtanDown * q11EdgeS002G015082F01AtanDown) = N3.frac (2228664015901038830625) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G015082F01AtanDown ^ 2) = (q11EdgeS002G015082F01AtanDown * q11EdgeS002G015082F01AtanDown) := pow_two q11EdgeS002G015082F01AtanDown
  have hBridge8 : (q11EdgeS002G015082F01AtanDown ^ 2) = N3.frac (2228664015901038830625) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G015082F01AtanDown ^ 2)) = N3.frac (-2228664015901038830625) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2228664015901038830625) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G015082F01AtanH2 = N3.frac (19409762097258426573325896570948259660394202546829455163484323314701264411) (((55 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_6d348fa6cb7cad27
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G015082F01AtanH3 = N3.frac (16053501635981969487224207684364073255006498887111) (((77 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_299d1fdf135c0590
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt22 : (((11 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-2228664015901038830625 : Int) * (16053501635981969487224207684364073255006498887111 : Int) * (((11 * 2 ^ 240 : Nat) : Int) : Int) = (-5111123060760210418075187444768802741624063760470675170668979903510625 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((77 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G015082F01AtanDown ^ 2)) * q11EdgeS002G015082F01AtanH3) = N3.frac (-5111123060760210418075187444768802741624063760470675170668979903510625) (((11 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((55 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 240 : Nat) : Int) + (-5111123060760210418075187444768802741624063760470675170668979903510625 : Int) * 5) * (((55 * 2 ^ 240 : Nat) : Int) : Int) = (19409762097258426573325896570948259660394202546829455163484323314701264411 : Int) * 5 * ((11 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS002G015082F01AtanDown ^ 2)) * q11EdgeS002G015082F01AtanH3)) = N3.frac (19409762097258426573325896570948259660394202546829455163484323314701264411) (((55 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((55 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt31 : (((55 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt32 : (19409762097258426573325896570948259660394202546829455163484323314701264411 : Int) * ((55 * 2 ^ 240 : Nat) : Int) = (19409762097258426573325896570948259660394202546829455163484323314701264411 : Int) * ((55 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS002G015082F01AtanDown ^ 2)) * q11EdgeS002G015082F01AtanH3)) = q11EdgeS002G015082F01AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G015082F01AtanDown ^ 2) 2 3 q11EdgeS002G015082F01AtanH3 q11EdgeS002G015082F01AtanH2 q11EdgeS002G015082F01AtanH3_exact hBridge33
private theorem root158SharedFracBridge_5de4556c4772f410 : q11EdgeS002G015082F01AtanH1 = N3.frac (23469902692123995065463850149013068497192561587625668102844914848562469776778369817459925134670211) (((33 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS002G015082F01AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G015082F01AtanH1_exact : hsum (-q11EdgeS002G015082F01AtanDown ^ 2) 1 5 = q11EdgeS002G015082F01AtanH1 := by
  have hBridge1 : q11EdgeS002G015082F01AtanDown = N3.frac (47208728175) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (47208728175 : Int) * (47208728175 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2228664015901038830625 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G015082F01AtanDown * q11EdgeS002G015082F01AtanDown) = N3.frac (2228664015901038830625) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G015082F01AtanDown ^ 2) = (q11EdgeS002G015082F01AtanDown * q11EdgeS002G015082F01AtanDown) := pow_two q11EdgeS002G015082F01AtanDown
  have hBridge8 : (q11EdgeS002G015082F01AtanDown ^ 2) = N3.frac (2228664015901038830625) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G015082F01AtanDown ^ 2)) = N3.frac (-2228664015901038830625) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2228664015901038830625) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G015082F01AtanH1 = N3.frac (23469902692123995065463850149013068497192561587625668102844914848562469776778369817459925134670211) (((33 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_5de4556c4772f410
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G015082F01AtanH2 = N3.frac (19409762097258426573325896570948259660394202546829455163484323314701264411) (((55 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_6d348fa6cb7cad27
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((55 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt22 : (((11 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-2228664015901038830625 : Int) * (19409762097258426573325896570948259660394202546829455163484323314701264411 : Int) * (((11 * 2 ^ 320 : Nat) : Int) : Int) = (-8651567668671946960462872950668254479062719432504122190847612493982402269558744264219273877375 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((55 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G015082F01AtanDown ^ 2)) * q11EdgeS002G015082F01AtanH2) = N3.frac (-8651567668671946960462872950668254479062719432504122190847612493982402269558744264219273877375) (((11 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((33 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 33 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 32)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 320 : Nat) : Int) + (-8651567668671946960462872950668254479062719432504122190847612493982402269558744264219273877375 : Int) * 3) * (((33 * 2 ^ 320 : Nat) : Int) : Int) = (23469902692123995065463850149013068497192561587625668102844914848562469776778369817459925134670211 : Int) * 3 * ((11 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS002G015082F01AtanDown ^ 2)) * q11EdgeS002G015082F01AtanH2)) = N3.frac (23469902692123995065463850149013068497192561587625668102844914848562469776778369817459925134670211) (((33 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((33 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 33 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 32)
  have hInt31 : (((33 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 33 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 32)
  have hInt32 : (23469902692123995065463850149013068497192561587625668102844914848562469776778369817459925134670211 : Int) * ((33 * 2 ^ 320 : Nat) : Int) = (23469902692123995065463850149013068497192561587625668102844914848562469776778369817459925134670211 : Int) * ((33 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS002G015082F01AtanDown ^ 2)) * q11EdgeS002G015082F01AtanH2)) = q11EdgeS002G015082F01AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G015082F01AtanDown ^ 2) 1 4 q11EdgeS002G015082F01AtanH2 q11EdgeS002G015082F01AtanH1 q11EdgeS002G015082F01AtanH2_exact hBridge33
private theorem root158SharedFracBridge_0d4a5321f21aecee : q11EdgeS002G015082F01AtanH0 = N3.frac (28387313149760449264416100626692548407164797001863936638610750819845006477124617320201943772424065674528501405845401756511) (((11 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS002G015082F01AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G015082F01AtanH0_exact : hsum (-q11EdgeS002G015082F01AtanDown ^ 2) 0 6 = q11EdgeS002G015082F01AtanH0 := by
  have hBridge1 : q11EdgeS002G015082F01AtanDown = N3.frac (47208728175) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (47208728175 : Int) * (47208728175 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2228664015901038830625 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G015082F01AtanDown * q11EdgeS002G015082F01AtanDown) = N3.frac (2228664015901038830625) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G015082F01AtanDown ^ 2) = (q11EdgeS002G015082F01AtanDown * q11EdgeS002G015082F01AtanDown) := pow_two q11EdgeS002G015082F01AtanDown
  have hBridge8 : (q11EdgeS002G015082F01AtanDown ^ 2) = N3.frac (2228664015901038830625) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G015082F01AtanDown ^ 2)) = N3.frac (-2228664015901038830625) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2228664015901038830625) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G015082F01AtanH0 = N3.frac (28387313149760449264416100626692548407164797001863936638610750819845006477124617320201943772424065674528501405845401756511) (((11 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_0d4a5321f21aecee
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G015082F01AtanH1 = N3.frac (23469902692123995065463850149013068497192561587625668102844914848562469776778369817459925134670211) (((33 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_5de4556c4772f410
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((33 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 33 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 32)
  have hInt22 : (((11 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-2228664015901038830625 : Int) * (23469902692123995065463850149013068497192561587625668102844914848562469776778369817459925134670211 : Int) * (((11 * 2 ^ 400 : Nat) : Int) : Int) = (-17435509195545221799010265340582210461966719257522002526502102102117365060635820724155113657450471266433485854820670625 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((33 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G015082F01AtanDown ^ 2)) * q11EdgeS002G015082F01AtanH1) = N3.frac (-17435509195545221799010265340582210461966719257522002526502102102117365060635820724155113657450471266433485854820670625) (((11 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((11 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 400 : Nat) : Int) + (-17435509195545221799010265340582210461966719257522002526502102102117365060635820724155113657450471266433485854820670625 : Int) * 1) * (((11 * 2 ^ 400 : Nat) : Int) : Int) = (28387313149760449264416100626692548407164797001863936638610750819845006477124617320201943772424065674528501405845401756511 : Int) * 1 * ((11 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS002G015082F01AtanDown ^ 2)) * q11EdgeS002G015082F01AtanH1)) = N3.frac (28387313149760449264416100626692548407164797001863936638610750819845006477124617320201943772424065674528501405845401756511) (((11 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((11 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt31 : (((11 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt32 : (28387313149760449264416100626692548407164797001863936638610750819845006477124617320201943772424065674528501405845401756511 : Int) * ((11 * 2 ^ 400 : Nat) : Int) = (28387313149760449264416100626692548407164797001863936638610750819845006477124617320201943772424065674528501405845401756511 : Int) * ((11 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS002G015082F01AtanDown ^ 2)) * q11EdgeS002G015082F01AtanH1)) = q11EdgeS002G015082F01AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G015082F01AtanDown ^ 2) 0 5 q11EdgeS002G015082F01AtanH1 q11EdgeS002G015082F01AtanH0 q11EdgeS002G015082F01AtanH1_exact hBridge33
theorem q11EdgeS002G015082F01AtanP0_exact : (q11EdgeS002G015082F01AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS002G015082F01AtanP0 := by
  have hBridge1 : q11EdgeS002G015082F01AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS002G015082F01AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_e31a6913fa471655 : q11EdgeS002G015082F01AtanP1 = N3.frac (2228664015901038830625) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS002G015082F01AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G015082F01AtanP1_exact : (q11EdgeS002G015082F01AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS002G015082F01AtanP1 := by
  have hBridge1 : q11EdgeS002G015082F01AtanP1 = N3.frac (2228664015901038830625) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_e31a6913fa471655
  have hBridge2 : q11EdgeS002G015082F01AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS002G015082F01AtanDown = N3.frac (47208728175) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (47208728175 : Int) * (47208728175 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2228664015901038830625 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G015082F01AtanDown * q11EdgeS002G015082F01AtanDown) = N3.frac (2228664015901038830625) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G015082F01AtanDown ^ 2) = (q11EdgeS002G015082F01AtanDown * q11EdgeS002G015082F01AtanDown) := pow_two q11EdgeS002G015082F01AtanDown
  have hBridge10 : (q11EdgeS002G015082F01AtanDown ^ 2) = N3.frac (2228664015901038830625) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (2228664015901038830625 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2228664015901038830625 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G015082F01AtanP0 * (q11EdgeS002G015082F01AtanDown ^ 2)) = N3.frac (2228664015901038830625) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (2228664015901038830625 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (2228664015901038830625 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G015082F01AtanP0 * (q11EdgeS002G015082F01AtanDown ^ 2)) = q11EdgeS002G015082F01AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G015082F01AtanDown ^ 2) 0 q11EdgeS002G015082F01AtanP0 q11EdgeS002G015082F01AtanP1 q11EdgeS002G015082F01AtanP0_exact hBridge19
private theorem root158SharedFracBridge_85d0beb76b1ca819 : q11EdgeS002G015082F01AtanP2 = N3.frac (4966943295772145861675105893044067437890625) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS002G015082F01AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G015082F01AtanP2_exact : (q11EdgeS002G015082F01AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS002G015082F01AtanP2 := by
  have hBridge1 : q11EdgeS002G015082F01AtanP2 = N3.frac (4966943295772145861675105893044067437890625) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_85d0beb76b1ca819
  have hBridge2 : q11EdgeS002G015082F01AtanP1 = N3.frac (2228664015901038830625) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_e31a6913fa471655
  have hBridge3 : q11EdgeS002G015082F01AtanDown = N3.frac (47208728175) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (47208728175 : Int) * (47208728175 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2228664015901038830625 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G015082F01AtanDown * q11EdgeS002G015082F01AtanDown) = N3.frac (2228664015901038830625) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G015082F01AtanDown ^ 2) = (q11EdgeS002G015082F01AtanDown * q11EdgeS002G015082F01AtanDown) := pow_two q11EdgeS002G015082F01AtanDown
  have hBridge10 : (q11EdgeS002G015082F01AtanDown ^ 2) = N3.frac (2228664015901038830625) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (2228664015901038830625 : Int) * (2228664015901038830625 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (4966943295772145861675105893044067437890625 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G015082F01AtanP1 * (q11EdgeS002G015082F01AtanDown ^ 2)) = N3.frac (4966943295772145861675105893044067437890625) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (4966943295772145861675105893044067437890625 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (4966943295772145861675105893044067437890625 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G015082F01AtanP1 * (q11EdgeS002G015082F01AtanDown ^ 2)) = q11EdgeS002G015082F01AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G015082F01AtanDown ^ 2) 1 q11EdgeS002G015082F01AtanP1 q11EdgeS002G015082F01AtanP2 q11EdgeS002G015082F01AtanP1_exact hBridge19
private theorem root158SharedFracBridge_cc5262a214bcba8c : q11EdgeS002G015082F01AtanP3 = N3.frac (11069647792308291900249693938792422325601556289189983566650390625) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS002G015082F01AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G015082F01AtanP3_exact : (q11EdgeS002G015082F01AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS002G015082F01AtanP3 := by
  have hBridge1 : q11EdgeS002G015082F01AtanP3 = N3.frac (11069647792308291900249693938792422325601556289189983566650390625) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_cc5262a214bcba8c
  have hBridge2 : q11EdgeS002G015082F01AtanP2 = N3.frac (4966943295772145861675105893044067437890625) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_85d0beb76b1ca819
  have hBridge3 : q11EdgeS002G015082F01AtanDown = N3.frac (47208728175) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (47208728175 : Int) * (47208728175 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2228664015901038830625 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G015082F01AtanDown * q11EdgeS002G015082F01AtanDown) = N3.frac (2228664015901038830625) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G015082F01AtanDown ^ 2) = (q11EdgeS002G015082F01AtanDown * q11EdgeS002G015082F01AtanDown) := pow_two q11EdgeS002G015082F01AtanDown
  have hBridge10 : (q11EdgeS002G015082F01AtanDown ^ 2) = N3.frac (2228664015901038830625) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (4966943295772145861675105893044067437890625 : Int) * (2228664015901038830625 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (11069647792308291900249693938792422325601556289189983566650390625 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G015082F01AtanP2 * (q11EdgeS002G015082F01AtanDown ^ 2)) = N3.frac (11069647792308291900249693938792422325601556289189983566650390625) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (11069647792308291900249693938792422325601556289189983566650390625 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (11069647792308291900249693938792422325601556289189983566650390625 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G015082F01AtanP2 * (q11EdgeS002G015082F01AtanDown ^ 2)) = q11EdgeS002G015082F01AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G015082F01AtanDown ^ 2) 2 q11EdgeS002G015082F01AtanP2 q11EdgeS002G015082F01AtanP3 q11EdgeS002G015082F01AtanP2_exact hBridge19
private theorem root158SharedFracBridge_26f7c10658380175 : q11EdgeS002G015082F01AtanP4 = N3.frac (24670525703415866446414538599442427563874476266585819151926936792988494091949462890625) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS002G015082F01AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G015082F01AtanP4_exact : (q11EdgeS002G015082F01AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS002G015082F01AtanP4 := by
  have hBridge1 : q11EdgeS002G015082F01AtanP4 = N3.frac (24670525703415866446414538599442427563874476266585819151926936792988494091949462890625) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_26f7c10658380175
  have hBridge2 : q11EdgeS002G015082F01AtanP3 = N3.frac (11069647792308291900249693938792422325601556289189983566650390625) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_cc5262a214bcba8c
  have hBridge3 : q11EdgeS002G015082F01AtanDown = N3.frac (47208728175) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (47208728175 : Int) * (47208728175 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2228664015901038830625 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G015082F01AtanDown * q11EdgeS002G015082F01AtanDown) = N3.frac (2228664015901038830625) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G015082F01AtanDown ^ 2) = (q11EdgeS002G015082F01AtanDown * q11EdgeS002G015082F01AtanDown) := pow_two q11EdgeS002G015082F01AtanDown
  have hBridge10 : (q11EdgeS002G015082F01AtanDown ^ 2) = N3.frac (2228664015901038830625) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (11069647792308291900249693938792422325601556289189983566650390625 : Int) * (2228664015901038830625 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (24670525703415866446414538599442427563874476266585819151926936792988494091949462890625 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G015082F01AtanP3 * (q11EdgeS002G015082F01AtanDown ^ 2)) = N3.frac (24670525703415866446414538599442427563874476266585819151926936792988494091949462890625) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (24670525703415866446414538599442427563874476266585819151926936792988494091949462890625 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (24670525703415866446414538599442427563874476266585819151926936792988494091949462890625 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G015082F01AtanP3 * (q11EdgeS002G015082F01AtanDown ^ 2)) = q11EdgeS002G015082F01AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G015082F01AtanDown ^ 2) 3 q11EdgeS002G015082F01AtanP3 q11EdgeS002G015082F01AtanP4 q11EdgeS002G015082F01AtanP3_exact hBridge19
private theorem root158SharedFracBridge_3c5a6d6cff5de60c : q11EdgeS002G015082F01AtanP5 = N3.frac (54982312888564605759879845820354367459491689441476087642726184189572937435160509558603683628940582275390625) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS002G015082F01AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G015082F01AtanP5_exact : (q11EdgeS002G015082F01AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS002G015082F01AtanP5 := by
  have hBridge1 : q11EdgeS002G015082F01AtanP5 = N3.frac (54982312888564605759879845820354367459491689441476087642726184189572937435160509558603683628940582275390625) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_3c5a6d6cff5de60c
  have hBridge2 : q11EdgeS002G015082F01AtanP4 = N3.frac (24670525703415866446414538599442427563874476266585819151926936792988494091949462890625) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_26f7c10658380175
  have hBridge3 : q11EdgeS002G015082F01AtanDown = N3.frac (47208728175) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (47208728175 : Int) * (47208728175 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2228664015901038830625 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G015082F01AtanDown * q11EdgeS002G015082F01AtanDown) = N3.frac (2228664015901038830625) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G015082F01AtanDown ^ 2) = (q11EdgeS002G015082F01AtanDown * q11EdgeS002G015082F01AtanDown) := pow_two q11EdgeS002G015082F01AtanDown
  have hBridge10 : (q11EdgeS002G015082F01AtanDown ^ 2) = N3.frac (2228664015901038830625) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (24670525703415866446414538599442427563874476266585819151926936792988494091949462890625 : Int) * (2228664015901038830625 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (54982312888564605759879845820354367459491689441476087642726184189572937435160509558603683628940582275390625 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G015082F01AtanP4 * (q11EdgeS002G015082F01AtanDown ^ 2)) = N3.frac (54982312888564605759879845820354367459491689441476087642726184189572937435160509558603683628940582275390625) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (54982312888564605759879845820354367459491689441476087642726184189572937435160509558603683628940582275390625 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (54982312888564605759879845820354367459491689441476087642726184189572937435160509558603683628940582275390625 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G015082F01AtanP4 * (q11EdgeS002G015082F01AtanDown ^ 2)) = q11EdgeS002G015082F01AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G015082F01AtanDown ^ 2) 4 q11EdgeS002G015082F01AtanP4 q11EdgeS002G015082F01AtanP5 q11EdgeS002G015082F01AtanP4_exact hBridge19
private theorem root158SharedFracBridge_29ed2b9f98fb48b8 : q11EdgeS002G015082F01AtanP6 = N3.frac (122537102245755840769876061412218209123533491528585148923583296585065157668829786267046875642127886295147984666883945465087890625) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS002G015082F01AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G015082F01AtanP6_exact : (q11EdgeS002G015082F01AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS002G015082F01AtanP6 := by
  have hBridge1 : q11EdgeS002G015082F01AtanP6 = N3.frac (122537102245755840769876061412218209123533491528585148923583296585065157668829786267046875642127886295147984666883945465087890625) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_29ed2b9f98fb48b8
  have hBridge2 : q11EdgeS002G015082F01AtanP5 = N3.frac (54982312888564605759879845820354367459491689441476087642726184189572937435160509558603683628940582275390625) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_3c5a6d6cff5de60c
  have hBridge3 : q11EdgeS002G015082F01AtanDown = N3.frac (47208728175) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (47208728175 : Int) * (47208728175 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2228664015901038830625 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G015082F01AtanDown * q11EdgeS002G015082F01AtanDown) = N3.frac (2228664015901038830625) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G015082F01AtanDown ^ 2) = (q11EdgeS002G015082F01AtanDown * q11EdgeS002G015082F01AtanDown) := pow_two q11EdgeS002G015082F01AtanDown
  have hBridge10 : (q11EdgeS002G015082F01AtanDown ^ 2) = N3.frac (2228664015901038830625) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (54982312888564605759879845820354367459491689441476087642726184189572937435160509558603683628940582275390625 : Int) * (2228664015901038830625 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (122537102245755840769876061412218209123533491528585148923583296585065157668829786267046875642127886295147984666883945465087890625 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G015082F01AtanP5 * (q11EdgeS002G015082F01AtanDown ^ 2)) = N3.frac (122537102245755840769876061412218209123533491528585148923583296585065157668829786267046875642127886295147984666883945465087890625) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (122537102245755840769876061412218209123533491528585148923583296585065157668829786267046875642127886295147984666883945465087890625 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (122537102245755840769876061412218209123533491528585148923583296585065157668829786267046875642127886295147984666883945465087890625 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G015082F01AtanP5 * (q11EdgeS002G015082F01AtanDown ^ 2)) = q11EdgeS002G015082F01AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G015082F01AtanDown ^ 2) 5 q11EdgeS002G015082F01AtanP5 q11EdgeS002G015082F01AtanP6 q11EdgeS002G015082F01AtanP5_exact hBridge19
def q11EdgeS002G015082F01AtanSeries : QI := ⟨((21061514362144857832284783737332688609508921363598770266063760104947024226561023227400739437351030242331030478784387166554082979146161645184103828207991505275 : Rat) / (143 * 2 ^ 520)), ((21061514362591268002246027154405786768489901801599173083025198115315997505044880686056395368156879120005115898449609596993322776056037031829122035001419906693 : Rat) / (143 * 2 ^ 520))⟩
def q11EdgeS002G015082F01AtanShifted : QI := ⟨((21061514362144857832284783737332688609508921363598770266063760104947024226561023227400739437351030242331030478784387166554082979146161645184103828207991505275 : Rat) / (143 * 2 ^ 520)), ((21061514362591268002246027154405786768489901801599173083025198115315997505044880686056395368156879120005115898449609596993322776056037031829122035001419906693 : Rat) / (143 * 2 ^ 520))⟩
def q11EdgeS002G015082F01AtanPositive : QI := ⟨((71519585654366414771829592073739689930403588417752916457913248880600133876671757708579608784383184606135330468726875983401740066238097161099212588064113243373596382725593739 : Rat) / (13637542724609375 * 2 ^ 520)), ((71519585654408987763431098171587608548804830671406633584009522410622774578189089608729382155018265984719991999336168245845628084677612255226227636806724852029620859264640373 : Rat) / (13637542724609375 * 2 ^ 520))⟩
def q11EdgeS002G015082F01AtanValue : QI := ⟨((1679929075841 : Rat) / 1099511627776), ((1679929075843 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_f11255d99b90dd4e : q11EdgeS002G015082F01AtanSeries.lo = N3.frac (21061514362144857832284783737332688609508921363598770266063760104947024226561023227400739437351030242331030478784387166554082979146161645184103828207991505275) (((143 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G015082F01AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_37c2d8763b627ee7 : q11EdgeS002G015082F01AtanSeries.hi = N3.frac (21061514362591268002246027154405786768489901801599173083025198115315997505044880686056395368156879120005115898449609596993322776056037031829122035001419906693) (((143 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G015082F01AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G015082F01AtanSeries_exact : atser q11EdgeS002G015082F01AtanRatio = q11EdgeS002G015082F01AtanSeries := by
  refine q11Atser082_exact q11EdgeS002G015082F01AtanRatio q11EdgeS002G015082F01AtanDown q11EdgeS002G015082F01AtanUp q11EdgeS002G015082F01AtanH0 q11EdgeS002G015082F01AtanP6 q11EdgeS002G015082F01AtanSeries
    q11EdgeS002G015082F01AtanDown_exact q11EdgeS002G015082F01AtanUp_exact q11EdgeS002G015082F01AtanH0_exact q11EdgeS002G015082F01AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G015082F01AtanDown = N3.frac (47208728175) (1099511627776) := rfl
  have hBridge5 : q11EdgeS002G015082F01AtanUp = N3.frac (2950545511) (68719476736) := rfl
  have hBridge6 : q11EdgeS002G015082F01AtanH0 = N3.frac (28387313149760449264416100626692548407164797001863936638610750819845006477124617320201943772424065674528501405845401756511) (((11 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_0d4a5321f21aecee
  have hBridge7 : q11EdgeS002G015082F01AtanP6 = N3.frac (122537102245755840769876061412218209123533491528585148923583296585065157668829786267046875642127886295147984666883945465087890625) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_29ed2b9f98fb48b8
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt10 : (0 : Int) * 1099511627776 ≤ (47208728175 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 47208728175 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS002G015082F01AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((11 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt14 : (((11 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt15 : (47208728175 : Int) * (28387313149760449264416100626692548407164797001863936638610750819845006477124617320201943772424065674528501405845401756511 : Int) * (((11 * 2 ^ 440 : Nat) : Int) : Int) = (1340128950105644115689698394578975667051872124090049553107598145086721306409690414670310499659001777257164044158660927596795335397425 : Int) * 1099511627776 * ((11 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS002G015082F01AtanDown * q11EdgeS002G015082F01AtanH0) = N3.frac (1340128950105644115689698394578975667051872124090049553107598145086721306409690414670310499659001777257164044158660927596795335397425) (((11 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (47208728175 : Int) * (122537102245755840769876061412218209123533491528585148923583296585065157668829786267046875642127886295147984666883945465087890625 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (5784820751272069534323661711649016058298197597081641537875337695454746793051302050224363912172243962694949029537992105732858180999755859375 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS002G015082F01AtanDown * q11EdgeS002G015082F01AtanP6) = N3.frac (5784820751272069534323661711649016058298197597081641537875337695454746793051302050224363912172243962694949029537992105732858180999755859375) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (5784820751272069534323661711649016058298197597081641537875337695454746793051302050224363912172243962694949029537992105732858180999755859375 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (5784820751272069534323661711649016058298197597081641537875337695454746793051302050224363912172243962694949029537992105732858180999755859375 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS002G015082F01AtanDown * q11EdgeS002G015082F01AtanP6) / (13 : Rat)) = N3.frac (5784820751272069534323661711649016058298197597081641537875337695454746793051302050224363912172243962694949029537992105732858180999755859375) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((11 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt30 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((143 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 143 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 142)
  have hInt32 : ((1340128950105644115689698394578975667051872124090049553107598145086721306409690414670310499659001777257164044158660927596795335397425 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (5784820751272069534323661711649016058298197597081641537875337695454746793051302050224363912172243962694949029537992105732858180999755859375 : Int) * ((11 * 2 ^ 440 : Nat) : Int)) * (((143 * 2 ^ 520 : Nat) : Int) : Int) = (21061514362144857832284783737332688609508921363598770266063760104947024226561023227400739437351030242331030478784387166554082979146161645184103828207991505275 : Int) * ((11 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS002G015082F01AtanDown * q11EdgeS002G015082F01AtanH0) - ((q11EdgeS002G015082F01AtanDown * q11EdgeS002G015082F01AtanP6) / (13 : Rat))) = N3.frac (21061514362144857832284783737332688609508921363598770266063760104947024226561023227400739437351030242331030478784387166554082979146161645184103828207991505275) (((143 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((11 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt35 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((143 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 143 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 142)
  have hInt37 : ((1340128950105644115689698394578975667051872124090049553107598145086721306409690414670310499659001777257164044158660927596795335397425 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (5784820751272069534323661711649016058298197597081641537875337695454746793051302050224363912172243962694949029537992105732858180999755859375 : Int) * ((11 * 2 ^ 440 : Nat) : Int)) * (((143 * 2 ^ 520 : Nat) : Int) : Int) = (21061514362144857959550840265318218364629479019877123548624107240743138059818452527405168884479675347267036546573754345842961628981987971306983810202620411525 : Int) * ((11 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS002G015082F01AtanDown * q11EdgeS002G015082F01AtanH0) + ((q11EdgeS002G015082F01AtanDown * q11EdgeS002G015082F01AtanP6) / (13 : Rat))) = N3.frac (21061514362144857959550840265318218364629479019877123548624107240743138059818452527405168884479675347267036546573754345842961628981987971306983810202620411525) (((143 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((2950545511 : Int) * 1099511627776 - (47208728175 : Int) * 68719476736) * (1099511627776 : Int) = (1 : Int) * 68719476736 * 1099511627776 := rfl
  have hBridge43 : (q11EdgeS002G015082F01AtanUp - q11EdgeS002G015082F01AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((143 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 143 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 142)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((143 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 143 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 142)
  have hInt47 : ((21061514362144857959550840265318218364629479019877123548624107240743138059818452527405168884479675347267036546573754345842961628981987971306983810202620411525 : Int) * 1099511627776 + (1 : Int) * ((143 * 2 ^ 520 : Nat) : Int)) * (((143 * 2 ^ 520 : Nat) : Int) : Int) = (21061514362591268002246027154405786768489901801599173083025198115315997505044880686056395368156879120005115898449609596993322776056037031829122035001419906693 : Int) * ((143 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS002G015082F01AtanDown * q11EdgeS002G015082F01AtanH0) + ((q11EdgeS002G015082F01AtanDown * q11EdgeS002G015082F01AtanP6) / (13 : Rat))) + (q11EdgeS002G015082F01AtanUp - q11EdgeS002G015082F01AtanDown)) = N3.frac (21061514362591268002246027154405786768489901801599173083025198115315997505044880686056395368156879120005115898449609596993322776056037031829122035001419906693) (((143 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS002G015082F01AtanSeries.lo = N3.frac (21061514362144857832284783737332688609508921363598770266063760104947024226561023227400739437351030242331030478784387166554082979146161645184103828207991505275) (((143 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_f11255d99b90dd4e
  have hBridge52 : q11EdgeS002G015082F01AtanSeries.hi = N3.frac (21061514362591268002246027154405786768489901801599173083025198115315997505044880686056395368156879120005115898449609596993322776056037031829122035001419906693) (((143 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_37c2d8763b627ee7
  have hInt53 : (((143 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 143 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 142)
  have hInt54 : (((143 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 143 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 142)
  have hInt55 : (21061514362144857832284783737332688609508921363598770266063760104947024226561023227400739437351030242331030478784387166554082979146161645184103828207991505275 : Int) * ((143 * 2 ^ 520 : Nat) : Int) = (21061514362144857832284783737332688609508921363598770266063760104947024226561023227400739437351030242331030478784387166554082979146161645184103828207991505275 : Int) * ((143 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS002G015082F01AtanDown * q11EdgeS002G015082F01AtanH0) - ((q11EdgeS002G015082F01AtanDown * q11EdgeS002G015082F01AtanP6) / (13 : Rat))) = q11EdgeS002G015082F01AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((143 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 143 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 142)
  have hInt58 : (((143 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 143 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 142)
  have hInt59 : (21061514362591268002246027154405786768489901801599173083025198115315997505044880686056395368156879120005115898449609596993322776056037031829122035001419906693 : Int) * ((143 * 2 ^ 520 : Nat) : Int) = (21061514362591268002246027154405786768489901801599173083025198115315997505044880686056395368156879120005115898449609596993322776056037031829122035001419906693 : Int) * ((143 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS002G015082F01AtanDown * q11EdgeS002G015082F01AtanH0) + ((q11EdgeS002G015082F01AtanDown * q11EdgeS002G015082F01AtanP6) / (13 : Rat))) + (q11EdgeS002G015082F01AtanUp - q11EdgeS002G015082F01AtanDown)) = q11EdgeS002G015082F01AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_88b44f8b8e1922a6 : q11EdgeS002G015082F01AtanShifted.lo = N3.frac (21061514362144857832284783737332688609508921363598770266063760104947024226561023227400739437351030242331030478784387166554082979146161645184103828207991505275) (((143 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G015082F01AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_af22cdda6b79e408 : q11EdgeS002G015082F01AtanShifted.hi = N3.frac (21061514362591268002246027154405786768489901801599173083025198115315997505044880686056395368156879120005115898449609596993322776056037031829122035001419906693) (((143 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G015082F01AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G015082F01AtanShifted_exact : atanS q11EdgeS002G015082F01AtanReduced = q11EdgeS002G015082F01AtanShifted := by
  refine q11AtanS082_exact q11EdgeS002G015082F01AtanReduced q11EdgeS002G015082F01AtanRatio q11EdgeS002G015082F01AtanIndex q11EdgeS002G015082F01AtanSeries q11EdgeS002G015082F01AtanShifted
    q11EdgeS002G015082F01AtanIndex_exact q11EdgeS002G015082F01AtanRatio_exact q11EdgeS002G015082F01AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G015082F01AtanSeries.lo = N3.frac (21061514362144857832284783737332688609508921363598770266063760104947024226561023227400739437351030242331030478784387166554082979146161645184103828207991505275) (((143 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_f11255d99b90dd4e
  have hBridge5 : q11EdgeS002G015082F01AtanSeries.hi = N3.frac (21061514362591268002246027154405786768489901801599173083025198115315997505044880686056395368156879120005115898449609596993322776056037031829122035001419906693) (((143 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_37c2d8763b627ee7
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((143 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 143 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 142)
  have hInt8 : (((143 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 143 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 142)
  have hInt9 : ((0 : Int) * ((143 * 2 ^ 520 : Nat) : Int) + (21061514362144857832284783737332688609508921363598770266063760104947024226561023227400739437351030242331030478784387166554082979146161645184103828207991505275 : Int) * 1) * (((143 * 2 ^ 520 : Nat) : Int) : Int) = (21061514362144857832284783737332688609508921363598770266063760104947024226561023227400739437351030242331030478784387166554082979146161645184103828207991505275 : Int) * 1 * ((143 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS002G015082F01AtanSeries.lo) = N3.frac (21061514362144857832284783737332688609508921363598770266063760104947024226561023227400739437351030242331030478784387166554082979146161645184103828207991505275) (((143 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((143 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 143 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 142)
  have hInt13 : (((143 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 143 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 142)
  have hInt14 : ((0 : Int) * ((143 * 2 ^ 520 : Nat) : Int) + (21061514362591268002246027154405786768489901801599173083025198115315997505044880686056395368156879120005115898449609596993322776056037031829122035001419906693 : Int) * 1) * (((143 * 2 ^ 520 : Nat) : Int) : Int) = (21061514362591268002246027154405786768489901801599173083025198115315997505044880686056395368156879120005115898449609596993322776056037031829122035001419906693 : Int) * 1 * ((143 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS002G015082F01AtanSeries.hi) = N3.frac (21061514362591268002246027154405786768489901801599173083025198115315997505044880686056395368156879120005115898449609596993322776056037031829122035001419906693) (((143 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS002G015082F01AtanShifted.lo = N3.frac (21061514362144857832284783737332688609508921363598770266063760104947024226561023227400739437351030242331030478784387166554082979146161645184103828207991505275) (((143 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_88b44f8b8e1922a6
  have hBridge17 : q11EdgeS002G015082F01AtanShifted.hi = N3.frac (21061514362591268002246027154405786768489901801599173083025198115315997505044880686056395368156879120005115898449609596993322776056037031829122035001419906693) (((143 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_af22cdda6b79e408
  have hInt18 : (((143 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 143 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 142)
  have hInt19 : (((143 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 143 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 142)
  have hInt20 : (21061514362144857832284783737332688609508921363598770266063760104947024226561023227400739437351030242331030478784387166554082979146161645184103828207991505275 : Int) * ((143 * 2 ^ 520 : Nat) : Int) = (21061514362144857832284783737332688609508921363598770266063760104947024226561023227400739437351030242331030478784387166554082979146161645184103828207991505275 : Int) * ((143 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS002G015082F01AtanSeries.lo) = q11EdgeS002G015082F01AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((143 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 143 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 142)
  have hInt23 : (((143 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 143 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 142)
  have hInt24 : (21061514362591268002246027154405786768489901801599173083025198115315997505044880686056395368156879120005115898449609596993322776056037031829122035001419906693 : Int) * ((143 * 2 ^ 520 : Nat) : Int) = (21061514362591268002246027154405786768489901801599173083025198115315997505044880686056395368156879120005115898449609596993322776056037031829122035001419906693 : Int) * ((143 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS002G015082F01AtanSeries.hi) = q11EdgeS002G015082F01AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS002G015082F01AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_ae90e0288d9da4e3 : q11EdgeS002G015082F01AtanPositive.lo = N3.frac (71519585654366414771829592073739689930403588417752916457913248880600133876671757708579608784383184606135330468726875983401740066238097161099212588064113243373596382725593739) (((13637542724609375 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G015082F01AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_32beb946773877af : q11EdgeS002G015082F01AtanPositive.hi = N3.frac (71519585654408987763431098171587608548804830671406633584009522410622774578189089608729382155018265984719991999336168245845628084677612255226227636806724852029620859264640373) (((13637542724609375 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G015082F01AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G015082F01AtanPositive_exact : atanP q11EdgeS002G015082F01AtanMagnitude = q11EdgeS002G015082F01AtanPositive := by
  refine q11AtanP082_exact q11EdgeS002G015082F01AtanMagnitude q11EdgeS002G015082F01AtanReduced q11EdgeS002G015082F01AtanShifted q11EdgeS002G015082F01AtanPositive
    q11EdgeS002G015082F01AtanReduced_exact q11EdgeS002G015082F01AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G015082F01AtanMagnitude = N3.frac (19568339701923945259429) (840187958450000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (840187958450000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 840187958449999999999 rfl
  have hInt7 : (1 : Int) * 840187958450000000000 < (19568339701923945259429 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 18728151743473945259428 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS002G015082F01AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS002G015082F01AtanShifted.lo = N3.frac (21061514362144857832284783737332688609508921363598770266063760104947024226561023227400739437351030242331030478784387166554082979146161645184103828207991505275) (((143 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_88b44f8b8e1922a6
  have hBridge24 : q11EdgeS002G015082F01AtanShifted.hi = N3.frac (21061514362591268002246027154405786768489901801599173083025198115315997505044880686056395368156879120005115898449609596993322776056037031829122035001419906693) (((143 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_af22cdda6b79e408
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((143 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 143 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 142)
  have hInt32 : (((13637542724609375 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13637542724609375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 13637542724609374)
  have hInt33 : ((157079632679489661923 : Int) * ((143 * 2 ^ 520 : Nat) : Int) - (21061514362591268002246027154405786768489901801599173083025198115315997505044880686056395368156879120005115898449609596993322776056037031829122035001419906693 : Int) * 100000000000000000000) * (((13637542724609375 * 2 ^ 520 : Nat) : Int) : Int) = (71519585654366414771829592073739689930403588417752916457913248880600133876671757708579608784383184606135330468726875983401740066238097161099212588064113243373596382725593739 : Int) * 100000000000000000000 * ((143 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS002G015082F01AtanShifted.hi) = N3.frac (71519585654366414771829592073739689930403588417752916457913248880600133876671757708579608784383184606135330468726875983401740066238097161099212588064113243373596382725593739) (((13637542724609375 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((143 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 143 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 142)
  have hInt42 : (((13637542724609375 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13637542724609375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 13637542724609374)
  have hInt43 : ((314159265358979323847 : Int) * ((143 * 2 ^ 520 : Nat) : Int) - (21061514362144857832284783737332688609508921363598770266063760104947024226561023227400739437351030242331030478784387166554082979146161645184103828207991505275 : Int) * 200000000000000000000) * (((13637542724609375 * 2 ^ 520 : Nat) : Int) : Int) = (71519585654408987763431098171587608548804830671406633584009522410622774578189089608729382155018265984719991999336168245845628084677612255226227636806724852029620859264640373 : Int) * 200000000000000000000 * ((143 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS002G015082F01AtanShifted.lo) = N3.frac (71519585654408987763431098171587608548804830671406633584009522410622774578189089608729382155018265984719991999336168245845628084677612255226227636806724852029620859264640373) (((13637542724609375 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS002G015082F01AtanPositive.lo = N3.frac (71519585654366414771829592073739689930403588417752916457913248880600133876671757708579608784383184606135330468726875983401740066238097161099212588064113243373596382725593739) (((13637542724609375 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_ae90e0288d9da4e3
  have hBridge46 : q11EdgeS002G015082F01AtanPositive.hi = N3.frac (71519585654408987763431098171587608548804830671406633584009522410622774578189089608729382155018265984719991999336168245845628084677612255226227636806724852029620859264640373) (((13637542724609375 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_32beb946773877af
  have hInt47 : (((13637542724609375 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13637542724609375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 13637542724609374)
  have hInt48 : (((13637542724609375 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13637542724609375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 13637542724609374)
  have hInt49 : (71519585654366414771829592073739689930403588417752916457913248880600133876671757708579608784383184606135330468726875983401740066238097161099212588064113243373596382725593739 : Int) * ((13637542724609375 * 2 ^ 520 : Nat) : Int) = (71519585654366414771829592073739689930403588417752916457913248880600133876671757708579608784383184606135330468726875983401740066238097161099212588064113243373596382725593739 : Int) * ((13637542724609375 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS002G015082F01AtanShifted.hi) = q11EdgeS002G015082F01AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((13637542724609375 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13637542724609375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 13637542724609374)
  have hInt52 : (((13637542724609375 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13637542724609375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 13637542724609374)
  have hInt53 : (71519585654408987763431098171587608548804830671406633584009522410622774578189089608729382155018265984719991999336168245845628084677612255226227636806724852029620859264640373 : Int) * ((13637542724609375 * 2 ^ 520 : Nat) : Int) = (71519585654408987763431098171587608548804830671406633584009522410622774578189089608729382155018265984719991999336168245845628084677612255226227636806724852029620859264640373 : Int) * ((13637542724609375 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS002G015082F01AtanShifted.lo) = q11EdgeS002G015082F01AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS002G015082F01AtanValue_exact : atanI q11EdgeS002G015082F01AtanArgument = q11EdgeS002G015082F01AtanValue := by
  refine q11AtanI082_exact q11EdgeS002G015082F01AtanArgument q11EdgeS002G015082F01AtanMagnitude q11EdgeS002G015082F01AtanPositive q11EdgeS002G015082F01AtanValue
    q11EdgeS002G015082F01AtanMagnitude_exact q11EdgeS002G015082F01AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G015082F01AtanArgument = N3.frac (19568339701923945259429) (840187958450000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (840187958450000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 840187958449999999999 rfl
  have hInt7 : (0 : Int) * 840187958450000000000 ≤ (19568339701923945259429 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 19568339701923945259429 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS002G015082F01AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS002G015082F01AtanPositive.lo = N3.frac (71519585654366414771829592073739689930403588417752916457913248880600133876671757708579608784383184606135330468726875983401740066238097161099212588064113243373596382725593739) (((13637542724609375 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_ae90e0288d9da4e3
  have hBridge10 : q11EdgeS002G015082F01AtanPositive.hi = N3.frac (71519585654408987763431098171587608548804830671406633584009522410622774578189089608729382155018265984719991999336168245845628084677612255226227636806724852029620859264640373) (((13637542724609375 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_32beb946773877af
  have hInt11 : 0 < ((13637542724609375 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 13637542724609375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 13637542724609374)
  have hInt12 : (1679929075841 : Int) * ((13637542724609375 * 2 ^ 520 : Nat) : Int) ≤ (71519585654366414771829592073739689930403588417752916457913248880600133876671757708579608784383184606135330468726875983401740066238097161099212588064113243373596382725593739 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 6555059009754965110967829084356259714211872431010232896873483082443191252336069785795802641186526513790784552536425638851487251576683609044659370629215669843059503964094464 rfl
  have hInt13 : (71519585654366414771829592073739689930403588417752916457913248880600133876671757708579608784383184606135330468726875983401740066238097161099212588064113243373596382725593739 : Int) * 1099511627776 < ((1679929075841 : Int)+1) * ((13637542724609375 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 40254426683159863630220783580278408162486108827405593592737583481331522036250776349034959679073902933466895030487683376580319517029477511617938573898861130156940496035905535 rfl
  have hBridge14 : (rdn q11EdgeS002G015082F01AtanPositive.lo) = N3.frac (1679929075841) 1099511627776 := root129_rdn_cert (1679929075841 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((13637542724609375 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 13637542724609375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 13637542724609374)
  have hInt16 : ((1679929075843 : Int)-1) * ((13637542724609375 * 2 ^ 520 : Nat) : Int) < (71519585654408987763431098171587608548804830671406633584009522410622774578189089608729382155018265984719991999336168245845628084677612255226227636806724852029620859264640373 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 6555072611906083147734147031648448852823091919756763890197700377980628573877640595441525778773403612763689520513423640114025026686696427418933312840502738188546876477800447 rfl
  have hInt17 : (71519585654408987763431098171587608548804830671406633584009522410622774578189089608729382155018265984719991999336168245845628084677612255226227636806724852029620859264640373 : Int) * 1099511627776 ≤ (1679929075843 : Int) * ((13637542724609375 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 40254413081008745593454465632986219023874889338659062599413366185794084714709205539389236541487025834493990062510685375317781741919464693243664631687574061811453123522199552 rfl
  have hBridge18 : (rup q11EdgeS002G015082F01AtanPositive.hi) = N3.frac (1679929075843) 1099511627776 := root129_rup_cert (1679929075843 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS002G015082F01AtanValue.lo = N3.frac (1679929075841) (1099511627776) := rfl
  have hBridge20 : q11EdgeS002G015082F01AtanValue.hi = N3.frac (1679929075843) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1679929075841 : Int) * 1099511627776 = (1679929075841 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS002G015082F01AtanPositive.lo) = q11EdgeS002G015082F01AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1679929075843 : Int) * 1099511627776 = (1679929075843 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS002G015082F01AtanPositive.hi) = q11EdgeS002G015082F01AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS002G015082F01 : EV := ⟨⟨((455429557691 : Rat) / 274877906944), ((1821718230769 : Rat) / 1099511627776)⟩, ⟨((2990728623595 : Rat) / 2199023255552), ((2990728623597 : Rat) / 2199023255552)⟩, ⟨((1679929075841 : Rat) / 1099511627776), ((1679929075843 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS002G015082F01AtU_exact : edge q11EdgeS002G015082F01U q11EdgeS002G015082Y = q11EdgeS002G015082F01 := by
  refine q11Edge082_exact q11EdgeS002G015082F01U q11EdgeS002G015082Y q11EdgeS002G015082F01LogArgument q11EdgeS002G015082F01AtanArgument q11EdgeS002G015082F01LogValue q11EdgeS002G015082F01AtanValue q11EdgeS002G015082F01
    q11EdgeS002G015082F01LogArgument_exact q11EdgeS002G015082F01AtanArgument_exact q11EdgeS002G015082F01LogValue_exact q11EdgeS002G015082F01AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G015082F01U = N3.frac (19568339701923945259429) (5026922286208286605000) := rfl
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
  have hInt18 : (0 : Int) * 5026922286208286605000 ≤ (19568339701923945259429 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 19568339701923945259429 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS002G015082F01U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (1005384457241657321 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1005384457241657320 rfl
  have hInt22 : (0 : Int) * 1005384457241657321 ≤ (168037591690000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 168037591690000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS002G015082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS002G015082F01LogValue.lo = N3.frac (2990728623595) (1099511627776) := rfl
  have hBridge25 : q11EdgeS002G015082F01LogValue.hi = N3.frac (2990728623597) (1099511627776) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (2990728623595 : Int) * (2199023255552 : Int) = (2990728623595 : Int) * 2 * 1099511627776 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G015082F01LogValue.lo) = N3.frac (2990728623595) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (2990728623597 : Int) * (2199023255552 : Int) = (2990728623597 : Int) * 2 * 1099511627776 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G015082F01LogValue.hi) = N3.frac (2990728623597) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS002G015082F01AtanValue.lo = N3.frac (1679929075841) (1099511627776) := rfl
  have hBridge37 : q11EdgeS002G015082F01AtanValue.hi = N3.frac (1679929075843) (1099511627776) := rfl
  have hInt38 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((2990728623595 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (791705368043 : Int) * 2199023255552 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G015082F01LogValue.lo) - (1 : Rat)) = N3.frac (791705368043) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (5026922286208286605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (11054319011224649120086973480960000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (19568339701923945259429 : Int) * (791705368043 : Int) * (11054319011224649120086973480960000 : Int) = (15492359585702145996810821561027447 : Int) * 5026922286208286605000 * 2199023255552 := rfl
  have hBridge47 : (q11EdgeS002G015082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G015082F01LogValue.lo) - (1 : Rat))) = N3.frac (15492359585702145996810821561027447) (11054319011224649120086973480960000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (1005384457241657321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (8636186727519257125067948032 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (168037591690000000 : Int) * (1679929075841 : Int) * (8636186727519257125067948032 : Int) = (2205400282143195323135078125 : Int) * 1005384457241657321 * 1099511627776 := rfl
  have hBridge52 : (q11EdgeS002G015082Y * q11EdgeS002G015082F01AtanValue.lo) = N3.frac (2205400282143195323135078125) (8636186727519257125067948032) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (11054319011224649120086973480960000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (8636186727519257125067948032 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (11054319011224649120086973480960000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((15492359585702145996810821561027447 : Int) * 8636186727519257125067948032 + (2205400282143195323135078125 : Int) * 11054319011224649120086973480960000) * (11054319011224649120086973480960000 : Int) = (18315271946845436010423721561027447 : Int) * 11054319011224649120086973480960000 * 8636186727519257125067948032 := rfl
  have hBridge57 : ((q11EdgeS002G015082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G015082F01LogValue.lo) - (1 : Rat))) + (q11EdgeS002G015082Y * q11EdgeS002G015082F01AtanValue.lo)) = N3.frac (18315271946845436010423721561027447) (11054319011224649120086973480960000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((2990728623597 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (791705368045 : Int) * 2199023255552 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G015082F01LogValue.hi) - (1 : Rat)) = N3.frac (791705368045) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (5026922286208286605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (76236682836032062897151541248000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (19568339701923945259429 : Int) * (791705368045 : Int) * (76236682836032062897151541248000 : Int) = (106843859212008846042859789321009 : Int) * 5026922286208286605000 * 2199023255552 := rfl
  have hBridge67 : (q11EdgeS002G015082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G015082F01LogValue.hi) - (1 : Rat))) = N3.frac (106843859212008846042859789321009) (76236682836032062897151541248000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (1005384457241657321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (8636186727519257125067948032 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (168037591690000000 : Int) * (1679929075843 : Int) * (8636186727519257125067948032 : Int) = (2205400282145820910505234375 : Int) * 1005384457241657321 * 1099511627776 := rfl
  have hBridge72 : (q11EdgeS002G015082Y * q11EdgeS002G015082F01AtanValue.hi) = N3.frac (2205400282145820910505234375) (8636186727519257125067948032) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (76236682836032062897151541248000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (8636186727519257125067948032 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (2210863802244929824017394696192000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((106843859212008846042859789321009 : Int) * 8636186727519257125067948032 + (2205400282145820910505234375 : Int) * 76236682836032062897151541248000) * (2210863802244929824017394696192000 : Int) = (3663054389377586688332273890309261 : Int) * 76236682836032062897151541248000 * 8636186727519257125067948032 := rfl
  have hBridge77 : ((q11EdgeS002G015082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G015082F01LogValue.hi) - (1 : Rat))) + (q11EdgeS002G015082Y * q11EdgeS002G015082F01AtanValue.hi)) = N3.frac (3663054389377586688332273890309261) (2210863802244929824017394696192000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (11054319011224649120086973480960000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (1821718230764 : Int) * 11054319011224649120086973480960000 ≤ (18315271946845436010423721561027447 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 7116244105902693511238333730127872 rfl
  have hInt80 : (18315271946845436010423721561027447 : Int) * 1099511627776 < ((1821718230764 : Int)+1) * 11054319011224649120086973480960000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3938074905321955608848639750832127 rfl
  have hBridge81 : (rdn ((q11EdgeS002G015082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G015082F01LogValue.lo) - (1 : Rat))) + (q11EdgeS002G015082Y * q11EdgeS002G015082F01AtanValue.lo))) = N3.frac (1821718230764) 1099511627776 := root129_rdn_cert (1821718230764 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (2210863802244929824017394696192000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((1821718230769 : Int)-1) * 2210863802244929824017394696192000 < (3663054389377586688332273890309261 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1925077571481791885762527322177535 rfl
  have hInt84 : (3663054389377586688332273890309261 : Int) * 1099511627776 ≤ (1821718230769 : Int) * 2210863802244929824017394696192000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 285786230763137938254867374014464 rfl
  have hBridge85 : (rup ((q11EdgeS002G015082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G015082F01LogValue.hi) - (1 : Rat))) + (q11EdgeS002G015082Y * q11EdgeS002G015082F01AtanValue.hi))) = N3.frac (1821718230769) 1099511627776 := root129_rup_cert (1821718230769 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS002G015082F01.g.lo = N3.frac (455429557691) (274877906944) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (1821718230764 : Int) * 274877906944 = (455429557691 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS002G015082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G015082F01LogValue.lo) - (1 : Rat))) + (q11EdgeS002G015082Y * q11EdgeS002G015082F01AtanValue.lo))) = q11EdgeS002G015082F01.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS002G015082F01.g.hi = N3.frac (1821718230769) (1099511627776) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (1821718230769 : Int) * 1099511627776 = (1821718230769 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS002G015082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G015082F01LogValue.hi) - (1 : Rat))) + (q11EdgeS002G015082Y * q11EdgeS002G015082F01AtanValue.hi))) = q11EdgeS002G015082F01.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS002G015082F01.l.lo = N3.frac (2990728623595) (2199023255552) := rfl
  have hInt97 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (2990728623595 : Int) * 2199023255552 = (2990728623595 : Int) * 2199023255552 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G015082F01LogValue.lo) = q11EdgeS002G015082F01.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS002G015082F01.l.hi = N3.frac (2990728623597) (2199023255552) := rfl
  have hInt102 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (2990728623597 : Int) * 2199023255552 = (2990728623597 : Int) * 2199023255552 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G015082F01LogValue.hi) = q11EdgeS002G015082F01.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS002G015082F01.a.lo = N3.frac (1679929075841) (1099511627776) := rfl
  have hInt107 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (1679929075841 : Int) * 1099511627776 = (1679929075841 : Int) * 1099511627776 := rfl
  have hBridge110 : q11EdgeS002G015082F01AtanValue.lo = q11EdgeS002G015082F01.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS002G015082F01.a.hi = N3.frac (1679929075843) (1099511627776) := rfl
  have hInt112 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (1679929075843 : Int) * 1099511627776 = (1679929075843 : Int) * 1099511627776 := rfl
  have hBridge115 : q11EdgeS002G015082F01AtanValue.hi = q11EdgeS002G015082F01.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS002G015082F01_exact : edge (q11EdgeS002G015082X + frequencyEdge 1) q11EdgeS002G015082Y = q11EdgeS002G015082F01 := by
  rw [q11EdgeS002G015082F01U_exact]
  exact q11EdgeS002G015082F01AtU_exact

end Li2Lean.P0.Q11Data
end
