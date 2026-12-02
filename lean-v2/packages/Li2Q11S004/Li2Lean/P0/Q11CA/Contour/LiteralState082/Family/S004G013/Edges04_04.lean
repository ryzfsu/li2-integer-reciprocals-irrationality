/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S004G013.Coordinates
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
def q11EdgeS004G013082P04U : Rat := ((7759861245093982763299 : Rat) / 5580025277611661005000)
def q11EdgeS004G013082P04LogArgument : Rat := ((75423999334728093811855169654307315861363401 : Rat) / 31136682098785094467084575955037610025000000)
def q11EdgeS004G013082P04AtanArgument : Rat := ((7759861245093982763299 : Rat) / 3899814456050000000000)
theorem q11EdgeS004G013082P04U_exact : q11EdgeS004G013082X - pinnedEdge 4 = q11EdgeS004G013082P04U := by
  have hBridge1 : q11EdgeS004G013082X = N3.frac (11944880203302728517049) (5580025277611661005000) := rfl
  have hBridge2 : pinnedEdge 4 = N3.frac (24) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (5580025277611661005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (5580025277611661005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((11944880203302728517049 : Int) * 32 - (24 : Int) * 5580025277611661005000) * (5580025277611661005000 : Int) = (7759861245093982763299 : Int) * 5580025277611661005000 * 32 := rfl
  have hBridge7 : (q11EdgeS004G013082X - pinnedEdge 4) = N3.frac (7759861245093982763299) (5580025277611661005000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS004G013082P04U = N3.frac (7759861245093982763299) (5580025277611661005000) := rfl
  have hInt9 : (5580025277611661005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (5580025277611661005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (7759861245093982763299 : Int) * 5580025277611661005000 = (7759861245093982763299 : Int) * 5580025277611661005000 := rfl
  have hBridge12 : (q11EdgeS004G013082X - pinnedEdge 4) = q11EdgeS004G013082P04U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS004G013082P04LogArgument_exact : q11EdgeS004G013082P04U ^ 2 + q11EdgeS004G013082Y ^ 2 = q11EdgeS004G013082P04LogArgument := by
  have hBridge1 : q11EdgeS004G013082P04U = N3.frac (7759861245093982763299) (5580025277611661005000) := rfl
  have hInt2 : (5580025277611661005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (5580025277611661005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (31136682098785094467084575955037610025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (7759861245093982763299 : Int) * (7759861245093982763299 : Int) * (31136682098785094467084575955037610025000000 : Int) = (60215446543111536430252669654307315861363401 : Int) * 5580025277611661005000 * 5580025277611661005000 := rfl
  have hBridge6 : (q11EdgeS004G013082P04U * q11EdgeS004G013082P04U) = N3.frac (60215446543111536430252669654307315861363401) (31136682098785094467084575955037610025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G013082P04U ^ 2) = (q11EdgeS004G013082P04U * q11EdgeS004G013082P04U) := pow_two q11EdgeS004G013082P04U
  have hBridge8 : (q11EdgeS004G013082P04U ^ 2) = N3.frac (60215446543111536430252669654307315861363401) (31136682098785094467084575955037610025000000) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G013082Y = N3.frac (779962891210000000) (1116005055522332201) := rfl
  have hInt10 : (1116005055522332201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1116005055522332201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1245467283951403778683383038201504401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (779962891210000000 : Int) * (779962891210000000 : Int) * (1245467283951403778683383038201504401 : Int) = (608342111664662295264100000000000000 : Int) * 1116005055522332201 * 1116005055522332201 := rfl
  have hBridge14 : (q11EdgeS004G013082Y * q11EdgeS004G013082Y) = N3.frac (608342111664662295264100000000000000) (1245467283951403778683383038201504401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS004G013082Y ^ 2) = (q11EdgeS004G013082Y * q11EdgeS004G013082Y) := pow_two q11EdgeS004G013082Y
  have hBridge16 : (q11EdgeS004G013082Y ^ 2) = N3.frac (608342111664662295264100000000000000) (1245467283951403778683383038201504401) := hBridge15.trans hBridge14
  have hInt17 : (31136682098785094467084575955037610025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1245467283951403778683383038201504401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (31136682098785094467084575955037610025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((60215446543111536430252669654307315861363401 : Int) * 1245467283951403778683383038201504401 + (608342111664662295264100000000000000 : Int) * 31136682098785094467084575955037610025000000) * (31136682098785094467084575955037610025000000 : Int) = (75423999334728093811855169654307315861363401 : Int) * 31136682098785094467084575955037610025000000 * 1245467283951403778683383038201504401 := rfl
  have hBridge21 : ((q11EdgeS004G013082P04U ^ 2) + (q11EdgeS004G013082Y ^ 2)) = N3.frac (75423999334728093811855169654307315861363401) (31136682098785094467084575955037610025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS004G013082P04LogArgument = N3.frac (75423999334728093811855169654307315861363401) (31136682098785094467084575955037610025000000) := rfl
  have hInt23 : (31136682098785094467084575955037610025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (31136682098785094467084575955037610025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (75423999334728093811855169654307315861363401 : Int) * 31136682098785094467084575955037610025000000 = (75423999334728093811855169654307315861363401 : Int) * 31136682098785094467084575955037610025000000 := rfl
  have hBridge26 : ((q11EdgeS004G013082P04U ^ 2) + (q11EdgeS004G013082Y ^ 2)) = q11EdgeS004G013082P04LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS004G013082P04AtanArgument_exact : q11EdgeS004G013082P04U / q11EdgeS004G013082Y = q11EdgeS004G013082P04AtanArgument := by
  have hBridge1 : q11EdgeS004G013082P04U = N3.frac (7759861245093982763299) (5580025277611661005000) := rfl
  have hBridge2 : q11EdgeS004G013082Y = N3.frac (779962891210000000) (1116005055522332201) := rfl
  have hInt3 : (5580025277611661005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1116005055522332201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (3899814456050000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (779962891210000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (7759861245093982763299 : Int) * 1116005055522332201 * (3899814456050000000000 : Int) = (7759861245093982763299 : Int) * 5580025277611661005000 * (779962891210000000 : Int) := rfl
  have hBridge8 : (q11EdgeS004G013082P04U / q11EdgeS004G013082Y) = N3.frac (7759861245093982763299) (3899814456050000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS004G013082P04AtanArgument = N3.frac (7759861245093982763299) (3899814456050000000000) := rfl
  have hInt10 : (3899814456050000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (3899814456050000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (7759861245093982763299 : Int) * 3899814456050000000000 = (7759861245093982763299 : Int) * 3899814456050000000000 := rfl
  have hBridge13 : (q11EdgeS004G013082P04U / q11EdgeS004G013082Y) = q11EdgeS004G013082P04AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS004G013082P04LogK : Int := 1
def q11EdgeS004G013082P04LogDown : Rat := ((1331702010169 : Rat) / 1099511627776)
def q11EdgeS004G013082P04LogUp : Rat := ((665851005085 : Rat) / 549755813888)
def q11EdgeS004G013082P04LogY : Rat := ((232190382393 : Rat) / 2431213637945)
theorem q11EdgeS004G013082P04LogK_exact : logRed q11EdgeS004G013082P04LogArgument = q11EdgeS004G013082P04LogK := by
  have hBridge1 : q11EdgeS004G013082P04LogArgument = N3.frac (75423999334728093811855169654307315861363401) (31136682098785094467084575955037610025000000) := rfl
  have hInt2 : (31136682098785094467084575955037610025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (-8600498077861244766849437710792622030803399 : Int) * 75423999334728093811855169654307315861363401 + (20833432388361232205497755553887729279976701 : Int) * 31136682098785094467084575955037610025000000 = 1 := rfl
  have hBridge4 : q11EdgeS004G013082P04LogArgument.num = (75423999334728093811855169654307315861363401 : Int) ∧ q11EdgeS004G013082P04LogArgument.den = (31136682098785094467084575955037610025000000 : Nat) := N3.canonical hInt2 (-8600498077861244766849437710792622030803399) (20833432388361232205497755553887729279976701) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 145 ≤ 75423999334728093811855169654307315861363401 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (75423999334728093811855169654307315861363401 : Nat) < 2 ^ (145 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 75423999334728093811855169654307315861363401 = 145 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 144 ≤ 31136682098785094467084575955037610025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (31136682098785094467084575955037610025000000 : Nat) < 2 ^ (144 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 31136682098785094467084575955037610025000000 = 144 := N3.log2 hInt8 hInt9
  have hBridge11 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt12 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt13 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge14 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (1 : Int) = (2 : Rat) := hBridge14
  have hBridge16 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge15.trans hBridge11
  have hInt17 : (31136682098785094467084575955037610025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (62273364197570188934169151910075220050000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (75423999334728093811855169654307315861363401 : Int) * 1 * (62273364197570188934169151910075220050000000 : Int) = (75423999334728093811855169654307315861363401 : Int) * 31136682098785094467084575955037610025000000 * (2 : Int) := rfl
  have hBridge22 : (q11EdgeS004G013082P04LogArgument / pow2z (1 : Int)) = N3.frac (75423999334728093811855169654307315861363401) (62273364197570188934169151910075220050000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (62273364197570188934169151910075220050000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 62273364197570188934169151910075220049999999 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (75423999334728093811855169654307315861363401 : Int) * 3 ≤ (4 : Int) * 62273364197570188934169151910075220050000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 22821458786096474301111098677378932615909797 rfl
  have hBridge42 : (q11EdgeS004G013082P04LogArgument / pow2z (1 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (62273364197570188934169151910075220050000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 62273364197570188934169151910075220049999999 rfl
  have hInt45 : (2 : Int) * 62273364197570188934169151910075220050000000 ≤ (75423999334728093811855169654307315861363401 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 101725269609043903567227205142771507484090203 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS004G013082P04LogArgument / pow2z (1 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (145 : Int) - 144 = 1 := rfl
  have he : (Nat.log2 q11EdgeS004G013082P04LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS004G013082P04LogArgument.den : Int) = 1 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 75423999334728093811855169654307315861363401 : Int) - (Nat.log2 31136682098785094467084575955037610025000000 : Int)) = 1
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS004G013082P04LogArgument (1) he hBridge42 hBridge46
theorem q11EdgeS004G013082P04LogDown_exact : rdn (q11EdgeS004G013082P04LogArgument / pow2z q11EdgeS004G013082P04LogK) = q11EdgeS004G013082P04LogDown := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt3 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS004G013082P04LogK = pow2z (1 : Int) := by simp only [q11EdgeS004G013082P04LogK]
  have hBridge8 : pow2z q11EdgeS004G013082P04LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G013082P04LogArgument = N3.frac (75423999334728093811855169654307315861363401) (31136682098785094467084575955037610025000000) := rfl
  have hInt10 : (31136682098785094467084575955037610025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (62273364197570188934169151910075220050000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (75423999334728093811855169654307315861363401 : Int) * 1 * (62273364197570188934169151910075220050000000 : Int) = (75423999334728093811855169654307315861363401 : Int) * 31136682098785094467084575955037610025000000 * (2 : Int) := rfl
  have hBridge15 : (q11EdgeS004G013082P04LogArgument / pow2z q11EdgeS004G013082P04LogK) = N3.frac (75423999334728093811855169654307315861363401) (62273364197570188934169151910075220050000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (62273364197570188934169151910075220050000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (1331702010169 : Int) * 62273364197570188934169151910075220050000000 ≤ (75423999334728093811855169654307315861363401 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 12371244328331064450979607893043891731426176 rfl
  have hInt18 : (75423999334728093811855169654307315861363401 : Int) * 1099511627776 < ((1331702010169 : Int)+1) * 62273364197570188934169151910075220050000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 49902119869239124483189544017031328318573823 rfl
  have hBridge19 : (rdn (q11EdgeS004G013082P04LogArgument / pow2z q11EdgeS004G013082P04LogK)) = N3.frac (1331702010169) 1099511627776 := root129_rdn_cert (1331702010169 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS004G013082P04LogDown = N3.frac (1331702010169) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1331702010169 : Int) * 1099511627776 = (1331702010169 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS004G013082P04LogArgument / pow2z q11EdgeS004G013082P04LogK)) = q11EdgeS004G013082P04LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS004G013082P04LogUp_exact : rup (q11EdgeS004G013082P04LogArgument / pow2z q11EdgeS004G013082P04LogK) = q11EdgeS004G013082P04LogUp := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt3 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS004G013082P04LogK = pow2z (1 : Int) := by simp only [q11EdgeS004G013082P04LogK]
  have hBridge8 : pow2z q11EdgeS004G013082P04LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G013082P04LogArgument = N3.frac (75423999334728093811855169654307315861363401) (31136682098785094467084575955037610025000000) := rfl
  have hInt10 : (31136682098785094467084575955037610025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (62273364197570188934169151910075220050000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (75423999334728093811855169654307315861363401 : Int) * 1 * (62273364197570188934169151910075220050000000 : Int) = (75423999334728093811855169654307315861363401 : Int) * 31136682098785094467084575955037610025000000 * (2 : Int) := rfl
  have hBridge15 : (q11EdgeS004G013082P04LogArgument / pow2z q11EdgeS004G013082P04LogK) = N3.frac (75423999334728093811855169654307315861363401) (62273364197570188934169151910075220050000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (62273364197570188934169151910075220050000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((1331702010170 : Int)-1) * 62273364197570188934169151910075220050000000 < (75423999334728093811855169654307315861363401 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 12371244328331064450979607893043891731426175 rfl
  have hInt18 : (75423999334728093811855169654307315861363401 : Int) * 1099511627776 ≤ (1331702010170 : Int) * 62273364197570188934169151910075220050000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 49902119869239124483189544017031328318573824 rfl
  have hBridge19 : (rup (q11EdgeS004G013082P04LogArgument / pow2z q11EdgeS004G013082P04LogK)) = N3.frac (1331702010170) 1099511627776 := root129_rup_cert (1331702010170 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS004G013082P04LogUp = N3.frac (665851005085) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1331702010170 : Int) * 549755813888 = (665851005085 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS004G013082P04LogArgument / pow2z q11EdgeS004G013082P04LogK)) = q11EdgeS004G013082P04LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS004G013082P04LogY_exact : logCoordinate q11EdgeS004G013082P04LogDown = q11EdgeS004G013082P04LogY := by
  have hBridge1 : q11EdgeS004G013082P04LogDown = N3.frac (1331702010169) (1099511627776) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((1331702010169 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (232190382393 : Int) * 1099511627776 * 1 := rfl
  have hBridge7 : (q11EdgeS004G013082P04LogDown - (1 : Rat)) = N3.frac (232190382393) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((1331702010169 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (2431213637945 : Int) * 1099511627776 * 1 := rfl
  have hBridge13 : (q11EdgeS004G013082P04LogDown + (1 : Rat)) = N3.frac (2431213637945) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (2431213637945 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2431213637945 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (232190382393 : Int) * 1099511627776 * (2431213637945 : Int) = (232190382393 : Int) * 1099511627776 * (2431213637945 : Int) := rfl
  have hBridge19 : ((q11EdgeS004G013082P04LogDown - (1 : Rat)) / (q11EdgeS004G013082P04LogDown + (1 : Rat))) = N3.frac (232190382393) (2431213637945) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS004G013082P04LogDown = ((q11EdgeS004G013082P04LogDown - (1 : Rat)) / (q11EdgeS004G013082P04LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS004G013082P04LogDown = N3.frac (232190382393) (2431213637945) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS004G013082P04LogY = N3.frac (232190382393) (2431213637945) := rfl
  have hInt23 : (2431213637945 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (2431213637945 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (232190382393 : Int) * 2431213637945 = (232190382393 : Int) * 2431213637945 := rfl
  have hBridge26 : logCoordinate q11EdgeS004G013082P04LogDown = q11EdgeS004G013082P04LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS004G013082P04LogH0 : Rat := ((557246828193564937933475676590978964681162282862269935273348930860293854650846662448910895729509116682507119846210829037711068 : Rat) / 555548472471605375089469175865020691244430203392145614622574001083044515220799146865958363116778669964919511741347287861328125)
def q11EdgeS004G013082P04LogH1 : Rat := ((94506452201807426447756916990736399272799783784752896426837578380264957387887810594147317349908456621 : Rat) / 281966144509621747991077392119890988892897256307685627961021596029891787191227801294483556390902734375)
def q11EdgeS004G013082P04LogH2 : Rat := ((3201104124878424710457939096953052170796585384165380596524118063866530860768 : Rat) / 15901184062883103334680343525137293100522071204473043220068709900473421828125)
def q11EdgeS004G013082P04LogH3 : Rat := ((387059794979273240249844805244030943617321286850007 : Rat) / 2690191636745164083275190552275185002490004051598125)
def q11EdgeS004G013082P04LogH4 : Rat := ((65504008649709645061711316 : Rat) / 585169175579646392838479475)
def q11EdgeS004G013082P04LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS004G013082P04LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS004G013082P04LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS004G013082P04LogP1 : Rat := ((53912373675807564406449 : Rat) / 5910799753329761543823025)
def q11EdgeS004G013082P04LogP2 : Rat := ((2906544035359908433719868295930713325672789601 : Rat) / 34937553723963169912664812367210194837532520150625)
def q11EdgeS004G013082P04LogP3 : Rat := ((156698688139513018101222815564370073420515143337642274842721624536849 : Rat) / 206508883933546796554290175651133676630156768889260301559333894811343140625)
def q11EdgeS004G013082P04LogP4 : Rat := ((8447998229486260647478886193708748010286334935909573877707139316516104708596912497213739201 : Rat) / 1220632660214812761866135896622904713822066044622015705458967948181349728100553252357071672687890625)
def q11EdgeS004G013082P04LogP5 : Rat := ((455451637360623989981206434118006250004251658735869916724019474531787417480495811142612103896714337339143448507249 : Rat) / 7214915226903965910252846439805463522654937706391501488604857156922656041828560348908550170347774934609344308329185556640625)
def q11EdgeS004G013082P04LogP6 : Rat := ((24554478864644357810227615008917665092848133304614752871129926253899776762363496972573415627617201303532700034185522771277898533758848801 : Rat) / 42645919143479102240819047419956077863177470911351072850506344596510717698164632928262179757430388758815758102168084777772329340219379339238525390625)
theorem q11EdgeS004G013082P04LogH6_exact : hsum (q11EdgeS004G013082P04LogY ^ 2) 6 0 = q11EdgeS004G013082P04LogH6 := by
  have hBridge1 : q11EdgeS004G013082P04LogY = N3.frac (232190382393) (2431213637945) := rfl
  have hInt2 : (2431213637945 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2431213637945 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5910799753329761543823025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (232190382393 : Int) * (232190382393 : Int) * (5910799753329761543823025 : Int) = (53912373675807564406449 : Int) * 2431213637945 * 2431213637945 := rfl
  have hBridge6 : (q11EdgeS004G013082P04LogY * q11EdgeS004G013082P04LogY) = N3.frac (53912373675807564406449) (5910799753329761543823025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G013082P04LogY ^ 2) = (q11EdgeS004G013082P04LogY * q11EdgeS004G013082P04LogY) := pow_two q11EdgeS004G013082P04LogY
  have hBridge8 : (q11EdgeS004G013082P04LogY ^ 2) = N3.frac (53912373675807564406449) (5910799753329761543823025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G013082P04LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS004G013082P04LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS004G013082P04LogH5_exact : hsum (q11EdgeS004G013082P04LogY ^ 2) 5 1 = q11EdgeS004G013082P04LogH5 := by
  have hBridge1 : q11EdgeS004G013082P04LogY = N3.frac (232190382393) (2431213637945) := rfl
  have hInt2 : (2431213637945 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2431213637945 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5910799753329761543823025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (232190382393 : Int) * (232190382393 : Int) * (5910799753329761543823025 : Int) = (53912373675807564406449 : Int) * 2431213637945 * 2431213637945 := rfl
  have hBridge6 : (q11EdgeS004G013082P04LogY * q11EdgeS004G013082P04LogY) = N3.frac (53912373675807564406449) (5910799753329761543823025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G013082P04LogY ^ 2) = (q11EdgeS004G013082P04LogY * q11EdgeS004G013082P04LogY) := pow_two q11EdgeS004G013082P04LogY
  have hBridge8 : (q11EdgeS004G013082P04LogY ^ 2) = N3.frac (53912373675807564406449) (5910799753329761543823025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G013082P04LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G013082P04LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (5910799753329761543823025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (53912373675807564406449 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 5910799753329761543823025 * 1 := rfl
  have hBridge23 : ((q11EdgeS004G013082P04LogY ^ 2) * q11EdgeS004G013082P04LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS004G013082P04LogY ^ 2) * q11EdgeS004G013082P04LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS004G013082P04LogY ^ 2) * q11EdgeS004G013082P04LogH6)) = q11EdgeS004G013082P04LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G013082P04LogY ^ 2) 5 0 q11EdgeS004G013082P04LogH6 q11EdgeS004G013082P04LogH5 q11EdgeS004G013082P04LogH6_exact hBridge32
theorem q11EdgeS004G013082P04LogH4_exact : hsum (q11EdgeS004G013082P04LogY ^ 2) 4 2 = q11EdgeS004G013082P04LogH4 := by
  have hBridge1 : q11EdgeS004G013082P04LogY = N3.frac (232190382393) (2431213637945) := rfl
  have hInt2 : (2431213637945 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2431213637945 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5910799753329761543823025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (232190382393 : Int) * (232190382393 : Int) * (5910799753329761543823025 : Int) = (53912373675807564406449 : Int) * 2431213637945 * 2431213637945 := rfl
  have hBridge6 : (q11EdgeS004G013082P04LogY * q11EdgeS004G013082P04LogY) = N3.frac (53912373675807564406449) (5910799753329761543823025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G013082P04LogY ^ 2) = (q11EdgeS004G013082P04LogY * q11EdgeS004G013082P04LogY) := pow_two q11EdgeS004G013082P04LogY
  have hBridge8 : (q11EdgeS004G013082P04LogY ^ 2) = N3.frac (53912373675807564406449) (5910799753329761543823025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G013082P04LogH4 = N3.frac (65504008649709645061711316) (585169175579646392838479475) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G013082P04LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (5910799753329761543823025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (65018797286627376982053275 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (53912373675807564406449 : Int) * (1 : Int) * (65018797286627376982053275 : Int) = (53912373675807564406449 : Int) * 5910799753329761543823025 * 11 := rfl
  have hBridge23 : ((q11EdgeS004G013082P04LogY ^ 2) * q11EdgeS004G013082P04LogH5) = N3.frac (53912373675807564406449) (65018797286627376982053275) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (65018797286627376982053275 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (585169175579646392838479475 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 65018797286627376982053275 + (53912373675807564406449 : Int) * 9) * (585169175579646392838479475 : Int) = (65504008649709645061711316 : Int) * 9 * 65018797286627376982053275 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS004G013082P04LogY ^ 2) * q11EdgeS004G013082P04LogH5)) = N3.frac (65504008649709645061711316) (585169175579646392838479475) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (585169175579646392838479475 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (585169175579646392838479475 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (65504008649709645061711316 : Int) * 585169175579646392838479475 = (65504008649709645061711316 : Int) * 585169175579646392838479475 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS004G013082P04LogY ^ 2) * q11EdgeS004G013082P04LogH5)) = q11EdgeS004G013082P04LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G013082P04LogY ^ 2) 4 1 q11EdgeS004G013082P04LogH5 q11EdgeS004G013082P04LogH4 q11EdgeS004G013082P04LogH5_exact hBridge32
theorem q11EdgeS004G013082P04LogH3_exact : hsum (q11EdgeS004G013082P04LogY ^ 2) 3 3 = q11EdgeS004G013082P04LogH3 := by
  have hBridge1 : q11EdgeS004G013082P04LogY = N3.frac (232190382393) (2431213637945) := rfl
  have hInt2 : (2431213637945 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2431213637945 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5910799753329761543823025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (232190382393 : Int) * (232190382393 : Int) * (5910799753329761543823025 : Int) = (53912373675807564406449 : Int) * 2431213637945 * 2431213637945 := rfl
  have hBridge6 : (q11EdgeS004G013082P04LogY * q11EdgeS004G013082P04LogY) = N3.frac (53912373675807564406449) (5910799753329761543823025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G013082P04LogY ^ 2) = (q11EdgeS004G013082P04LogY * q11EdgeS004G013082P04LogY) := pow_two q11EdgeS004G013082P04LogY
  have hBridge8 : (q11EdgeS004G013082P04LogY ^ 2) = N3.frac (53912373675807564406449) (5910799753329761543823025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G013082P04LogH3 = N3.frac (387059794979273240249844805244030943617321286850007) (2690191636745164083275190552275185002490004051598125) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G013082P04LogH4 = N3.frac (65504008649709645061711316) (585169175579646392838479475) := rfl
  have hInt19 : (5910799753329761543823025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (585169175579646392838479475 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (384313090963594869039312936039312143212857721656875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (53912373675807564406449 : Int) * (65504008649709645061711316 : Int) * (384313090963594869039312936039312143212857721656875 : Int) = (392386287954053030075981314959828629209080741876 : Int) * 5910799753329761543823025 * 585169175579646392838479475 := rfl
  have hBridge23 : ((q11EdgeS004G013082P04LogY ^ 2) * q11EdgeS004G013082P04LogH4) = N3.frac (392386287954053030075981314959828629209080741876) (384313090963594869039312936039312143212857721656875) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (384313090963594869039312936039312143212857721656875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2690191636745164083275190552275185002490004051598125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 384313090963594869039312936039312143212857721656875 + (392386287954053030075981314959828629209080741876 : Int) * 7) * (2690191636745164083275190552275185002490004051598125 : Int) = (387059794979273240249844805244030943617321286850007 : Int) * 7 * 384313090963594869039312936039312143212857721656875 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS004G013082P04LogY ^ 2) * q11EdgeS004G013082P04LogH4)) = N3.frac (387059794979273240249844805244030943617321286850007) (2690191636745164083275190552275185002490004051598125) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (2690191636745164083275190552275185002490004051598125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (2690191636745164083275190552275185002490004051598125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (387059794979273240249844805244030943617321286850007 : Int) * 2690191636745164083275190552275185002490004051598125 = (387059794979273240249844805244030943617321286850007 : Int) * 2690191636745164083275190552275185002490004051598125 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS004G013082P04LogY ^ 2) * q11EdgeS004G013082P04LogH4)) = q11EdgeS004G013082P04LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G013082P04LogY ^ 2) 3 2 q11EdgeS004G013082P04LogH4 q11EdgeS004G013082P04LogH3 q11EdgeS004G013082P04LogH4_exact hBridge32
theorem q11EdgeS004G013082P04LogH2_exact : hsum (q11EdgeS004G013082P04LogY ^ 2) 2 4 = q11EdgeS004G013082P04LogH2 := by
  have hBridge1 : q11EdgeS004G013082P04LogY = N3.frac (232190382393) (2431213637945) := rfl
  have hInt2 : (2431213637945 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2431213637945 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5910799753329761543823025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (232190382393 : Int) * (232190382393 : Int) * (5910799753329761543823025 : Int) = (53912373675807564406449 : Int) * 2431213637945 * 2431213637945 := rfl
  have hBridge6 : (q11EdgeS004G013082P04LogY * q11EdgeS004G013082P04LogY) = N3.frac (53912373675807564406449) (5910799753329761543823025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G013082P04LogY ^ 2) = (q11EdgeS004G013082P04LogY * q11EdgeS004G013082P04LogY) := pow_two q11EdgeS004G013082P04LogY
  have hBridge8 : (q11EdgeS004G013082P04LogY ^ 2) = N3.frac (53912373675807564406449) (5910799753329761543823025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G013082P04LogH2 = N3.frac (3201104124878424710457939096953052170796585384165380596524118063866530860768) (15901184062883103334680343525137293100522071204473043220068709900473421828125) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G013082P04LogH3 = N3.frac (387059794979273240249844805244030943617321286850007) (2690191636745164083275190552275185002490004051598125) := rfl
  have hInt19 : (5910799753329761543823025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (2690191636745164083275190552275185002490004051598125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (15901184062883103334680343525137293100522071204473043220068709900473421828125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (53912373675807564406449 : Int) * (387059794979273240249844805244030943617321286850007 : Int) * (15901184062883103334680343525137293100522071204473043220068709900473421828125 : Int) = (20867312301804043521870391925593550692171143270771952510376083771846495143 : Int) * 5910799753329761543823025 * 2690191636745164083275190552275185002490004051598125 := rfl
  have hBridge23 : ((q11EdgeS004G013082P04LogY ^ 2) * q11EdgeS004G013082P04LogH3) = N3.frac (20867312301804043521870391925593550692171143270771952510376083771846495143) (15901184062883103334680343525137293100522071204473043220068709900473421828125) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (15901184062883103334680343525137293100522071204473043220068709900473421828125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (15901184062883103334680343525137293100522071204473043220068709900473421828125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 15901184062883103334680343525137293100522071204473043220068709900473421828125 + (20867312301804043521870391925593550692171143270771952510376083771846495143 : Int) * 5) * (15901184062883103334680343525137293100522071204473043220068709900473421828125 : Int) = (3201104124878424710457939096953052170796585384165380596524118063866530860768 : Int) * 5 * 15901184062883103334680343525137293100522071204473043220068709900473421828125 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS004G013082P04LogY ^ 2) * q11EdgeS004G013082P04LogH3)) = N3.frac (3201104124878424710457939096953052170796585384165380596524118063866530860768) (15901184062883103334680343525137293100522071204473043220068709900473421828125) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (15901184062883103334680343525137293100522071204473043220068709900473421828125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (15901184062883103334680343525137293100522071204473043220068709900473421828125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (3201104124878424710457939096953052170796585384165380596524118063866530860768 : Int) * 15901184062883103334680343525137293100522071204473043220068709900473421828125 = (3201104124878424710457939096953052170796585384165380596524118063866530860768 : Int) * 15901184062883103334680343525137293100522071204473043220068709900473421828125 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS004G013082P04LogY ^ 2) * q11EdgeS004G013082P04LogH3)) = q11EdgeS004G013082P04LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G013082P04LogY ^ 2) 2 3 q11EdgeS004G013082P04LogH3 q11EdgeS004G013082P04LogH2 q11EdgeS004G013082P04LogH3_exact hBridge32
theorem q11EdgeS004G013082P04LogH1_exact : hsum (q11EdgeS004G013082P04LogY ^ 2) 1 5 = q11EdgeS004G013082P04LogH1 := by
  have hBridge1 : q11EdgeS004G013082P04LogY = N3.frac (232190382393) (2431213637945) := rfl
  have hInt2 : (2431213637945 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2431213637945 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5910799753329761543823025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (232190382393 : Int) * (232190382393 : Int) * (5910799753329761543823025 : Int) = (53912373675807564406449 : Int) * 2431213637945 * 2431213637945 := rfl
  have hBridge6 : (q11EdgeS004G013082P04LogY * q11EdgeS004G013082P04LogY) = N3.frac (53912373675807564406449) (5910799753329761543823025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G013082P04LogY ^ 2) = (q11EdgeS004G013082P04LogY * q11EdgeS004G013082P04LogY) := pow_two q11EdgeS004G013082P04LogY
  have hBridge8 : (q11EdgeS004G013082P04LogY ^ 2) = N3.frac (53912373675807564406449) (5910799753329761543823025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G013082P04LogH1 = N3.frac (94506452201807426447756916990736399272799783784752896426837578380264957387887810594147317349908456621) (281966144509621747991077392119890988892897256307685627961021596029891787191227801294483556390902734375) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G013082P04LogH2 = N3.frac (3201104124878424710457939096953052170796585384165380596524118063866530860768) (15901184062883103334680343525137293100522071204473043220068709900473421828125) := rfl
  have hInt19 : (5910799753329761543823025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (15901184062883103334680343525137293100522071204473043220068709900473421828125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (93988714836540582663692464039963662964299085435895209320340532009963929063742600431494518796967578125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (53912373675807564406449 : Int) * (3201104124878424710457939096953052170796585384165380596524118063866530860768 : Int) * (93988714836540582663692464039963662964299085435895209320340532009963929063742600431494518796967578125 : Int) = (172579121755614594688150983590912102833566116285895702165682123433676108048403387550932850980292832 : Int) * 5910799753329761543823025 * 15901184062883103334680343525137293100522071204473043220068709900473421828125 := rfl
  have hBridge23 : ((q11EdgeS004G013082P04LogY ^ 2) * q11EdgeS004G013082P04LogH2) = N3.frac (172579121755614594688150983590912102833566116285895702165682123433676108048403387550932850980292832) (93988714836540582663692464039963662964299085435895209320340532009963929063742600431494518796967578125) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (93988714836540582663692464039963662964299085435895209320340532009963929063742600431494518796967578125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (281966144509621747991077392119890988892897256307685627961021596029891787191227801294483556390902734375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 93988714836540582663692464039963662964299085435895209320340532009963929063742600431494518796967578125 + (172579121755614594688150983590912102833566116285895702165682123433676108048403387550932850980292832 : Int) * 3) * (281966144509621747991077392119890988892897256307685627961021596029891787191227801294483556390902734375 : Int) = (94506452201807426447756916990736399272799783784752896426837578380264957387887810594147317349908456621 : Int) * 3 * 93988714836540582663692464039963662964299085435895209320340532009963929063742600431494518796967578125 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS004G013082P04LogY ^ 2) * q11EdgeS004G013082P04LogH2)) = N3.frac (94506452201807426447756916990736399272799783784752896426837578380264957387887810594147317349908456621) (281966144509621747991077392119890988892897256307685627961021596029891787191227801294483556390902734375) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (281966144509621747991077392119890988892897256307685627961021596029891787191227801294483556390902734375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (281966144509621747991077392119890988892897256307685627961021596029891787191227801294483556390902734375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (94506452201807426447756916990736399272799783784752896426837578380264957387887810594147317349908456621 : Int) * 281966144509621747991077392119890988892897256307685627961021596029891787191227801294483556390902734375 = (94506452201807426447756916990736399272799783784752896426837578380264957387887810594147317349908456621 : Int) * 281966144509621747991077392119890988892897256307685627961021596029891787191227801294483556390902734375 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS004G013082P04LogY ^ 2) * q11EdgeS004G013082P04LogH2)) = q11EdgeS004G013082P04LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G013082P04LogY ^ 2) 1 4 q11EdgeS004G013082P04LogH2 q11EdgeS004G013082P04LogH1 q11EdgeS004G013082P04LogH2_exact hBridge32
theorem q11EdgeS004G013082P04LogH0_exact : hsum (q11EdgeS004G013082P04LogY ^ 2) 0 6 = q11EdgeS004G013082P04LogH0 := by
  have hBridge1 : q11EdgeS004G013082P04LogY = N3.frac (232190382393) (2431213637945) := rfl
  have hInt2 : (2431213637945 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2431213637945 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5910799753329761543823025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (232190382393 : Int) * (232190382393 : Int) * (5910799753329761543823025 : Int) = (53912373675807564406449 : Int) * 2431213637945 * 2431213637945 := rfl
  have hBridge6 : (q11EdgeS004G013082P04LogY * q11EdgeS004G013082P04LogY) = N3.frac (53912373675807564406449) (5910799753329761543823025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G013082P04LogY ^ 2) = (q11EdgeS004G013082P04LogY * q11EdgeS004G013082P04LogY) := pow_two q11EdgeS004G013082P04LogY
  have hBridge8 : (q11EdgeS004G013082P04LogY ^ 2) = N3.frac (53912373675807564406449) (5910799753329761543823025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G013082P04LogH0 = N3.frac (557246828193564937933475676590978964681162282862269935273348930860293854650846662448910895729509116682507119846210829037711068) (555548472471605375089469175865020691244430203392145614622574001083044515220799146865958363116778669964919511741347287861328125) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G013082P04LogH1 = N3.frac (94506452201807426447756916990736399272799783784752896426837578380264957387887810594147317349908456621) (281966144509621747991077392119890988892897256307685627961021596029891787191227801294483556390902734375) := rfl
  have hInt19 : (5910799753329761543823025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (281966144509621747991077392119890988892897256307685627961021596029891787191227801294483556390902734375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (555548472471605375089469175865020691244430203392145614622574001083044515220799146865958363116778669964919511741347287861328125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (53912373675807564406449 : Int) * (94506452201807426447756916990736399272799783784752896426837578380264957387887810594147317349908456621 : Int) * (555548472471605375089469175865020691244430203392145614622574001083044515220799146865958363116778669964919511741347287861328125 : Int) = (1698355721959562844006500725958273436732079470124320650774929777249339430047515582952532612730446717587608104863541176382943 : Int) * 5910799753329761543823025 * 281966144509621747991077392119890988892897256307685627961021596029891787191227801294483556390902734375 := rfl
  have hBridge23 : ((q11EdgeS004G013082P04LogY ^ 2) * q11EdgeS004G013082P04LogH1) = N3.frac (1698355721959562844006500725958273436732079470124320650774929777249339430047515582952532612730446717587608104863541176382943) (555548472471605375089469175865020691244430203392145614622574001083044515220799146865958363116778669964919511741347287861328125) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (555548472471605375089469175865020691244430203392145614622574001083044515220799146865958363116778669964919511741347287861328125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (555548472471605375089469175865020691244430203392145614622574001083044515220799146865958363116778669964919511741347287861328125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 555548472471605375089469175865020691244430203392145614622574001083044515220799146865958363116778669964919511741347287861328125 + (1698355721959562844006500725958273436732079470124320650774929777249339430047515582952532612730446717587608104863541176382943 : Int) * 1) * (555548472471605375089469175865020691244430203392145614622574001083044515220799146865958363116778669964919511741347287861328125 : Int) = (557246828193564937933475676590978964681162282862269935273348930860293854650846662448910895729509116682507119846210829037711068 : Int) * 1 * 555548472471605375089469175865020691244430203392145614622574001083044515220799146865958363116778669964919511741347287861328125 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS004G013082P04LogY ^ 2) * q11EdgeS004G013082P04LogH1)) = N3.frac (557246828193564937933475676590978964681162282862269935273348930860293854650846662448910895729509116682507119846210829037711068) (555548472471605375089469175865020691244430203392145614622574001083044515220799146865958363116778669964919511741347287861328125) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (555548472471605375089469175865020691244430203392145614622574001083044515220799146865958363116778669964919511741347287861328125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (555548472471605375089469175865020691244430203392145614622574001083044515220799146865958363116778669964919511741347287861328125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (557246828193564937933475676590978964681162282862269935273348930860293854650846662448910895729509116682507119846210829037711068 : Int) * 555548472471605375089469175865020691244430203392145614622574001083044515220799146865958363116778669964919511741347287861328125 = (557246828193564937933475676590978964681162282862269935273348930860293854650846662448910895729509116682507119846210829037711068 : Int) * 555548472471605375089469175865020691244430203392145614622574001083044515220799146865958363116778669964919511741347287861328125 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS004G013082P04LogY ^ 2) * q11EdgeS004G013082P04LogH1)) = q11EdgeS004G013082P04LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G013082P04LogY ^ 2) 0 5 q11EdgeS004G013082P04LogH1 q11EdgeS004G013082P04LogH0 q11EdgeS004G013082P04LogH1_exact hBridge32
theorem q11EdgeS004G013082P04LogP0_exact : (q11EdgeS004G013082P04LogY ^ 2) ^ (0 : Nat) = q11EdgeS004G013082P04LogP0 := by
  have hBridge1 : q11EdgeS004G013082P04LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS004G013082P04LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS004G013082P04LogP1_exact : (q11EdgeS004G013082P04LogY ^ 2) ^ (1 : Nat) = q11EdgeS004G013082P04LogP1 := by
  have hBridge1 : q11EdgeS004G013082P04LogP1 = N3.frac (53912373675807564406449) (5910799753329761543823025) := rfl
  have hBridge2 : q11EdgeS004G013082P04LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS004G013082P04LogY = N3.frac (232190382393) (2431213637945) := rfl
  have hInt4 : (2431213637945 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2431213637945 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5910799753329761543823025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (232190382393 : Int) * (232190382393 : Int) * (5910799753329761543823025 : Int) = (53912373675807564406449 : Int) * 2431213637945 * 2431213637945 := rfl
  have hBridge8 : (q11EdgeS004G013082P04LogY * q11EdgeS004G013082P04LogY) = N3.frac (53912373675807564406449) (5910799753329761543823025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G013082P04LogY ^ 2) = (q11EdgeS004G013082P04LogY * q11EdgeS004G013082P04LogY) := pow_two q11EdgeS004G013082P04LogY
  have hBridge10 : (q11EdgeS004G013082P04LogY ^ 2) = N3.frac (53912373675807564406449) (5910799753329761543823025) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5910799753329761543823025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (5910799753329761543823025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (53912373675807564406449 : Int) * (5910799753329761543823025 : Int) = (53912373675807564406449 : Int) * 1 * 5910799753329761543823025 := rfl
  have hBridge15 : (q11EdgeS004G013082P04LogP0 * (q11EdgeS004G013082P04LogY ^ 2)) = N3.frac (53912373675807564406449) (5910799753329761543823025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (5910799753329761543823025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (5910799753329761543823025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (53912373675807564406449 : Int) * 5910799753329761543823025 = (53912373675807564406449 : Int) * 5910799753329761543823025 := rfl
  have hBridge19 : (q11EdgeS004G013082P04LogP0 * (q11EdgeS004G013082P04LogY ^ 2)) = q11EdgeS004G013082P04LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G013082P04LogY ^ 2) 0 q11EdgeS004G013082P04LogP0 q11EdgeS004G013082P04LogP1 q11EdgeS004G013082P04LogP0_exact hBridge19
theorem q11EdgeS004G013082P04LogP2_exact : (q11EdgeS004G013082P04LogY ^ 2) ^ (2 : Nat) = q11EdgeS004G013082P04LogP2 := by
  have hBridge1 : q11EdgeS004G013082P04LogP2 = N3.frac (2906544035359908433719868295930713325672789601) (34937553723963169912664812367210194837532520150625) := rfl
  have hBridge2 : q11EdgeS004G013082P04LogP1 = N3.frac (53912373675807564406449) (5910799753329761543823025) := rfl
  have hBridge3 : q11EdgeS004G013082P04LogY = N3.frac (232190382393) (2431213637945) := rfl
  have hInt4 : (2431213637945 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2431213637945 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5910799753329761543823025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (232190382393 : Int) * (232190382393 : Int) * (5910799753329761543823025 : Int) = (53912373675807564406449 : Int) * 2431213637945 * 2431213637945 := rfl
  have hBridge8 : (q11EdgeS004G013082P04LogY * q11EdgeS004G013082P04LogY) = N3.frac (53912373675807564406449) (5910799753329761543823025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G013082P04LogY ^ 2) = (q11EdgeS004G013082P04LogY * q11EdgeS004G013082P04LogY) := pow_two q11EdgeS004G013082P04LogY
  have hBridge10 : (q11EdgeS004G013082P04LogY ^ 2) = N3.frac (53912373675807564406449) (5910799753329761543823025) := hBridge9.trans hBridge8
  have hInt11 : (5910799753329761543823025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5910799753329761543823025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (34937553723963169912664812367210194837532520150625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (53912373675807564406449 : Int) * (53912373675807564406449 : Int) * (34937553723963169912664812367210194837532520150625 : Int) = (2906544035359908433719868295930713325672789601 : Int) * 5910799753329761543823025 * 5910799753329761543823025 := rfl
  have hBridge15 : (q11EdgeS004G013082P04LogP1 * (q11EdgeS004G013082P04LogY ^ 2)) = N3.frac (2906544035359908433719868295930713325672789601) (34937553723963169912664812367210194837532520150625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (34937553723963169912664812367210194837532520150625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (34937553723963169912664812367210194837532520150625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (2906544035359908433719868295930713325672789601 : Int) * 34937553723963169912664812367210194837532520150625 = (2906544035359908433719868295930713325672789601 : Int) * 34937553723963169912664812367210194837532520150625 := rfl
  have hBridge19 : (q11EdgeS004G013082P04LogP1 * (q11EdgeS004G013082P04LogY ^ 2)) = q11EdgeS004G013082P04LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G013082P04LogY ^ 2) 1 q11EdgeS004G013082P04LogP1 q11EdgeS004G013082P04LogP2 q11EdgeS004G013082P04LogP1_exact hBridge19
theorem q11EdgeS004G013082P04LogP3_exact : (q11EdgeS004G013082P04LogY ^ 2) ^ (3 : Nat) = q11EdgeS004G013082P04LogP3 := by
  have hBridge1 : q11EdgeS004G013082P04LogP3 = N3.frac (156698688139513018101222815564370073420515143337642274842721624536849) (206508883933546796554290175651133676630156768889260301559333894811343140625) := rfl
  have hBridge2 : q11EdgeS004G013082P04LogP2 = N3.frac (2906544035359908433719868295930713325672789601) (34937553723963169912664812367210194837532520150625) := rfl
  have hBridge3 : q11EdgeS004G013082P04LogY = N3.frac (232190382393) (2431213637945) := rfl
  have hInt4 : (2431213637945 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2431213637945 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5910799753329761543823025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (232190382393 : Int) * (232190382393 : Int) * (5910799753329761543823025 : Int) = (53912373675807564406449 : Int) * 2431213637945 * 2431213637945 := rfl
  have hBridge8 : (q11EdgeS004G013082P04LogY * q11EdgeS004G013082P04LogY) = N3.frac (53912373675807564406449) (5910799753329761543823025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G013082P04LogY ^ 2) = (q11EdgeS004G013082P04LogY * q11EdgeS004G013082P04LogY) := pow_two q11EdgeS004G013082P04LogY
  have hBridge10 : (q11EdgeS004G013082P04LogY ^ 2) = N3.frac (53912373675807564406449) (5910799753329761543823025) := hBridge9.trans hBridge8
  have hInt11 : (34937553723963169912664812367210194837532520150625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5910799753329761543823025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (206508883933546796554290175651133676630156768889260301559333894811343140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (2906544035359908433719868295930713325672789601 : Int) * (53912373675807564406449 : Int) * (206508883933546796554290175651133676630156768889260301559333894811343140625 : Int) = (156698688139513018101222815564370073420515143337642274842721624536849 : Int) * 34937553723963169912664812367210194837532520150625 * 5910799753329761543823025 := rfl
  have hBridge15 : (q11EdgeS004G013082P04LogP2 * (q11EdgeS004G013082P04LogY ^ 2)) = N3.frac (156698688139513018101222815564370073420515143337642274842721624536849) (206508883933546796554290175651133676630156768889260301559333894811343140625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (206508883933546796554290175651133676630156768889260301559333894811343140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (206508883933546796554290175651133676630156768889260301559333894811343140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (156698688139513018101222815564370073420515143337642274842721624536849 : Int) * 206508883933546796554290175651133676630156768889260301559333894811343140625 = (156698688139513018101222815564370073420515143337642274842721624536849 : Int) * 206508883933546796554290175651133676630156768889260301559333894811343140625 := rfl
  have hBridge19 : (q11EdgeS004G013082P04LogP2 * (q11EdgeS004G013082P04LogY ^ 2)) = q11EdgeS004G013082P04LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G013082P04LogY ^ 2) 2 q11EdgeS004G013082P04LogP2 q11EdgeS004G013082P04LogP3 q11EdgeS004G013082P04LogP2_exact hBridge19
theorem q11EdgeS004G013082P04LogP4_exact : (q11EdgeS004G013082P04LogY ^ 2) ^ (4 : Nat) = q11EdgeS004G013082P04LogP4 := by
  have hBridge1 : q11EdgeS004G013082P04LogP4 = N3.frac (8447998229486260647478886193708748010286334935909573877707139316516104708596912497213739201) (1220632660214812761866135896622904713822066044622015705458967948181349728100553252357071672687890625) := rfl
  have hBridge2 : q11EdgeS004G013082P04LogP3 = N3.frac (156698688139513018101222815564370073420515143337642274842721624536849) (206508883933546796554290175651133676630156768889260301559333894811343140625) := rfl
  have hBridge3 : q11EdgeS004G013082P04LogY = N3.frac (232190382393) (2431213637945) := rfl
  have hInt4 : (2431213637945 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2431213637945 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5910799753329761543823025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (232190382393 : Int) * (232190382393 : Int) * (5910799753329761543823025 : Int) = (53912373675807564406449 : Int) * 2431213637945 * 2431213637945 := rfl
  have hBridge8 : (q11EdgeS004G013082P04LogY * q11EdgeS004G013082P04LogY) = N3.frac (53912373675807564406449) (5910799753329761543823025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G013082P04LogY ^ 2) = (q11EdgeS004G013082P04LogY * q11EdgeS004G013082P04LogY) := pow_two q11EdgeS004G013082P04LogY
  have hBridge10 : (q11EdgeS004G013082P04LogY ^ 2) = N3.frac (53912373675807564406449) (5910799753329761543823025) := hBridge9.trans hBridge8
  have hInt11 : (206508883933546796554290175651133676630156768889260301559333894811343140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5910799753329761543823025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1220632660214812761866135896622904713822066044622015705458967948181349728100553252357071672687890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (156698688139513018101222815564370073420515143337642274842721624536849 : Int) * (53912373675807564406449 : Int) * (1220632660214812761866135896622904713822066044622015705458967948181349728100553252357071672687890625 : Int) = (8447998229486260647478886193708748010286334935909573877707139316516104708596912497213739201 : Int) * 206508883933546796554290175651133676630156768889260301559333894811343140625 * 5910799753329761543823025 := rfl
  have hBridge15 : (q11EdgeS004G013082P04LogP3 * (q11EdgeS004G013082P04LogY ^ 2)) = N3.frac (8447998229486260647478886193708748010286334935909573877707139316516104708596912497213739201) (1220632660214812761866135896622904713822066044622015705458967948181349728100553252357071672687890625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1220632660214812761866135896622904713822066044622015705458967948181349728100553252357071672687890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1220632660214812761866135896622904713822066044622015705458967948181349728100553252357071672687890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (8447998229486260647478886193708748010286334935909573877707139316516104708596912497213739201 : Int) * 1220632660214812761866135896622904713822066044622015705458967948181349728100553252357071672687890625 = (8447998229486260647478886193708748010286334935909573877707139316516104708596912497213739201 : Int) * 1220632660214812761866135896622904713822066044622015705458967948181349728100553252357071672687890625 := rfl
  have hBridge19 : (q11EdgeS004G013082P04LogP3 * (q11EdgeS004G013082P04LogY ^ 2)) = q11EdgeS004G013082P04LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G013082P04LogY ^ 2) 3 q11EdgeS004G013082P04LogP3 q11EdgeS004G013082P04LogP4 q11EdgeS004G013082P04LogP3_exact hBridge19
theorem q11EdgeS004G013082P04LogP5_exact : (q11EdgeS004G013082P04LogY ^ 2) ^ (5 : Nat) = q11EdgeS004G013082P04LogP5 := by
  have hBridge1 : q11EdgeS004G013082P04LogP5 = N3.frac (455451637360623989981206434118006250004251658735869916724019474531787417480495811142612103896714337339143448507249) (7214915226903965910252846439805463522654937706391501488604857156922656041828560348908550170347774934609344308329185556640625) := rfl
  have hBridge2 : q11EdgeS004G013082P04LogP4 = N3.frac (8447998229486260647478886193708748010286334935909573877707139316516104708596912497213739201) (1220632660214812761866135896622904713822066044622015705458967948181349728100553252357071672687890625) := rfl
  have hBridge3 : q11EdgeS004G013082P04LogY = N3.frac (232190382393) (2431213637945) := rfl
  have hInt4 : (2431213637945 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2431213637945 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5910799753329761543823025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (232190382393 : Int) * (232190382393 : Int) * (5910799753329761543823025 : Int) = (53912373675807564406449 : Int) * 2431213637945 * 2431213637945 := rfl
  have hBridge8 : (q11EdgeS004G013082P04LogY * q11EdgeS004G013082P04LogY) = N3.frac (53912373675807564406449) (5910799753329761543823025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G013082P04LogY ^ 2) = (q11EdgeS004G013082P04LogY * q11EdgeS004G013082P04LogY) := pow_two q11EdgeS004G013082P04LogY
  have hBridge10 : (q11EdgeS004G013082P04LogY ^ 2) = N3.frac (53912373675807564406449) (5910799753329761543823025) := hBridge9.trans hBridge8
  have hInt11 : (1220632660214812761866135896622904713822066044622015705458967948181349728100553252357071672687890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5910799753329761543823025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (7214915226903965910252846439805463522654937706391501488604857156922656041828560348908550170347774934609344308329185556640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (8447998229486260647478886193708748010286334935909573877707139316516104708596912497213739201 : Int) * (53912373675807564406449 : Int) * (7214915226903965910252846439805463522654937706391501488604857156922656041828560348908550170347774934609344308329185556640625 : Int) = (455451637360623989981206434118006250004251658735869916724019474531787417480495811142612103896714337339143448507249 : Int) * 1220632660214812761866135896622904713822066044622015705458967948181349728100553252357071672687890625 * 5910799753329761543823025 := rfl
  have hBridge15 : (q11EdgeS004G013082P04LogP4 * (q11EdgeS004G013082P04LogY ^ 2)) = N3.frac (455451637360623989981206434118006250004251658735869916724019474531787417480495811142612103896714337339143448507249) (7214915226903965910252846439805463522654937706391501488604857156922656041828560348908550170347774934609344308329185556640625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (7214915226903965910252846439805463522654937706391501488604857156922656041828560348908550170347774934609344308329185556640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (7214915226903965910252846439805463522654937706391501488604857156922656041828560348908550170347774934609344308329185556640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (455451637360623989981206434118006250004251658735869916724019474531787417480495811142612103896714337339143448507249 : Int) * 7214915226903965910252846439805463522654937706391501488604857156922656041828560348908550170347774934609344308329185556640625 = (455451637360623989981206434118006250004251658735869916724019474531787417480495811142612103896714337339143448507249 : Int) * 7214915226903965910252846439805463522654937706391501488604857156922656041828560348908550170347774934609344308329185556640625 := rfl
  have hBridge19 : (q11EdgeS004G013082P04LogP4 * (q11EdgeS004G013082P04LogY ^ 2)) = q11EdgeS004G013082P04LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G013082P04LogY ^ 2) 4 q11EdgeS004G013082P04LogP4 q11EdgeS004G013082P04LogP5 q11EdgeS004G013082P04LogP4_exact hBridge19
theorem q11EdgeS004G013082P04LogP6_exact : (q11EdgeS004G013082P04LogY ^ 2) ^ (6 : Nat) = q11EdgeS004G013082P04LogP6 := by
  have hBridge1 : q11EdgeS004G013082P04LogP6 = N3.frac (24554478864644357810227615008917665092848133304614752871129926253899776762363496972573415627617201303532700034185522771277898533758848801) (42645919143479102240819047419956077863177470911351072850506344596510717698164632928262179757430388758815758102168084777772329340219379339238525390625) := rfl
  have hBridge2 : q11EdgeS004G013082P04LogP5 = N3.frac (455451637360623989981206434118006250004251658735869916724019474531787417480495811142612103896714337339143448507249) (7214915226903965910252846439805463522654937706391501488604857156922656041828560348908550170347774934609344308329185556640625) := rfl
  have hBridge3 : q11EdgeS004G013082P04LogY = N3.frac (232190382393) (2431213637945) := rfl
  have hInt4 : (2431213637945 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2431213637945 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5910799753329761543823025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (232190382393 : Int) * (232190382393 : Int) * (5910799753329761543823025 : Int) = (53912373675807564406449 : Int) * 2431213637945 * 2431213637945 := rfl
  have hBridge8 : (q11EdgeS004G013082P04LogY * q11EdgeS004G013082P04LogY) = N3.frac (53912373675807564406449) (5910799753329761543823025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G013082P04LogY ^ 2) = (q11EdgeS004G013082P04LogY * q11EdgeS004G013082P04LogY) := pow_two q11EdgeS004G013082P04LogY
  have hBridge10 : (q11EdgeS004G013082P04LogY ^ 2) = N3.frac (53912373675807564406449) (5910799753329761543823025) := hBridge9.trans hBridge8
  have hInt11 : (7214915226903965910252846439805463522654937706391501488604857156922656041828560348908550170347774934609344308329185556640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5910799753329761543823025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (42645919143479102240819047419956077863177470911351072850506344596510717698164632928262179757430388758815758102168084777772329340219379339238525390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (455451637360623989981206434118006250004251658735869916724019474531787417480495811142612103896714337339143448507249 : Int) * (53912373675807564406449 : Int) * (42645919143479102240819047419956077863177470911351072850506344596510717698164632928262179757430388758815758102168084777772329340219379339238525390625 : Int) = (24554478864644357810227615008917665092848133304614752871129926253899776762363496972573415627617201303532700034185522771277898533758848801 : Int) * 7214915226903965910252846439805463522654937706391501488604857156922656041828560348908550170347774934609344308329185556640625 * 5910799753329761543823025 := rfl
  have hBridge15 : (q11EdgeS004G013082P04LogP5 * (q11EdgeS004G013082P04LogY ^ 2)) = N3.frac (24554478864644357810227615008917665092848133304614752871129926253899776762363496972573415627617201303532700034185522771277898533758848801) (42645919143479102240819047419956077863177470911351072850506344596510717698164632928262179757430388758815758102168084777772329340219379339238525390625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (42645919143479102240819047419956077863177470911351072850506344596510717698164632928262179757430388758815758102168084777772329340219379339238525390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (42645919143479102240819047419956077863177470911351072850506344596510717698164632928262179757430388758815758102168084777772329340219379339238525390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (24554478864644357810227615008917665092848133304614752871129926253899776762363496972573415627617201303532700034185522771277898533758848801 : Int) * 42645919143479102240819047419956077863177470911351072850506344596510717698164632928262179757430388758815758102168084777772329340219379339238525390625 = (24554478864644357810227615008917665092848133304614752871129926253899776762363496972573415627617201303532700034185522771277898533758848801 : Int) * 42645919143479102240819047419956077863177470911351072850506344596510717698164632928262179757430388758815758102168084777772329340219379339238525390625 := rfl
  have hBridge19 : (q11EdgeS004G013082P04LogP5 * (q11EdgeS004G013082P04LogY ^ 2)) = q11EdgeS004G013082P04LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G013082P04LogY ^ 2) 5 q11EdgeS004G013082P04LogP5 q11EdgeS004G013082P04LogP6 q11EdgeS004G013082P04LogP5_exact hBridge19
def q11EdgeS004G013082P04LogPositive : QI := ⟨((972780713693 : Rat) / 1099511627776), ((972780713695 : Rat) / 1099511627776)⟩
theorem q11EdgeS004G013082P04LogPositive_exact : logPos q11EdgeS004G013082P04LogArgument q11EdgeS004G013082P04LogK = q11EdgeS004G013082P04LogPositive := by
  refine q11LogPos082_exact q11EdgeS004G013082P04LogArgument q11EdgeS004G013082P04LogK q11EdgeS004G013082P04LogDown q11EdgeS004G013082P04LogUp q11EdgeS004G013082P04LogY q11EdgeS004G013082P04LogH0 q11EdgeS004G013082P04LogP6 q11EdgeS004G013082P04LogPositive
    q11EdgeS004G013082P04LogDown_exact q11EdgeS004G013082P04LogUp_exact q11EdgeS004G013082P04LogY_exact q11EdgeS004G013082P04LogH0_exact q11EdgeS004G013082P04LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G013082P04LogDown = N3.frac (1331702010169) (1099511627776) := rfl
  have hBridge5 : q11EdgeS004G013082P04LogUp = N3.frac (665851005085) (549755813888) := rfl
  have hBridge6 : q11EdgeS004G013082P04LogY = N3.frac (232190382393) (2431213637945) := rfl
  have hBridge7 : q11EdgeS004G013082P04LogH0 = N3.frac (557246828193564937933475676590978964681162282862269935273348930860293854650846662448910895729509116682507119846210829037711068) (555548472471605375089469175865020691244430203392145614622574001083044515220799146865958363116778669964919511741347287861328125) := rfl
  have hBridge8 : q11EdgeS004G013082P04LogP6 = N3.frac (24554478864644357810227615008917665092848133304614752871129926253899776762363496972573415627617201303532700034185522771277898533758848801) (42645919143479102240819047419956077863177470911351072850506344596510717698164632928262179757430388758815758102168084777772329340219379339238525390625) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt11 : (0 : Int) * 1099511627776 < (1331702010169 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1331702010168 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS004G013082P04LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt14 : 0 < (2431213637945 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2431213637944 rfl
  have hInt15 : (0 : Int) * 2431213637945 ≤ (232190382393 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 232190382393 rfl
  have hBridge16 : (0 : Rat) ≤ q11EdgeS004G013082P04LogY := by simpa only [hBridge1, hBridge6] using N3.le hInt13 hInt14 hInt15
  have hInt17 : (2431213637945 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (555548472471605375089469175865020691244430203392145614622574001083044515220799146865958363116778669964919511741347287861328125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1350657022812479389685684634913737947033069764007654619165726125293083025906338018782138977272040779074790471669794081596998689460595703125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (232190382393 : Int) * (557246828193564937933475676590978964681162282862269935273348930860293854650846662448910895729509116682507119846210829037711068 : Int) * (1350657022812479389685684634913737947033069764007654619165726125293083025906338018782138977272040779074790471669794081596998689460595703125 : Int) = (129387354125550216360651028543223804463538311781479286823106247238169348571728048055220414705818872496690983731036771746363681096368425724 : Int) * 2431213637945 * 555548472471605375089469175865020691244430203392145614622574001083044515220799146865958363116778669964919511741347287861328125 := rfl
  have hBridge21 : (q11EdgeS004G013082P04LogY * q11EdgeS004G013082P04LogH0) = N3.frac (129387354125550216360651028543223804463538311781479286823106247238169348571728048055220414705818872496690983731036771746363681096368425724) (1350657022812479389685684634913737947033069764007654619165726125293083025906338018782138977272040779074790471669794081596998689460595703125) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1350657022812479389685684634913737947033069764007654619165726125293083025906338018782138977272040779074790471669794081596998689460595703125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1350657022812479389685684634913737947033069764007654619165726125293083025906338018782138977272040779074790471669794081596998689460595703125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2 : Int) * (129387354125550216360651028543223804463538311781479286823106247238169348571728048055220414705818872496690983731036771746363681096368425724 : Int) * (1350657022812479389685684634913737947033069764007654619165726125293083025906338018782138977272040779074790471669794081596998689460595703125 : Int) = (258774708251100432721302057086447608927076623562958573646212494476338697143456096110440829411637744993381967462073543492727362192736851448 : Int) * 1 * 1350657022812479389685684634913737947033069764007654619165726125293083025906338018782138977272040779074790471669794081596998689460595703125 := rfl
  have hBridge26 : ((2 : Rat) * (q11EdgeS004G013082P04LogY * q11EdgeS004G013082P04LogH0)) = N3.frac (258774708251100432721302057086447608927076623562958573646212494476338697143456096110440829411637744993381967462073543492727362192736851448) (1350657022812479389685684634913737947033069764007654619165726125293083025906338018782138977272040779074790471669794081596998689460595703125) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge21).trans (N3.mul hInt22 hInt23 hInt24 hInt25)
  have hInt27 : (2431213637945 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (42645919143479102240819047419956077863177470911351072850506344596510717698164632928262179757430388758815758102168084777772329340219379339238525390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (103681340224326146582984277754320882253849381011550256419958251181786615128137733671055832254817873099416092445565178384441041688191418847740065601038658447265625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (232190382393 : Int) * (24554478864644357810227615008917665092848133304614752871129926253899776762363496972573415627617201303532700034185522771277898533758848801 : Int) * (103681340224326146582984277754320882253849381011550256419958251181786615128137733671055832254817873099416092445565178384441041688191418847740065601038658447265625 : Int) = (5701313837042609927906666055288978762961115921474738220696852226878879173950515852526519207842560062091715682717300704567624337822921122751659560793 : Int) * 2431213637945 * 42645919143479102240819047419956077863177470911351072850506344596510717698164632928262179757430388758815758102168084777772329340219379339238525390625 := rfl
  have hBridge31 : (q11EdgeS004G013082P04LogY * q11EdgeS004G013082P04LogP6) = N3.frac (5701313837042609927906666055288978762961115921474738220696852226878879173950515852526519207842560062091715682717300704567624337822921122751659560793) (103681340224326146582984277754320882253849381011550256419958251181786615128137733671055832254817873099416092445565178384441041688191418847740065601038658447265625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge8).trans (N3.mul hInt27 hInt28 hInt29 hInt30)
  have hInt32 : (2431213637945 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2431213637945 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (5910799753329761543823025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (232190382393 : Int) * (232190382393 : Int) * (5910799753329761543823025 : Int) = (53912373675807564406449 : Int) * 2431213637945 * 2431213637945 := rfl
  have hBridge36 : (q11EdgeS004G013082P04LogY * q11EdgeS004G013082P04LogY) = N3.frac (53912373675807564406449) (5910799753329761543823025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt32 hInt33 hInt34 hInt35)
  have hBridge37 : (q11EdgeS004G013082P04LogY ^ 2) = (q11EdgeS004G013082P04LogY * q11EdgeS004G013082P04LogY) := pow_two q11EdgeS004G013082P04LogY
  have hBridge38 : (q11EdgeS004G013082P04LogY ^ 2) = N3.frac (53912373675807564406449) (5910799753329761543823025) := hBridge37.trans hBridge36
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (5910799753329761543823025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (5910799753329761543823025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((1 : Int) * 5910799753329761543823025 - (53912373675807564406449 : Int) * 1) * (5910799753329761543823025 : Int) = (5856887379653953979416576 : Int) * 1 * 5910799753329761543823025 := rfl
  have hBridge43 : ((1 : Rat) - (q11EdgeS004G013082P04LogY ^ 2)) = N3.frac (5856887379653953979416576) (5910799753329761543823025) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge38).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (103681340224326146582984277754320882253849381011550256419958251181786615128137733671055832254817873099416092445565178384441041688191418847740065601038658447265625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (5910799753329761543823025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (102735663261706404623933442634754168522987815729121211872252436977558956378223466112362024804027255498268799611877543365687874258163992184679696223436800000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (5856887379653953979416576 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (5701313837042609927906666055288978762961115921474738220696852226878879173950515852526519207842560062091715682717300704567624337822921122751659560793 : Int) * 5910799753329761543823025 * (102735663261706404623933442634754168522987815729121211872252436977558956378223466112362024804027255498268799611877543365687874258163992184679696223436800000000000 : Int) = (5701313837042609927906666055288978762961115921474738220696852226878879173950515852526519207842560062091715682717300704567624337822921122751659560793 : Int) * 103681340224326146582984277754320882253849381011550256419958251181786615128137733671055832254817873099416092445565178384441041688191418847740065601038658447265625 * (5856887379653953979416576 : Int) := rfl
  have hBridge49 : ((q11EdgeS004G013082P04LogY * q11EdgeS004G013082P04LogP6) / ((1 : Rat) - (q11EdgeS004G013082P04LogY ^ 2))) = N3.frac (5701313837042609927906666055288978762961115921474738220696852226878879173950515852526519207842560062091715682717300704567624337822921122751659560793) (102735663261706404623933442634754168522987815729121211872252436977558956378223466112362024804027255498268799611877543365687874258163992184679696223436800000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge31 hBridge43).trans (N3.div hInt44 hInt47 hInt45 hInt46 hInt48)
  have hInt50 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (102735663261706404623933442634754168522987815729121211872252436977558956378223466112362024804027255498268799611877543365687874258163992184679696223436800000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (51367831630853202311966721317377084261493907864560605936126218488779478189111733056181012402013627749134399805938771682843937129081996092339848111718400000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (2 : Int) * (5701313837042609927906666055288978762961115921474738220696852226878879173950515852526519207842560062091715682717300704567624337822921122751659560793 : Int) * (51367831630853202311966721317377084261493907864560605936126218488779478189111733056181012402013627749134399805938771682843937129081996092339848111718400000000000 : Int) = (5701313837042609927906666055288978762961115921474738220696852226878879173950515852526519207842560062091715682717300704567624337822921122751659560793 : Int) * 1 * 102735663261706404623933442634754168522987815729121211872252436977558956378223466112362024804027255498268799611877543365687874258163992184679696223436800000000000 := rfl
  have hBridge54 : ((2 : Rat) * ((q11EdgeS004G013082P04LogY * q11EdgeS004G013082P04LogP6) / ((1 : Rat) - (q11EdgeS004G013082P04LogY ^ 2)))) = N3.frac (5701313837042609927906666055288978762961115921474738220696852226878879173950515852526519207842560062091715682717300704567624337822921122751659560793) (51367831630853202311966721317377084261493907864560605936126218488779478189111733056181012402013627749134399805938771682843937129081996092339848111718400000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge49).trans (N3.mul hInt50 hInt51 hInt52 hInt53)
  have hInt55 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge56 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt55
  have hBridge57 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge58 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge60 : (q11EdgeS004G013082P04LogK : Rat) = (1 : Rat) := by simp only [q11EdgeS004G013082P04LogK, Int.cast_ofNat, Int.cast_one]
  have hBridge61 : (q11EdgeS004G013082P04LogK : Rat) = N3.frac (1) (1) := hBridge60.trans hBridge59
  have hInt62 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : (0 : Int) * 1 ≤ (1 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hBridge65 : (0 : Rat) ≤ (q11EdgeS004G013082P04LogK : Rat) := by simpa only [hBridge1, hBridge61] using N3.le hInt62 hInt63 hInt64
  have hInt66 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt67 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : ((665851005085 : Int) * 1099511627776 - (1331702010169 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := rfl
  have hBridge70 : (q11EdgeS004G013082P04LogUp - q11EdgeS004G013082P04LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt66 hInt67 hInt68 hInt69)
  have hInt71 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1331702010169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (1331702010169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (1 : Int) * 1099511627776 * (1331702010169 : Int) = (1 : Int) * 1099511627776 * (1331702010169 : Int) := rfl
  have hBridge76 : ((q11EdgeS004G013082P04LogUp - q11EdgeS004G013082P04LogDown) / q11EdgeS004G013082P04LogDown) = N3.frac (1) (1331702010169) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge70 hBridge4).trans (N3.div hInt71 hInt74 hInt72 hInt73 hInt75)
  have hInt77 : (1350657022812479389685684634913737947033069764007654619165726125293083025906338018782138977272040779074790471669794081596998689460595703125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt78 : (51367831630853202311966721317377084261493907864560605936126218488779478189111733056181012402013627749134399805938771682843937129081996092339848111718400000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (3955323035575696578021437541438035488135030905571166657081718823636019820561603445325937954955049336683348785057285419578983158939313699110168304602316800000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : ((258774708251100432721302057086447608927076623562958573646212494476338697143456096110440829411637744993381967462073543492727362192736851448 : Int) * 51367831630853202311966721317377084261493907864560605936126218488779478189111733056181012402013627749134399805938771682843937129081996092339848111718400000000000 - (5701313837042609927906666055288978762961115921474738220696852226878879173950515852526519207842560062091715682717300704567624337822921122751659560793 : Int) * 1350657022812479389685684634913737947033069764007654619165726125293083025906338018782138977272040779074790471669794081596998689460595703125) * (3955323035575696578021437541438035488135030905571166657081718823636019820561603445325937954955049336683348785057285419578983158939313699110168304602316800000000000 : Int) = (757807161464313017584549336319291289125542495874035873994862324075028122001716921402338910715242795472427630351618472692129306720639090544052583738124651324219963 : Int) * 1350657022812479389685684634913737947033069764007654619165726125293083025906338018782138977272040779074790471669794081596998689460595703125 * 51367831630853202311966721317377084261493907864560605936126218488779478189111733056181012402013627749134399805938771682843937129081996092339848111718400000000000 := rfl
  have hBridge81 : (((2 : Rat) * (q11EdgeS004G013082P04LogY * q11EdgeS004G013082P04LogH0)) - ((2 : Rat) * ((q11EdgeS004G013082P04LogY * q11EdgeS004G013082P04LogP6) / ((1 : Rat) - (q11EdgeS004G013082P04LogY ^ 2))))) = N3.frac (757807161464313017584549336319291289125542495874035873994862324075028122001716921402338910715242795472427630351618472692129306720639090544052583738124651324219963) (3955323035575696578021437541438035488135030905571166657081718823636019820561603445325937954955049336683348785057285419578983158939313699110168304602316800000000000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge26 hBridge54).trans (N3.sub hInt77 hInt78 hInt79 hInt80)
  have hInt82 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt83 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (1 : Int) * (693147180559945309417 : Int) * (1000000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge86 : ((q11EdgeS004G013082P04LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (1000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge57).trans (N3.mul hInt82 hInt83 hInt84 hInt85)
  have hInt87 : (3955323035575696578021437541438035488135030905571166657081718823636019820561603445325937954955049336683348785057285419578983158939313699110168304602316800000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (38626201519293911894740600990605815313818661187218424385563660387070506060171908645761112841357903678548327979075052925576007411516735342872737349632000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : ((757807161464313017584549336319291289125542495874035873994862324075028122001716921402338910715242795472427630351618472692129306720639090544052583738124651324219963 : Int) * 1000000000000000000000 + (693147180559945309417 : Int) * 3955323035575696578021437541438035488135030905571166657081718823636019820561603445325937954955049336683348785057285419578983158939313699110168304602316800000000000) * (38626201519293911894740600990605815313818661187218424385563660387070506060171908645761112841357903678548327979075052925576007411516735342872737349632000000000000000000000 : Int) = (34174103240013782794681444011901568928378155935741531683183470499458488164093386105654383251464725005453229519786722106729013485772974287306058126684292886741548327256419 : Int) * 3955323035575696578021437541438035488135030905571166657081718823636019820561603445325937954955049336683348785057285419578983158939313699110168304602316800000000000 * 1000000000000000000000 := rfl
  have hBridge91 : ((((2 : Rat) * (q11EdgeS004G013082P04LogY * q11EdgeS004G013082P04LogH0)) - ((2 : Rat) * ((q11EdgeS004G013082P04LogY * q11EdgeS004G013082P04LogP6) / ((1 : Rat) - (q11EdgeS004G013082P04LogY ^ 2))))) + ((q11EdgeS004G013082P04LogK : Rat) * L2.lo)) = N3.frac (34174103240013782794681444011901568928378155935741531683183470499458488164093386105654383251464725005453229519786722106729013485772974287306058126684292886741548327256419) (38626201519293911894740600990605815313818661187218424385563660387070506060171908645761112841357903678548327979075052925576007411516735342872737349632000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge81 hBridge86).trans (N3.add hInt87 hInt88 hInt89 hInt90)
  have hInt92 : (1350657022812479389685684634913737947033069764007654619165726125293083025906338018782138977272040779074790471669794081596998689460595703125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (51367831630853202311966721317377084261493907864560605936126218488779478189111733056181012402013627749134399805938771682843937129081996092339848111718400000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (791064607115139315604287508287607097627006181114233331416343764727203964112320689065187590991009867336669757011457083915796631787862739822033660920463360000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : ((258774708251100432721302057086447608927076623562958573646212494476338697143456096110440829411637744993381967462073543492727362192736851448 : Int) * 51367831630853202311966721317377084261493907864560605936126218488779478189111733056181012402013627749134399805938771682843937129081996092339848111718400000000000 + (5701313837042609927906666055288978762961115921474738220696852226878879173950515852526519207842560062091715682717300704567624337822921122751659560793 : Int) * 1350657022812479389685684634913737947033069764007654619165726125293083025906338018782138977272040779074790471669794081596998689460595703125) * (791064607115139315604287508287607097627006181114233331416343764727203964112320689065187590991009867336669757011457083915796631787862739822033660920463360000000000 : Int) = (151561432293038203983090779649637783139611399720706377169353886752203087448931253759025458031306375886087076920236119381453554205828500938415462718205681379316417 : Int) * 1350657022812479389685684634913737947033069764007654619165726125293083025906338018782138977272040779074790471669794081596998689460595703125 * 51367831630853202311966721317377084261493907864560605936126218488779478189111733056181012402013627749134399805938771682843937129081996092339848111718400000000000 := rfl
  have hBridge96 : (((2 : Rat) * (q11EdgeS004G013082P04LogY * q11EdgeS004G013082P04LogH0)) + ((2 : Rat) * ((q11EdgeS004G013082P04LogY * q11EdgeS004G013082P04LogP6) / ((1 : Rat) - (q11EdgeS004G013082P04LogY ^ 2))))) = N3.frac (151561432293038203983090779649637783139611399720706377169353886752203087448931253759025458031306375886087076920236119381453554205828500938415462718205681379316417) (791064607115139315604287508287607097627006181114233331416343764727203964112320689065187590991009867336669757011457083915796631787862739822033660920463360000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge26 hBridge54).trans (N3.add hInt92 hInt93 hInt94 hInt95)
  have hInt97 : (791064607115139315604287508287607097627006181114233331416343764727203964112320689065187590991009867336669757011457083915796631787862739822033660920463360000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1331702010169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (791064607115139315604287508287607097627006181114233331416343764727203964112320689065187590991009867336669757011457083915796631787862739822033660920463360000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : ((151561432293038203983090779649637783139611399720706377169353886752203087448931253759025458031306375886087076920236119381453554205828500938415462718205681379316417 : Int) * 1331702010169 + (1 : Int) * 791064607115139315604287508287607097627006181114233331416343764727203964112320689065187590991009867336669757011457083915796631787862739822033660920463360000000000) * (791064607115139315604287508287607097627006181114233331416343764727203964112320689065187590991009867336669757011457083915796631787862739822033660920463360000000000 : Int) = (151561432293632229223778633721381686394786998237301189571724376555260252608583256576180575348404945681293251890225709009754270247199479736289446044987121379316417 : Int) * 791064607115139315604287508287607097627006181114233331416343764727203964112320689065187590991009867336669757011457083915796631787862739822033660920463360000000000 * 1331702010169 := rfl
  have hBridge101 : ((((2 : Rat) * (q11EdgeS004G013082P04LogY * q11EdgeS004G013082P04LogH0)) + ((2 : Rat) * ((q11EdgeS004G013082P04LogY * q11EdgeS004G013082P04LogP6) / ((1 : Rat) - (q11EdgeS004G013082P04LogY ^ 2))))) + ((q11EdgeS004G013082P04LogUp - q11EdgeS004G013082P04LogDown) / q11EdgeS004G013082P04LogDown)) = N3.frac (151561432293632229223778633721381686394786998237301189571724376555260252608583256576180575348404945681293251890225709009754270247199479736289446044987121379316417) (791064607115139315604287508287607097627006181114233331416343764727203964112320689065187590991009867336669757011457083915796631787862739822033660920463360000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge96 hBridge76).trans (N3.add hInt97 hInt98 hInt99 hInt100)
  have hInt102 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (1 : Int) * (693147180559945309418 : Int) * (500000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge106 : ((q11EdgeS004G013082P04LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge58).trans (N3.mul hInt102 hInt103 hInt104 hInt105)
  have hInt107 : (791064607115139315604287508287607097627006181114233331416343764727203964112320689065187590991009867336669757011457083915796631787862739822033660920463360000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (38626201519293911894740600990605815313818661187218424385563660387070506060171908645761112841357903678548327979075052925576007411516735342872737349632000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : ((151561432293632229223778633721381686394786998237301189571724376555260252608583256576180575348404945681293251890225709009754270247199479736289446044987121379316417 : Int) * 500000000000000000000 + (346573590279972654709 : Int) * 791064607115139315604287508287607097627006181114233331416343764727203964112320689065187590991009867336669757011457083915796631787862739822033660920463360000000000) * (38626201519293911894740600990605815313818661187218424385563660387070506060171908645761112841357903678548327979075052925576007411516735342872737349632000000000000000000000 : Int) = (34174103240051362174938271700604624000901729498767978063573066101087827106459412280480554988255189227907961619927983060765394279722345318135878728693572860095769912262301 : Int) * 791064607115139315604287508287607097627006181114233331416343764727203964112320689065187590991009867336669757011457083915796631787862739822033660920463360000000000 * 500000000000000000000 := rfl
  have hBridge111 : (((((2 : Rat) * (q11EdgeS004G013082P04LogY * q11EdgeS004G013082P04LogH0)) + ((2 : Rat) * ((q11EdgeS004G013082P04LogY * q11EdgeS004G013082P04LogP6) / ((1 : Rat) - (q11EdgeS004G013082P04LogY ^ 2))))) + ((q11EdgeS004G013082P04LogUp - q11EdgeS004G013082P04LogDown) / q11EdgeS004G013082P04LogDown)) + ((q11EdgeS004G013082P04LogK : Rat) * L2.hi)) = N3.frac (34174103240051362174938271700604624000901729498767978063573066101087827106459412280480554988255189227907961619927983060765394279722345318135878728693572860095769912262301) (38626201519293911894740600990605815313818661187218424385563660387070506060171908645761112841357903678548327979075052925576007411516735342872737349632000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge101 hBridge106).trans (N3.add hInt107 hInt108 hInt109 hInt110)
  have hInt112 : 0 < (38626201519293911894740600990605815313818661187218424385563660387070506060171908645761112841357903678548327979075052925576007411516735342872737349632000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt113 : (972780713693 : Int) * 38626201519293911894740600990605815313818661187218424385563660387070506060171908645761112841357903678548327979075052925576007411516735342872737349632000000000000000000000 ≤ (34174103240013782794681444011901568928378155935741531683183470499458488164093386105654383251464725005453229519786722106729013485772974287306058126684292886741548327256419 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 24257414859873176162834160116664197704230395316962217096558533117637857610219977485282699325498320260363268967405517776191421771738964929165862641761809912275202834694144 rfl
  have hInt114 : (34174103240013782794681444011901568928378155935741531683183470499458488164093386105654383251464725005453229519786722106729013485772974287306058126684292886741548327256419 : Int) * 1099511627776 < ((972780713693 : Int)+1) * 38626201519293911894740600990605815313818661187218424385563660387070506060171908645761112841357903678548327979075052925576007411516735342872737349632000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 14368786659420735731906440873941617609588265870256207289005127269432648449951931160478413515859583418185059011669535149384585639777770413706874707870190087724797165305855 rfl
  have hBridge115 : (rdn ((((2 : Rat) * (q11EdgeS004G013082P04LogY * q11EdgeS004G013082P04LogH0)) - ((2 : Rat) * ((q11EdgeS004G013082P04LogY * q11EdgeS004G013082P04LogP6) / ((1 : Rat) - (q11EdgeS004G013082P04LogY ^ 2))))) + ((q11EdgeS004G013082P04LogK : Rat) * L2.lo))) = N3.frac (972780713693) 1099511627776 := root129_rdn_cert (972780713693 : Int) hInt112 hBridge91 hInt113 hInt114
  have hInt116 : 0 < (38626201519293911894740600990605815313818661187218424385563660387070506060171908645761112841357903678548327979075052925576007411516735342872737349632000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt117 : ((972780713695 : Int)-1) * 38626201519293911894740600990605815313818661187218424385563660387070506060171908645761112841357903678548327979075052925576007411516735342872737349632000000000000000000000 < (34174103240051362174938271700604624000901729498767978063573066101087827106459412280480554988255189227907961619927983060765394279722345318135878728693572860095769912262301 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 26950178897577153211937448220626482806099922768691337712839371050263039833794909004529929550033078482131812102062229129671608199297359743576805052547891483487275189272575 rfl
  have hInt118 : (34174103240051362174938271700604624000901729498767978063573066101087827106459412280480554988255189227907961619927983060765394279722345318135878728693572860095769912262301 : Int) * 1099511627776 ≤ (972780713695 : Int) * 38626201519293911894740600990605815313818661187218424385563660387070506060171908645761112841357903678548327979075052925576007411516735342872737349632000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 11676022621716758682803152769979332507718738418527086672724289336807466226376999641231183291324825196416515877012823795904399212219375599295932297084108516512724810727424 rfl
  have hBridge119 : (rup (((((2 : Rat) * (q11EdgeS004G013082P04LogY * q11EdgeS004G013082P04LogH0)) + ((2 : Rat) * ((q11EdgeS004G013082P04LogY * q11EdgeS004G013082P04LogP6) / ((1 : Rat) - (q11EdgeS004G013082P04LogY ^ 2))))) + ((q11EdgeS004G013082P04LogUp - q11EdgeS004G013082P04LogDown) / q11EdgeS004G013082P04LogDown)) + ((q11EdgeS004G013082P04LogK : Rat) * L2.hi))) = N3.frac (972780713695) 1099511627776 := root129_rup_cert (972780713695 : Int) hInt116 hBridge111 hInt117 hInt118
  have hBridge120 : q11EdgeS004G013082P04LogPositive.lo = N3.frac (972780713693) (1099511627776) := rfl
  have hBridge121 : q11EdgeS004G013082P04LogPositive.hi = N3.frac (972780713695) (1099511627776) := rfl
  have hInt122 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (972780713693 : Int) * 1099511627776 = (972780713693 : Int) * 1099511627776 := rfl
  have hBridge125 : (rdn ((((2 : Rat) * (q11EdgeS004G013082P04LogY * q11EdgeS004G013082P04LogH0)) - ((2 : Rat) * ((q11EdgeS004G013082P04LogY * q11EdgeS004G013082P04LogP6) / ((1 : Rat) - (q11EdgeS004G013082P04LogY ^ 2))))) + ((q11EdgeS004G013082P04LogK : Rat) * L2.lo))) = q11EdgeS004G013082P04LogPositive.lo := by simpa only [hBridge115, hBridge120] using N3.eq hInt122 hInt123 hInt124
  have hInt126 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (972780713695 : Int) * 1099511627776 = (972780713695 : Int) * 1099511627776 := rfl
  have hBridge129 : (rup (((((2 : Rat) * (q11EdgeS004G013082P04LogY * q11EdgeS004G013082P04LogH0)) + ((2 : Rat) * ((q11EdgeS004G013082P04LogY * q11EdgeS004G013082P04LogP6) / ((1 : Rat) - (q11EdgeS004G013082P04LogY ^ 2))))) + ((q11EdgeS004G013082P04LogUp - q11EdgeS004G013082P04LogDown) / q11EdgeS004G013082P04LogDown)) + ((q11EdgeS004G013082P04LogK : Rat) * L2.hi))) = q11EdgeS004G013082P04LogPositive.hi := by simpa only [hBridge119, hBridge121] using N3.eq hInt126 hInt127 hInt128
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge65, abs_of_nonneg hBridge16]
  exact ⟨hBridge125, hBridge129⟩
def q11EdgeS004G013082P04LogValue : QI := ⟨((972780713693 : Rat) / 1099511627776), ((972780713695 : Rat) / 1099511627776)⟩
theorem q11EdgeS004G013082P04LogValue_exact : logI q11EdgeS004G013082P04LogArgument = q11EdgeS004G013082P04LogValue := by
  refine q11LogI082_exact q11EdgeS004G013082P04LogArgument q11EdgeS004G013082P04LogK q11EdgeS004G013082P04LogPositive q11EdgeS004G013082P04LogValue q11EdgeS004G013082P04LogK_exact q11EdgeS004G013082P04LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G013082P04LogArgument = N3.frac (75423999334728093811855169654307315861363401) (31136682098785094467084575955037610025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (31136682098785094467084575955037610025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 31136682098785094467084575955037610024999999 rfl
  have hInt7 : (0 : Int) * 31136682098785094467084575955037610025000000 < (75423999334728093811855169654307315861363401 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 75423999334728093811855169654307315861363400 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS004G013082P04LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS004G013082P04LogPositive.lo = N3.frac (972780713693) (1099511627776) := rfl
  have hBridge10 : q11EdgeS004G013082P04LogPositive.hi = N3.frac (972780713695) (1099511627776) := rfl
  have hBridge11 : q11EdgeS004G013082P04LogValue.lo = N3.frac (972780713693) (1099511627776) := rfl
  have hBridge12 : q11EdgeS004G013082P04LogValue.hi = N3.frac (972780713695) (1099511627776) := rfl
  have hInt13 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (972780713693 : Int) * 1099511627776 = (972780713693 : Int) * 1099511627776 := rfl
  have hBridge16 : q11EdgeS004G013082P04LogPositive.lo = q11EdgeS004G013082P04LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (972780713695 : Int) * 1099511627776 = (972780713695 : Int) * 1099511627776 := rfl
  have hBridge20 : q11EdgeS004G013082P04LogPositive.hi = q11EdgeS004G013082P04LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS004G013082P04AtanMagnitude : Rat := ((7759861245093982763299 : Rat) / 3899814456050000000000)
def q11EdgeS004G013082P04AtanReduced : Rat := ((3899814456050000000000 : Rat) / 7759861245093982763299)
def q11EdgeS004G013082P04AtanRatio : Rat := ((39767667006017236701 : Rat) / 19419536946237965526598)
def q11EdgeS004G013082P04AtanDown : Rat := ((2251599119 : Rat) / 1099511627776)
def q11EdgeS004G013082P04AtanUp : Rat := ((140724945 : Rat) / 68719476736)
def q11EdgeS004G013082P04AtanIndex : Nat := 2
theorem q11EdgeS004G013082P04AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS004G013082P04AtanArgument = q11EdgeS004G013082P04AtanMagnitude := by
  have hBridge1 : q11EdgeS004G013082P04AtanArgument = N3.frac (7759861245093982763299) (3899814456050000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (3899814456050000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3899814456049999999999 rfl
  have hInt5 : (0 : Int) * 3899814456050000000000 ≤ (7759861245093982763299 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 7759861245093982763299 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS004G013082P04AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS004G013082P04AtanMagnitude = N3.frac (7759861245093982763299) (3899814456050000000000) := rfl
  have hInt8 : (3899814456050000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (3899814456050000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (7759861245093982763299 : Int) * 3899814456050000000000 = (7759861245093982763299 : Int) * 3899814456050000000000 := rfl
  have hBridge11 : q11EdgeS004G013082P04AtanArgument = q11EdgeS004G013082P04AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS004G013082P04AtanReduced_exact : q11AtanPArg082 q11EdgeS004G013082P04AtanMagnitude = q11EdgeS004G013082P04AtanReduced := by
  have hBridge1 : q11EdgeS004G013082P04AtanMagnitude = N3.frac (7759861245093982763299) (3899814456050000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (3899814456050000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3899814456049999999999 rfl
  have hInt5 : (1 : Int) * 3899814456050000000000 < (7759861245093982763299 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3860046789043982763298 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS004G013082P04AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (3899814456050000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (7759861245093982763299 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (7759861245093982763299 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 3899814456050000000000 * (7759861245093982763299 : Int) = (3899814456050000000000 : Int) * 1 * (7759861245093982763299 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS004G013082P04AtanMagnitude) = N3.frac (3899814456050000000000) (7759861245093982763299) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS004G013082P04AtanReduced = N3.frac (3899814456050000000000) (7759861245093982763299) := rfl
  have hInt14 : (7759861245093982763299 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7759861245093982763299 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3899814456050000000000 : Int) * 7759861245093982763299 = (3899814456050000000000 : Int) * 7759861245093982763299 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS004G013082P04AtanMagnitude) = q11EdgeS004G013082P04AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS004G013082P04AtanIndex_exact : atIdx q11EdgeS004G013082P04AtanReduced = q11EdgeS004G013082P04AtanIndex := by
  have hBridge1 : q11EdgeS004G013082P04AtanReduced = N3.frac (3899814456050000000000) (7759861245093982763299) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt11 : 0 < (7759861245093982763299 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7759861245093982763298 rfl
  have hInt12 : (1 : Int) * 7759861245093982763299 ≤ (3899814456050000000000 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 23438654403306017236701 rfl
  have hBridge13 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS004G013082P04AtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt10 hInt11 hInt12
  have hBridge14 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge15 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3 : Int) * 1 * (8 : Int) = (3 : Int) * 1 * (8 : Int) := rfl
  have hBridge21 : ((3 : Rat) / (8 : Rat)) = N3.frac (3) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge14 hBridge15).trans (N3.div hInt16 hInt19 hInt17 hInt18 hInt20)
  have hInt22 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt23 : 0 < (7759861245093982763299 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7759861245093982763298 rfl
  have hInt24 : (3 : Int) * 7759861245093982763299 ≤ (3899814456050000000000 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 7918931913118051710103 rfl
  have hBridge25 : ((3 : Rat) / (8 : Rat)) ≤ q11EdgeS004G013082P04AtanReduced := by simpa only [hBridge21, hBridge1] using N3.le hInt22 hInt23 hInt24
  have hBridge26 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hBridge27 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt28 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (5 : Int) * 1 * (8 : Int) = (5 : Int) * 1 * (8 : Int) := rfl
  have hBridge33 : ((5 : Rat) / (8 : Rat)) = N3.frac (5) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge26 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hInt34 : 0 < (7759861245093982763299 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7759861245093982763298 rfl
  have hInt35 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt36 : (3899814456050000000000 : Int) * 8 < (5 : Int) * 7759861245093982763299 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7600790577069913816494 rfl
  have hBridge37 : q11EdgeS004G013082P04AtanReduced < ((5 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge33] using N3.lt hInt34 hInt35 hInt36
  simp only [atIdx, if_neg (not_lt_of_ge hBridge13), if_neg (not_lt_of_ge hBridge25), if_pos hBridge37, q11EdgeS004G013082P04AtanIndex]
theorem q11EdgeS004G013082P04AtanRatio_exact : (q11EdgeS004G013082P04AtanReduced - (q11EdgeS004G013082P04AtanIndex : Rat) / 4) / (1 + q11EdgeS004G013082P04AtanReduced * ((q11EdgeS004G013082P04AtanIndex : Rat) / 4)) = q11EdgeS004G013082P04AtanRatio := by
  have hBridge1 : q11EdgeS004G013082P04AtanReduced = N3.frac (3899814456050000000000) (7759861245093982763299) := rfl
  have hBridge2 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge3 : (q11EdgeS004G013082P04AtanIndex : Rat) = (2 : Rat) := by simp only [q11EdgeS004G013082P04AtanIndex, Nat.cast_ofNat]
  have hBridge4 : (q11EdgeS004G013082P04AtanIndex : Rat) = N3.frac (2) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (2 : Int) * 1 * (2 : Int) = (1 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS004G013082P04AtanIndex : Rat) / (4 : Rat)) = N3.frac (1) (2) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (7759861245093982763299 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (15519722490187965526598 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((3899814456050000000000 : Int) * 2 - (1 : Int) * 7759861245093982763299) * (15519722490187965526598 : Int) = (39767667006017236701 : Int) * 7759861245093982763299 * 2 := rfl
  have hBridge16 : (q11EdgeS004G013082P04AtanReduced - ((q11EdgeS004G013082P04AtanIndex : Rat) / (4 : Rat))) = N3.frac (39767667006017236701) (15519722490187965526598) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (7759861245093982763299 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (7759861245093982763299 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (3899814456050000000000 : Int) * (1 : Int) * (7759861245093982763299 : Int) = (1949907228025000000000 : Int) * 7759861245093982763299 * 2 := rfl
  have hBridge22 : (q11EdgeS004G013082P04AtanReduced * ((q11EdgeS004G013082P04AtanIndex : Rat) / (4 : Rat))) = N3.frac (1949907228025000000000) (7759861245093982763299) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (7759861245093982763299 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (7759861245093982763299 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 7759861245093982763299 + (1949907228025000000000 : Int) * 1) * (7759861245093982763299 : Int) = (9709768473118982763299 : Int) * 1 * 7759861245093982763299 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS004G013082P04AtanReduced * ((q11EdgeS004G013082P04AtanIndex : Rat) / (4 : Rat)))) = N3.frac (9709768473118982763299) (7759861245093982763299) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (15519722490187965526598 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (7759861245093982763299 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (19419536946237965526598 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (9709768473118982763299 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (39767667006017236701 : Int) * 7759861245093982763299 * (19419536946237965526598 : Int) = (39767667006017236701 : Int) * 15519722490187965526598 * (9709768473118982763299 : Int) := rfl
  have hBridge33 : ((q11EdgeS004G013082P04AtanReduced - ((q11EdgeS004G013082P04AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS004G013082P04AtanReduced * ((q11EdgeS004G013082P04AtanIndex : Rat) / (4 : Rat))))) = N3.frac (39767667006017236701) (19419536946237965526598) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS004G013082P04AtanRatio = N3.frac (39767667006017236701) (19419536946237965526598) := rfl
  have hInt35 : (19419536946237965526598 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (19419536946237965526598 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (39767667006017236701 : Int) * 19419536946237965526598 = (39767667006017236701 : Int) * 19419536946237965526598 := rfl
  have hBridge38 : ((q11EdgeS004G013082P04AtanReduced - ((q11EdgeS004G013082P04AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS004G013082P04AtanReduced * ((q11EdgeS004G013082P04AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS004G013082P04AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS004G013082P04AtanDown_exact : rdn q11EdgeS004G013082P04AtanRatio = q11EdgeS004G013082P04AtanDown := by
  have hBridge1 : q11EdgeS004G013082P04AtanRatio = N3.frac (39767667006017236701) (19419536946237965526598) := rfl
  have hInt2 : 0 < (19419536946237965526598 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (2251599119 : Int) * 19419536946237965526598 ≤ (39767667006017236701 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3102586767789570339814 rfl
  have hInt4 : (39767667006017236701 : Int) * 1099511627776 < ((2251599119 : Int)+1) * 19419536946237965526598 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 16316950178448395186783 rfl
  have hBridge5 : (rdn q11EdgeS004G013082P04AtanRatio) = N3.frac (2251599119) 1099511627776 := root129_rdn_cert (2251599119 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS004G013082P04AtanDown = N3.frac (2251599119) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (2251599119 : Int) * 1099511627776 = (2251599119 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS004G013082P04AtanRatio) = q11EdgeS004G013082P04AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS004G013082P04AtanUp_exact : rup q11EdgeS004G013082P04AtanRatio = q11EdgeS004G013082P04AtanUp := by
  have hBridge1 : q11EdgeS004G013082P04AtanRatio = N3.frac (39767667006017236701) (19419536946237965526598) := rfl
  have hInt2 : 0 < (19419536946237965526598 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((2251599120 : Int)-1) * 19419536946237965526598 < (39767667006017236701 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3102586767789570339813 rfl
  have hInt4 : (39767667006017236701 : Int) * 1099511627776 ≤ (2251599120 : Int) * 19419536946237965526598 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 16316950178448395186784 rfl
  have hBridge5 : (rup q11EdgeS004G013082P04AtanRatio) = N3.frac (2251599120) 1099511627776 := root129_rup_cert (2251599120 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS004G013082P04AtanUp = N3.frac (140724945) (68719476736) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (2251599120 : Int) * 68719476736 = (140724945 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS004G013082P04AtanRatio) = q11EdgeS004G013082P04AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS004G013082P04AtanH0 : Rat := ((116201082082162536441186591463094646930093492639173094419748154400030608209929548616447068253198091025678049415118269091769 : Rat) / (45 * 2 ^ 400))
def q11EdgeS004G013082P04AtanH1 : Rat := ((32039724922616428605825904965895325701254700931213036416494125199637423607316427461184837627159591 : Rat) / (45 * 2 ^ 320))
def q11EdgeS004G013082P04AtanH2 : Rat := ((15901575951478569542890876904660508295618625309923812476637741023711087609 : Rat) / (45 * 2 ^ 240))
def q11EdgeS004G013082P04AtanH3 : Rat := ((13153471833898643236042023293079317870204690882525 : Rat) / (63 * 2 ^ 160))
def q11EdgeS004G013082P04AtanH4 : Rat := ((1208921671679416980689317 : Rat) / (9 * 2 ^ 80))
def q11EdgeS004G013082P04AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS004G013082P04AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS004G013082P04AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS004G013082P04AtanP1 : Rat := ((5069698592681576161 : Rat) / (1 * 2 ^ 80))
def q11EdgeS004G013082P04AtanP2 : Rat := ((25701843820637553871989476687243497921 : Rat) / (1 * 2 ^ 160))
def q11EdgeS004G013082P04AtanP3 : Rat := ((130300601446807871449040914740636458724139048217206661281 : Rat) / (1 * 2 ^ 240))
def q11EdgeS004G013082P04AtanP4 : Rat := ((660584775780444812489826079937815513778485157392826371383384226691531322241 : Rat) / (1 * 2 ^ 320))
def q11EdgeS004G013082P04AtanP5 : Rat := ((3348965708120995602504856645954803268880238218934692763874095473400112443105463634496274696801 : Rat) / (1 * 2 ^ 400))
def q11EdgeS004G013082P04AtanP6 : Rat := ((16978246737399869562318818117412050804484352106671443178992075690485908985560975351253119281742334680839064560961 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS004G013082P04AtanH6_exact : hsum (-q11EdgeS004G013082P04AtanDown ^ 2) 6 0 = q11EdgeS004G013082P04AtanH6 := by
  have hBridge1 : q11EdgeS004G013082P04AtanDown = N3.frac (2251599119) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (2251599119 : Int) * (2251599119 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (5069698592681576161 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G013082P04AtanDown * q11EdgeS004G013082P04AtanDown) = N3.frac (5069698592681576161) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G013082P04AtanDown ^ 2) = (q11EdgeS004G013082P04AtanDown * q11EdgeS004G013082P04AtanDown) := pow_two q11EdgeS004G013082P04AtanDown
  have hBridge8 : (q11EdgeS004G013082P04AtanDown ^ 2) = N3.frac (5069698592681576161) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G013082P04AtanDown ^ 2)) = N3.frac (-5069698592681576161) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (5069698592681576161) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G013082P04AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS004G013082P04AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS004G013082P04AtanH5_exact : hsum (-q11EdgeS004G013082P04AtanDown ^ 2) 5 1 = q11EdgeS004G013082P04AtanH5 := by
  have hBridge1 : q11EdgeS004G013082P04AtanDown = N3.frac (2251599119) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (2251599119 : Int) * (2251599119 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (5069698592681576161 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G013082P04AtanDown * q11EdgeS004G013082P04AtanDown) = N3.frac (5069698592681576161) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G013082P04AtanDown ^ 2) = (q11EdgeS004G013082P04AtanDown * q11EdgeS004G013082P04AtanDown) := pow_two q11EdgeS004G013082P04AtanDown
  have hBridge8 : (q11EdgeS004G013082P04AtanDown ^ 2) = N3.frac (5069698592681576161) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G013082P04AtanDown ^ 2)) = N3.frac (-5069698592681576161) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (5069698592681576161) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G013082P04AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G013082P04AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-5069698592681576161 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS004G013082P04AtanDown ^ 2)) * q11EdgeS004G013082P04AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS004G013082P04AtanDown ^ 2)) * q11EdgeS004G013082P04AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS004G013082P04AtanDown ^ 2)) * q11EdgeS004G013082P04AtanH6)) = q11EdgeS004G013082P04AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G013082P04AtanDown ^ 2) 5 0 q11EdgeS004G013082P04AtanH6 q11EdgeS004G013082P04AtanH5 q11EdgeS004G013082P04AtanH6_exact hBridge33
private theorem root158SharedFracBridge_346914cfd30690d1 : q11EdgeS004G013082P04AtanH4 = N3.frac (1208921671679416980689317) (((9 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS004G013082P04AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G013082P04AtanH4_exact : hsum (-q11EdgeS004G013082P04AtanDown ^ 2) 4 2 = q11EdgeS004G013082P04AtanH4 := by
  have hBridge1 : q11EdgeS004G013082P04AtanDown = N3.frac (2251599119) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (2251599119 : Int) * (2251599119 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (5069698592681576161 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G013082P04AtanDown * q11EdgeS004G013082P04AtanDown) = N3.frac (5069698592681576161) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G013082P04AtanDown ^ 2) = (q11EdgeS004G013082P04AtanDown * q11EdgeS004G013082P04AtanDown) := pow_two q11EdgeS004G013082P04AtanDown
  have hBridge8 : (q11EdgeS004G013082P04AtanDown ^ 2) = N3.frac (5069698592681576161) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G013082P04AtanDown ^ 2)) = N3.frac (-5069698592681576161) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (5069698592681576161) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G013082P04AtanH4 = N3.frac (1208921671679416980689317) (((9 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_346914cfd30690d1
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G013082P04AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt23 : (-5069698592681576161 : Int) * (1 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (-460881690243779651 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS004G013082P04AtanDown ^ 2)) * q11EdgeS004G013082P04AtanH5) = N3.frac (-460881690243779651) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt27 : (((9 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt28 : ((1 : Int) * ((1 * 2 ^ 80 : Nat) : Int) + (-460881690243779651 : Int) * 9) * (((9 * 2 ^ 80 : Nat) : Int) : Int) = (1208921671679416980689317 : Int) * 9 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS004G013082P04AtanDown ^ 2)) * q11EdgeS004G013082P04AtanH5)) = N3.frac (1208921671679416980689317) (((9 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((9 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt31 : (((9 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt32 : (1208921671679416980689317 : Int) * ((9 * 2 ^ 80 : Nat) : Int) = (1208921671679416980689317 : Int) * ((9 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS004G013082P04AtanDown ^ 2)) * q11EdgeS004G013082P04AtanH5)) = q11EdgeS004G013082P04AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G013082P04AtanDown ^ 2) 4 1 q11EdgeS004G013082P04AtanH5 q11EdgeS004G013082P04AtanH4 q11EdgeS004G013082P04AtanH5_exact hBridge33
private theorem root158SharedFracBridge_c60f50562e690eab : q11EdgeS004G013082P04AtanH3 = N3.frac (13153471833898643236042023293079317870204690882525) (((63 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS004G013082P04AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G013082P04AtanH3_exact : hsum (-q11EdgeS004G013082P04AtanDown ^ 2) 3 3 = q11EdgeS004G013082P04AtanH3 := by
  have hBridge1 : q11EdgeS004G013082P04AtanDown = N3.frac (2251599119) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (2251599119 : Int) * (2251599119 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (5069698592681576161 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G013082P04AtanDown * q11EdgeS004G013082P04AtanDown) = N3.frac (5069698592681576161) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G013082P04AtanDown ^ 2) = (q11EdgeS004G013082P04AtanDown * q11EdgeS004G013082P04AtanDown) := pow_two q11EdgeS004G013082P04AtanDown
  have hBridge8 : (q11EdgeS004G013082P04AtanDown ^ 2) = N3.frac (5069698592681576161) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G013082P04AtanDown ^ 2)) = N3.frac (-5069698592681576161) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (5069698592681576161) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G013082P04AtanH3 = N3.frac (13153471833898643236042023293079317870204690882525) (((63 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_c60f50562e690eab
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G013082P04AtanH4 = N3.frac (1208921671679416980689317) (((9 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_346914cfd30690d1
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((9 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt22 : (((9 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt23 : (-5069698592681576161 : Int) * (1208921671679416980689317 : Int) * (((9 * 2 ^ 160 : Nat) : Int) : Int) = (-6128868497575398734314481032758099814572037 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((9 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G013082P04AtanDown ^ 2)) * q11EdgeS004G013082P04AtanH4) = N3.frac (-6128868497575398734314481032758099814572037) (((9 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((9 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt27 : (((63 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt28 : ((1 : Int) * ((9 * 2 ^ 160 : Nat) : Int) + (-6128868497575398734314481032758099814572037 : Int) * 7) * (((63 * 2 ^ 160 : Nat) : Int) : Int) = (13153471833898643236042023293079317870204690882525 : Int) * 7 * ((9 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS004G013082P04AtanDown ^ 2)) * q11EdgeS004G013082P04AtanH4)) = N3.frac (13153471833898643236042023293079317870204690882525) (((63 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((63 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt31 : (((63 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt32 : (13153471833898643236042023293079317870204690882525 : Int) * ((63 * 2 ^ 160 : Nat) : Int) = (13153471833898643236042023293079317870204690882525 : Int) * ((63 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS004G013082P04AtanDown ^ 2)) * q11EdgeS004G013082P04AtanH4)) = q11EdgeS004G013082P04AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G013082P04AtanDown ^ 2) 3 2 q11EdgeS004G013082P04AtanH4 q11EdgeS004G013082P04AtanH3 q11EdgeS004G013082P04AtanH4_exact hBridge33
private theorem root158SharedFracBridge_b505e72656687048 : q11EdgeS004G013082P04AtanH2 = N3.frac (15901575951478569542890876904660508295618625309923812476637741023711087609) (((45 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS004G013082P04AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G013082P04AtanH2_exact : hsum (-q11EdgeS004G013082P04AtanDown ^ 2) 2 4 = q11EdgeS004G013082P04AtanH2 := by
  have hBridge1 : q11EdgeS004G013082P04AtanDown = N3.frac (2251599119) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (2251599119 : Int) * (2251599119 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (5069698592681576161 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G013082P04AtanDown * q11EdgeS004G013082P04AtanDown) = N3.frac (5069698592681576161) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G013082P04AtanDown ^ 2) = (q11EdgeS004G013082P04AtanDown * q11EdgeS004G013082P04AtanDown) := pow_two q11EdgeS004G013082P04AtanDown
  have hBridge8 : (q11EdgeS004G013082P04AtanDown ^ 2) = N3.frac (5069698592681576161) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G013082P04AtanDown ^ 2)) = N3.frac (-5069698592681576161) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (5069698592681576161) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G013082P04AtanH2 = N3.frac (15901575951478569542890876904660508295618625309923812476637741023711087609) (((45 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_b505e72656687048
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G013082P04AtanH3 = N3.frac (13153471833898643236042023293079317870204690882525) (((63 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_c60f50562e690eab
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((63 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt22 : (((9 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt23 : (-5069698592681576161 : Int) * (13153471833898643236042023293079317870204690882525 : Int) * (((9 * 2 ^ 240 : Nat) : Int) : Int) = (-9526305377884671760120405151669365745952391351629291342957584498075 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((63 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G013082P04AtanDown ^ 2)) * q11EdgeS004G013082P04AtanH3) = N3.frac (-9526305377884671760120405151669365745952391351629291342957584498075) (((9 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((9 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt27 : (((45 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 44)
  have hInt28 : ((1 : Int) * ((9 * 2 ^ 240 : Nat) : Int) + (-9526305377884671760120405151669365745952391351629291342957584498075 : Int) * 5) * (((45 * 2 ^ 240 : Nat) : Int) : Int) = (15901575951478569542890876904660508295618625309923812476637741023711087609 : Int) * 5 * ((9 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS004G013082P04AtanDown ^ 2)) * q11EdgeS004G013082P04AtanH3)) = N3.frac (15901575951478569542890876904660508295618625309923812476637741023711087609) (((45 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((45 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 44)
  have hInt31 : (((45 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 44)
  have hInt32 : (15901575951478569542890876904660508295618625309923812476637741023711087609 : Int) * ((45 * 2 ^ 240 : Nat) : Int) = (15901575951478569542890876904660508295618625309923812476637741023711087609 : Int) * ((45 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS004G013082P04AtanDown ^ 2)) * q11EdgeS004G013082P04AtanH3)) = q11EdgeS004G013082P04AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G013082P04AtanDown ^ 2) 2 3 q11EdgeS004G013082P04AtanH3 q11EdgeS004G013082P04AtanH2 q11EdgeS004G013082P04AtanH3_exact hBridge33
private theorem root158SharedFracBridge_4d13cff183ee376b : q11EdgeS004G013082P04AtanH1 = N3.frac (32039724922616428605825904965895325701254700931213036416494125199637423607316427461184837627159591) (((45 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS004G013082P04AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G013082P04AtanH1_exact : hsum (-q11EdgeS004G013082P04AtanDown ^ 2) 1 5 = q11EdgeS004G013082P04AtanH1 := by
  have hBridge1 : q11EdgeS004G013082P04AtanDown = N3.frac (2251599119) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (2251599119 : Int) * (2251599119 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (5069698592681576161 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G013082P04AtanDown * q11EdgeS004G013082P04AtanDown) = N3.frac (5069698592681576161) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G013082P04AtanDown ^ 2) = (q11EdgeS004G013082P04AtanDown * q11EdgeS004G013082P04AtanDown) := pow_two q11EdgeS004G013082P04AtanDown
  have hBridge8 : (q11EdgeS004G013082P04AtanDown ^ 2) = N3.frac (5069698592681576161) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G013082P04AtanDown ^ 2)) = N3.frac (-5069698592681576161) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (5069698592681576161) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G013082P04AtanH1 = N3.frac (32039724922616428605825904965895325701254700931213036416494125199637423607316427461184837627159591) (((45 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_4d13cff183ee376b
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G013082P04AtanH2 = N3.frac (15901575951478569542890876904660508295618625309923812476637741023711087609) (((45 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_b505e72656687048
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((45 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 44)
  have hInt22 : (((45 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 44)
  have hInt23 : (-5069698592681576161 : Int) * (15901575951478569542890876904660508295618625309923812476637741023711087609 : Int) * (((45 * 2 ^ 320 : Nat) : Int) : Int) = (-80616197222630099420626647956017785866904136755132711498917695872279393180789159593676889049 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((45 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G013082P04AtanDown ^ 2)) * q11EdgeS004G013082P04AtanH2) = N3.frac (-80616197222630099420626647956017785866904136755132711498917695872279393180789159593676889049) (((45 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((45 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 44)
  have hInt27 : (((45 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 44)
  have hInt28 : ((1 : Int) * ((45 * 2 ^ 320 : Nat) : Int) + (-80616197222630099420626647956017785866904136755132711498917695872279393180789159593676889049 : Int) * 3) * (((45 * 2 ^ 320 : Nat) : Int) : Int) = (32039724922616428605825904965895325701254700931213036416494125199637423607316427461184837627159591 : Int) * 3 * ((45 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS004G013082P04AtanDown ^ 2)) * q11EdgeS004G013082P04AtanH2)) = N3.frac (32039724922616428605825904965895325701254700931213036416494125199637423607316427461184837627159591) (((45 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((45 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 44)
  have hInt31 : (((45 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 44)
  have hInt32 : (32039724922616428605825904965895325701254700931213036416494125199637423607316427461184837627159591 : Int) * ((45 * 2 ^ 320 : Nat) : Int) = (32039724922616428605825904965895325701254700931213036416494125199637423607316427461184837627159591 : Int) * ((45 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS004G013082P04AtanDown ^ 2)) * q11EdgeS004G013082P04AtanH2)) = q11EdgeS004G013082P04AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G013082P04AtanDown ^ 2) 1 4 q11EdgeS004G013082P04AtanH2 q11EdgeS004G013082P04AtanH1 q11EdgeS004G013082P04AtanH2_exact hBridge33
private theorem root158SharedFracBridge_9a7586c78d1ae33c : q11EdgeS004G013082P04AtanH0 = N3.frac (116201082082162536441186591463094646930093492639173094419748154400030608209929548616447068253198091025678049415118269091769) (((45 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS004G013082P04AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G013082P04AtanH0_exact : hsum (-q11EdgeS004G013082P04AtanDown ^ 2) 0 6 = q11EdgeS004G013082P04AtanH0 := by
  have hBridge1 : q11EdgeS004G013082P04AtanDown = N3.frac (2251599119) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (2251599119 : Int) * (2251599119 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (5069698592681576161 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G013082P04AtanDown * q11EdgeS004G013082P04AtanDown) = N3.frac (5069698592681576161) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G013082P04AtanDown ^ 2) = (q11EdgeS004G013082P04AtanDown * q11EdgeS004G013082P04AtanDown) := pow_two q11EdgeS004G013082P04AtanDown
  have hBridge8 : (q11EdgeS004G013082P04AtanDown ^ 2) = N3.frac (5069698592681576161) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G013082P04AtanDown ^ 2)) = N3.frac (-5069698592681576161) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (5069698592681576161) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G013082P04AtanH0 = N3.frac (116201082082162536441186591463094646930093492639173094419748154400030608209929548616447068253198091025678049415118269091769) (((45 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_9a7586c78d1ae33c
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G013082P04AtanH1 = N3.frac (32039724922616428605825904965895325701254700931213036416494125199637423607316427461184837627159591) (((45 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_4d13cff183ee376b
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((45 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 44)
  have hInt22 : (((45 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 44)
  have hInt23 : (-5069698592681576161 : Int) * (32039724922616428605825904965895325701254700931213036416494125199637423607316427461184837627159591 : Int) * (((45 * 2 ^ 400 : Nat) : Int) : Int) = (-162431748350093329771277040887414743268038141963657631516644298534780828305141886972644408111388937593323655368110151 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((45 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G013082P04AtanDown ^ 2)) * q11EdgeS004G013082P04AtanH1) = N3.frac (-162431748350093329771277040887414743268038141963657631516644298534780828305141886972644408111388937593323655368110151) (((45 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((45 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 44)
  have hInt27 : (((45 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 44)
  have hInt28 : ((1 : Int) * ((45 * 2 ^ 400 : Nat) : Int) + (-162431748350093329771277040887414743268038141963657631516644298534780828305141886972644408111388937593323655368110151 : Int) * 1) * (((45 * 2 ^ 400 : Nat) : Int) : Int) = (116201082082162536441186591463094646930093492639173094419748154400030608209929548616447068253198091025678049415118269091769 : Int) * 1 * ((45 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS004G013082P04AtanDown ^ 2)) * q11EdgeS004G013082P04AtanH1)) = N3.frac (116201082082162536441186591463094646930093492639173094419748154400030608209929548616447068253198091025678049415118269091769) (((45 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((45 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 44)
  have hInt31 : (((45 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 44)
  have hInt32 : (116201082082162536441186591463094646930093492639173094419748154400030608209929548616447068253198091025678049415118269091769 : Int) * ((45 * 2 ^ 400 : Nat) : Int) = (116201082082162536441186591463094646930093492639173094419748154400030608209929548616447068253198091025678049415118269091769 : Int) * ((45 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS004G013082P04AtanDown ^ 2)) * q11EdgeS004G013082P04AtanH1)) = q11EdgeS004G013082P04AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G013082P04AtanDown ^ 2) 0 5 q11EdgeS004G013082P04AtanH1 q11EdgeS004G013082P04AtanH0 q11EdgeS004G013082P04AtanH1_exact hBridge33
theorem q11EdgeS004G013082P04AtanP0_exact : (q11EdgeS004G013082P04AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS004G013082P04AtanP0 := by
  have hBridge1 : q11EdgeS004G013082P04AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS004G013082P04AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_0d5592cbaa0c711c : q11EdgeS004G013082P04AtanP1 = N3.frac (5069698592681576161) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS004G013082P04AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G013082P04AtanP1_exact : (q11EdgeS004G013082P04AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS004G013082P04AtanP1 := by
  have hBridge1 : q11EdgeS004G013082P04AtanP1 = N3.frac (5069698592681576161) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_0d5592cbaa0c711c
  have hBridge2 : q11EdgeS004G013082P04AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS004G013082P04AtanDown = N3.frac (2251599119) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (2251599119 : Int) * (2251599119 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (5069698592681576161 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G013082P04AtanDown * q11EdgeS004G013082P04AtanDown) = N3.frac (5069698592681576161) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G013082P04AtanDown ^ 2) = (q11EdgeS004G013082P04AtanDown * q11EdgeS004G013082P04AtanDown) := pow_two q11EdgeS004G013082P04AtanDown
  have hBridge10 : (q11EdgeS004G013082P04AtanDown ^ 2) = N3.frac (5069698592681576161) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (5069698592681576161 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (5069698592681576161 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G013082P04AtanP0 * (q11EdgeS004G013082P04AtanDown ^ 2)) = N3.frac (5069698592681576161) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (5069698592681576161 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (5069698592681576161 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G013082P04AtanP0 * (q11EdgeS004G013082P04AtanDown ^ 2)) = q11EdgeS004G013082P04AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G013082P04AtanDown ^ 2) 0 q11EdgeS004G013082P04AtanP0 q11EdgeS004G013082P04AtanP1 q11EdgeS004G013082P04AtanP0_exact hBridge19
private theorem root158SharedFracBridge_1116c68eeb44dc00 : q11EdgeS004G013082P04AtanP2 = N3.frac (25701843820637553871989476687243497921) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS004G013082P04AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G013082P04AtanP2_exact : (q11EdgeS004G013082P04AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS004G013082P04AtanP2 := by
  have hBridge1 : q11EdgeS004G013082P04AtanP2 = N3.frac (25701843820637553871989476687243497921) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_1116c68eeb44dc00
  have hBridge2 : q11EdgeS004G013082P04AtanP1 = N3.frac (5069698592681576161) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_0d5592cbaa0c711c
  have hBridge3 : q11EdgeS004G013082P04AtanDown = N3.frac (2251599119) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (2251599119 : Int) * (2251599119 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (5069698592681576161 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G013082P04AtanDown * q11EdgeS004G013082P04AtanDown) = N3.frac (5069698592681576161) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G013082P04AtanDown ^ 2) = (q11EdgeS004G013082P04AtanDown * q11EdgeS004G013082P04AtanDown) := pow_two q11EdgeS004G013082P04AtanDown
  have hBridge10 : (q11EdgeS004G013082P04AtanDown ^ 2) = N3.frac (5069698592681576161) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (5069698592681576161 : Int) * (5069698592681576161 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (25701843820637553871989476687243497921 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G013082P04AtanP1 * (q11EdgeS004G013082P04AtanDown ^ 2)) = N3.frac (25701843820637553871989476687243497921) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (25701843820637553871989476687243497921 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (25701843820637553871989476687243497921 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G013082P04AtanP1 * (q11EdgeS004G013082P04AtanDown ^ 2)) = q11EdgeS004G013082P04AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G013082P04AtanDown ^ 2) 1 q11EdgeS004G013082P04AtanP1 q11EdgeS004G013082P04AtanP2 q11EdgeS004G013082P04AtanP1_exact hBridge19
private theorem root158SharedFracBridge_cab3210865c45c63 : q11EdgeS004G013082P04AtanP3 = N3.frac (130300601446807871449040914740636458724139048217206661281) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS004G013082P04AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G013082P04AtanP3_exact : (q11EdgeS004G013082P04AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS004G013082P04AtanP3 := by
  have hBridge1 : q11EdgeS004G013082P04AtanP3 = N3.frac (130300601446807871449040914740636458724139048217206661281) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_cab3210865c45c63
  have hBridge2 : q11EdgeS004G013082P04AtanP2 = N3.frac (25701843820637553871989476687243497921) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_1116c68eeb44dc00
  have hBridge3 : q11EdgeS004G013082P04AtanDown = N3.frac (2251599119) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (2251599119 : Int) * (2251599119 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (5069698592681576161 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G013082P04AtanDown * q11EdgeS004G013082P04AtanDown) = N3.frac (5069698592681576161) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G013082P04AtanDown ^ 2) = (q11EdgeS004G013082P04AtanDown * q11EdgeS004G013082P04AtanDown) := pow_two q11EdgeS004G013082P04AtanDown
  have hBridge10 : (q11EdgeS004G013082P04AtanDown ^ 2) = N3.frac (5069698592681576161) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (25701843820637553871989476687243497921 : Int) * (5069698592681576161 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (130300601446807871449040914740636458724139048217206661281 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G013082P04AtanP2 * (q11EdgeS004G013082P04AtanDown ^ 2)) = N3.frac (130300601446807871449040914740636458724139048217206661281) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (130300601446807871449040914740636458724139048217206661281 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (130300601446807871449040914740636458724139048217206661281 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G013082P04AtanP2 * (q11EdgeS004G013082P04AtanDown ^ 2)) = q11EdgeS004G013082P04AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G013082P04AtanDown ^ 2) 2 q11EdgeS004G013082P04AtanP2 q11EdgeS004G013082P04AtanP3 q11EdgeS004G013082P04AtanP2_exact hBridge19
private theorem root158SharedFracBridge_e9ba8a6fec299ef7 : q11EdgeS004G013082P04AtanP4 = N3.frac (660584775780444812489826079937815513778485157392826371383384226691531322241) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS004G013082P04AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G013082P04AtanP4_exact : (q11EdgeS004G013082P04AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS004G013082P04AtanP4 := by
  have hBridge1 : q11EdgeS004G013082P04AtanP4 = N3.frac (660584775780444812489826079937815513778485157392826371383384226691531322241) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_e9ba8a6fec299ef7
  have hBridge2 : q11EdgeS004G013082P04AtanP3 = N3.frac (130300601446807871449040914740636458724139048217206661281) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_cab3210865c45c63
  have hBridge3 : q11EdgeS004G013082P04AtanDown = N3.frac (2251599119) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (2251599119 : Int) * (2251599119 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (5069698592681576161 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G013082P04AtanDown * q11EdgeS004G013082P04AtanDown) = N3.frac (5069698592681576161) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G013082P04AtanDown ^ 2) = (q11EdgeS004G013082P04AtanDown * q11EdgeS004G013082P04AtanDown) := pow_two q11EdgeS004G013082P04AtanDown
  have hBridge10 : (q11EdgeS004G013082P04AtanDown ^ 2) = N3.frac (5069698592681576161) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (130300601446807871449040914740636458724139048217206661281 : Int) * (5069698592681576161 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (660584775780444812489826079937815513778485157392826371383384226691531322241 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G013082P04AtanP3 * (q11EdgeS004G013082P04AtanDown ^ 2)) = N3.frac (660584775780444812489826079937815513778485157392826371383384226691531322241) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (660584775780444812489826079937815513778485157392826371383384226691531322241 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (660584775780444812489826079937815513778485157392826371383384226691531322241 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G013082P04AtanP3 * (q11EdgeS004G013082P04AtanDown ^ 2)) = q11EdgeS004G013082P04AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G013082P04AtanDown ^ 2) 3 q11EdgeS004G013082P04AtanP3 q11EdgeS004G013082P04AtanP4 q11EdgeS004G013082P04AtanP3_exact hBridge19
private theorem root158SharedFracBridge_95387243ed9d8c17 : q11EdgeS004G013082P04AtanP5 = N3.frac (3348965708120995602504856645954803268880238218934692763874095473400112443105463634496274696801) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS004G013082P04AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G013082P04AtanP5_exact : (q11EdgeS004G013082P04AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS004G013082P04AtanP5 := by
  have hBridge1 : q11EdgeS004G013082P04AtanP5 = N3.frac (3348965708120995602504856645954803268880238218934692763874095473400112443105463634496274696801) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_95387243ed9d8c17
  have hBridge2 : q11EdgeS004G013082P04AtanP4 = N3.frac (660584775780444812489826079937815513778485157392826371383384226691531322241) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_e9ba8a6fec299ef7
  have hBridge3 : q11EdgeS004G013082P04AtanDown = N3.frac (2251599119) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (2251599119 : Int) * (2251599119 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (5069698592681576161 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G013082P04AtanDown * q11EdgeS004G013082P04AtanDown) = N3.frac (5069698592681576161) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G013082P04AtanDown ^ 2) = (q11EdgeS004G013082P04AtanDown * q11EdgeS004G013082P04AtanDown) := pow_two q11EdgeS004G013082P04AtanDown
  have hBridge10 : (q11EdgeS004G013082P04AtanDown ^ 2) = N3.frac (5069698592681576161) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (660584775780444812489826079937815513778485157392826371383384226691531322241 : Int) * (5069698592681576161 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (3348965708120995602504856645954803268880238218934692763874095473400112443105463634496274696801 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G013082P04AtanP4 * (q11EdgeS004G013082P04AtanDown ^ 2)) = N3.frac (3348965708120995602504856645954803268880238218934692763874095473400112443105463634496274696801) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (3348965708120995602504856645954803268880238218934692763874095473400112443105463634496274696801 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (3348965708120995602504856645954803268880238218934692763874095473400112443105463634496274696801 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G013082P04AtanP4 * (q11EdgeS004G013082P04AtanDown ^ 2)) = q11EdgeS004G013082P04AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G013082P04AtanDown ^ 2) 4 q11EdgeS004G013082P04AtanP4 q11EdgeS004G013082P04AtanP5 q11EdgeS004G013082P04AtanP4_exact hBridge19
private theorem root158SharedFracBridge_90cab511726f475a : q11EdgeS004G013082P04AtanP6 = N3.frac (16978246737399869562318818117412050804484352106671443178992075690485908985560975351253119281742334680839064560961) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS004G013082P04AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G013082P04AtanP6_exact : (q11EdgeS004G013082P04AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS004G013082P04AtanP6 := by
  have hBridge1 : q11EdgeS004G013082P04AtanP6 = N3.frac (16978246737399869562318818117412050804484352106671443178992075690485908985560975351253119281742334680839064560961) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_90cab511726f475a
  have hBridge2 : q11EdgeS004G013082P04AtanP5 = N3.frac (3348965708120995602504856645954803268880238218934692763874095473400112443105463634496274696801) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_95387243ed9d8c17
  have hBridge3 : q11EdgeS004G013082P04AtanDown = N3.frac (2251599119) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (2251599119 : Int) * (2251599119 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (5069698592681576161 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G013082P04AtanDown * q11EdgeS004G013082P04AtanDown) = N3.frac (5069698592681576161) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G013082P04AtanDown ^ 2) = (q11EdgeS004G013082P04AtanDown * q11EdgeS004G013082P04AtanDown) := pow_two q11EdgeS004G013082P04AtanDown
  have hBridge10 : (q11EdgeS004G013082P04AtanDown ^ 2) = N3.frac (5069698592681576161) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (3348965708120995602504856645954803268880238218934692763874095473400112443105463634496274696801 : Int) * (5069698592681576161 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (16978246737399869562318818117412050804484352106671443178992075690485908985560975351253119281742334680839064560961 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G013082P04AtanP5 * (q11EdgeS004G013082P04AtanDown ^ 2)) = N3.frac (16978246737399869562318818117412050804484352106671443178992075690485908985560975351253119281742334680839064560961) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (16978246737399869562318818117412050804484352106671443178992075690485908985560975351253119281742334680839064560961 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (16978246737399869562318818117412050804484352106671443178992075690485908985560975351253119281742334680839064560961 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G013082P04AtanP5 * (q11EdgeS004G013082P04AtanDown ^ 2)) = q11EdgeS004G013082P04AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G013082P04AtanDown ^ 2) 5 q11EdgeS004G013082P04AtanP5 q11EdgeS004G013082P04AtanP6 q11EdgeS004G013082P04AtanP5_exact hBridge19
def q11EdgeS004G013082P04AtanSeries : QI := ⟨((4111916129249855614882163303004004375090009090613788535702991836753898059488792064178483005888324749846540075323641853393486227796145409911356386470869114013 : Rat) / (585 * 2 ^ 520)), ((4111916131076078516817018758362242195057497027952077600038982285765598503288395271437439478599227761283724720746964557701011971755802189918295195326894269283 : Rat) / (585 * 2 ^ 520))⟩
def q11EdgeS004G013082P04AtanShifted : QI := ⟨((89177577007957592706023725005754121313484435855248239606894705875394148022599975556001510640986729945242432234972394438955398129736525929219939853307532515566005162940512269 : Rat) / (55789947509765625 * 2 ^ 520)), ((17835515401626350978795206899400382542909283676807353544631567599378138710889919346907980500653986564584890738916414887883364494474558621569825620776442230682498401653866903 : Rat) / (11157989501953125 * 2 ^ 520))⟩
def q11EdgeS004G013082P04AtanPositive : QI := ⟨((42323894932037277410744971354795457604959372982756092060271763119252035715563851179348138844021045517198685432506580162532815285940329937929145215531648533326553337910148713 : Rat) / (11157989501953125 * 2 ^ 520)), ((211619474660360549242634633018034700922837705428891061169645315516224320560592739800447205217836797770978805124147907779092135127445228189045110375772592781947352129199458291 : Rat) / (55789947509765625 * 2 ^ 520))⟩
def q11EdgeS004G013082P04AtanValue : QI := ⟨((1215071292919 : Rat) / 1099511627776), ((1215071292921 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_22e558b901abb62a : q11EdgeS004G013082P04AtanSeries.lo = N3.frac (4111916129249855614882163303004004375090009090613788535702991836753898059488792064178483005888324749846540075323641853393486227796145409911356386470869114013) (((585 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G013082P04AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_680fb17218af5206 : q11EdgeS004G013082P04AtanSeries.hi = N3.frac (4111916131076078516817018758362242195057497027952077600038982285765598503288395271437439478599227761283724720746964557701011971755802189918295195326894269283) (((585 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G013082P04AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G013082P04AtanSeries_exact : atser q11EdgeS004G013082P04AtanRatio = q11EdgeS004G013082P04AtanSeries := by
  refine q11Atser082_exact q11EdgeS004G013082P04AtanRatio q11EdgeS004G013082P04AtanDown q11EdgeS004G013082P04AtanUp q11EdgeS004G013082P04AtanH0 q11EdgeS004G013082P04AtanP6 q11EdgeS004G013082P04AtanSeries
    q11EdgeS004G013082P04AtanDown_exact q11EdgeS004G013082P04AtanUp_exact q11EdgeS004G013082P04AtanH0_exact q11EdgeS004G013082P04AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G013082P04AtanDown = N3.frac (2251599119) (1099511627776) := rfl
  have hBridge5 : q11EdgeS004G013082P04AtanUp = N3.frac (140724945) (68719476736) := rfl
  have hBridge6 : q11EdgeS004G013082P04AtanH0 = N3.frac (116201082082162536441186591463094646930093492639173094419748154400030608209929548616447068253198091025678049415118269091769) (((45 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_9a7586c78d1ae33c
  have hBridge7 : q11EdgeS004G013082P04AtanP6 = N3.frac (16978246737399869562318818117412050804484352106671443178992075690485908985560975351253119281742334680839064560961) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_90cab511726f475a
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt10 : (0 : Int) * 1099511627776 ≤ (2251599119 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2251599119 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS004G013082P04AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((45 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 44)
  have hInt14 : (((45 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 44)
  have hInt15 : (2251599119 : Int) * (116201082082162536441186591463094646930093492639173094419748154400030608209929548616447068253198091025678049415118269091769 : Int) * (((45 * 2 ^ 440 : Nat) : Int) : Int) = (261638254043043852665781124652916828041414562613995124284008760648984891018511538716859887789033690685898502440718759967832010551511 : Int) * 1099511627776 * ((45 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS004G013082P04AtanDown * q11EdgeS004G013082P04AtanH0) = N3.frac (261638254043043852665781124652916828041414562613995124284008760648984891018511538716859887789033690685898502440718759967832010551511) (((45 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (2251599119 : Int) * (16978246737399869562318818117412050804484352106671443178992075690485908985560975351253119281742334680839064560961 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (38228205396094170657231966470286212151360208452667215484277116932679389353803275821662238920772953552380383946243909393359 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS004G013082P04AtanDown * q11EdgeS004G013082P04AtanP6) = N3.frac (38228205396094170657231966470286212151360208452667215484277116932679389353803275821662238920772953552380383946243909393359) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (38228205396094170657231966470286212151360208452667215484277116932679389353803275821662238920772953552380383946243909393359 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (38228205396094170657231966470286212151360208452667215484277116932679389353803275821662238920772953552380383946243909393359 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS004G013082P04AtanDown * q11EdgeS004G013082P04AtanP6) / (13 : Rat)) = N3.frac (38228205396094170657231966470286212151360208452667215484277116932679389353803275821662238920772953552380383946243909393359) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((45 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 44)
  have hInt30 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((585 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 585 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 584)
  have hInt32 : ((261638254043043852665781124652916828041414562613995124284008760648984891018511538716859887789033690685898502440718759967832010551511 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (38228205396094170657231966470286212151360208452667215484277116932679389353803275821662238920772953552380383946243909393359 : Int) * ((45 * 2 ^ 440 : Nat) : Int)) * (((585 * 2 ^ 520 : Nat) : Int) : Int) = (4111916129249855614882163303004004375090009090613788535702991836753898059488792064178483005888324749846540075323641853393486227796145409911356386470869114013 : Int) * ((45 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS004G013082P04AtanDown * q11EdgeS004G013082P04AtanH0) - ((q11EdgeS004G013082P04AtanDown * q11EdgeS004G013082P04AtanP6) / (13 : Rat))) = N3.frac (4111916129249855614882163303004004375090009090613788535702991836753898059488792064178483005888324749846540075323641853393486227796145409911356386470869114013) (((585 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((45 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 44)
  have hInt35 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((585 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 585 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 584)
  have hInt37 : ((261638254043043852665781124652916828041414562613995124284008760648984891018511538716859887789033690685898502440718759967832010551511 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (38228205396094170657231966470286212151360208452667215484277116932679389353803275821662238920772953552380383946243909393359 : Int) * ((45 * 2 ^ 440 : Nat) : Int)) * (((585 * 2 ^ 520 : Nat) : Int) : Int) = (4111916129249855614882163303004007815628494739089147686579974162512991681907552804227876590828848690991581917618465802994989097361965124145911548422714516323 : Int) * ((45 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS004G013082P04AtanDown * q11EdgeS004G013082P04AtanH0) + ((q11EdgeS004G013082P04AtanDown * q11EdgeS004G013082P04AtanP6) / (13 : Rat))) = N3.frac (4111916129249855614882163303004007815628494739089147686579974162512991681907552804227876590828848690991581917618465802994989097361965124145911548422714516323) (((585 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((140724945 : Int) * 1099511627776 - (2251599119 : Int) * 68719476736) * (1099511627776 : Int) = (1 : Int) * 68719476736 * 1099511627776 := rfl
  have hBridge43 : (q11EdgeS004G013082P04AtanUp - q11EdgeS004G013082P04AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((585 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 585 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 584)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((585 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 585 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 584)
  have hInt47 : ((4111916129249855614882163303004007815628494739089147686579974162512991681907552804227876590828848690991581917618465802994989097361965124145911548422714516323 : Int) * 1099511627776 + (1 : Int) * ((585 * 2 ^ 520 : Nat) : Int)) * (((585 * 2 ^ 520 : Nat) : Int) : Int) = (4111916131076078516817018758362242195057497027952077600038982285765598503288395271437439478599227761283724720746964557701011971755802189918295195326894269283 : Int) * ((585 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS004G013082P04AtanDown * q11EdgeS004G013082P04AtanH0) + ((q11EdgeS004G013082P04AtanDown * q11EdgeS004G013082P04AtanP6) / (13 : Rat))) + (q11EdgeS004G013082P04AtanUp - q11EdgeS004G013082P04AtanDown)) = N3.frac (4111916131076078516817018758362242195057497027952077600038982285765598503288395271437439478599227761283724720746964557701011971755802189918295195326894269283) (((585 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS004G013082P04AtanSeries.lo = N3.frac (4111916129249855614882163303004004375090009090613788535702991836753898059488792064178483005888324749846540075323641853393486227796145409911356386470869114013) (((585 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_22e558b901abb62a
  have hBridge52 : q11EdgeS004G013082P04AtanSeries.hi = N3.frac (4111916131076078516817018758362242195057497027952077600038982285765598503288395271437439478599227761283724720746964557701011971755802189918295195326894269283) (((585 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_680fb17218af5206
  have hInt53 : (((585 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 585 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 584)
  have hInt54 : (((585 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 585 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 584)
  have hInt55 : (4111916129249855614882163303004004375090009090613788535702991836753898059488792064178483005888324749846540075323641853393486227796145409911356386470869114013 : Int) * ((585 * 2 ^ 520 : Nat) : Int) = (4111916129249855614882163303004004375090009090613788535702991836753898059488792064178483005888324749846540075323641853393486227796145409911356386470869114013 : Int) * ((585 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS004G013082P04AtanDown * q11EdgeS004G013082P04AtanH0) - ((q11EdgeS004G013082P04AtanDown * q11EdgeS004G013082P04AtanP6) / (13 : Rat))) = q11EdgeS004G013082P04AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((585 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 585 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 584)
  have hInt58 : (((585 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 585 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 584)
  have hInt59 : (4111916131076078516817018758362242195057497027952077600038982285765598503288395271437439478599227761283724720746964557701011971755802189918295195326894269283 : Int) * ((585 * 2 ^ 520 : Nat) : Int) = (4111916131076078516817018758362242195057497027952077600038982285765598503288395271437439478599227761283724720746964557701011971755802189918295195326894269283 : Int) * ((585 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS004G013082P04AtanDown * q11EdgeS004G013082P04AtanH0) + ((q11EdgeS004G013082P04AtanDown * q11EdgeS004G013082P04AtanP6) / (13 : Rat))) + (q11EdgeS004G013082P04AtanUp - q11EdgeS004G013082P04AtanDown)) = q11EdgeS004G013082P04AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_42e5a2f2986d7151 : q11EdgeS004G013082P04AtanShifted.lo = N3.frac (89177577007957592706023725005754121313484435855248239606894705875394148022599975556001510640986729945242432234972394438955398129736525929219939853307532515566005162940512269) (((55789947509765625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G013082P04AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_0f536e1f9699146f : q11EdgeS004G013082P04AtanShifted.hi = N3.frac (17835515401626350978795206899400382542909283676807353544631567599378138710889919346907980500653986564584890738916414887883364494474558621569825620776442230682498401653866903) (((11157989501953125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G013082P04AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G013082P04AtanShifted_exact : atanS q11EdgeS004G013082P04AtanReduced = q11EdgeS004G013082P04AtanShifted := by
  refine q11AtanS082_exact q11EdgeS004G013082P04AtanReduced q11EdgeS004G013082P04AtanRatio q11EdgeS004G013082P04AtanIndex q11EdgeS004G013082P04AtanSeries q11EdgeS004G013082P04AtanShifted
    q11EdgeS004G013082P04AtanIndex_exact q11EdgeS004G013082P04AtanRatio_exact q11EdgeS004G013082P04AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt4 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge5 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt4
  have hBridge6 : (atTab 2).lo = N3.frac (463647609000806116214) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : (atTab 2).hi = N3.frac (463647609000806116215) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS004G013082P04AtanSeries.lo = N3.frac (4111916129249855614882163303004004375090009090613788535702991836753898059488792064178483005888324749846540075323641853393486227796145409911356386470869114013) (((585 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_22e558b901abb62a
  have hBridge9 : q11EdgeS004G013082P04AtanSeries.hi = N3.frac (4111916131076078516817018758362242195057497027952077600038982285765598503288395271437439478599227761283724720746964557701011971755802189918295195326894269283) (((585 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_680fb17218af5206
  have hInt10 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (((585 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 585 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 584)
  have hInt12 : (((55789947509765625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55789947509765625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 55789947509765624)
  have hInt13 : ((463647609000806116214 : Int) * ((585 * 2 ^ 520 : Nat) : Int) + (4111916129249855614882163303004004375090009090613788535702991836753898059488792064178483005888324749846540075323641853393486227796145409911356386470869114013 : Int) * 1000000000000000000000) * (((55789947509765625 * 2 ^ 520 : Nat) : Int) : Int) = (89177577007957592706023725005754121313484435855248239606894705875394148022599975556001510640986729945242432234972394438955398129736525929219939853307532515566005162940512269 : Int) * 1000000000000000000000 * ((585 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge14 : ((atTab 2).lo + q11EdgeS004G013082P04AtanSeries.lo) = N3.frac (89177577007957592706023725005754121313484435855248239606894705875394148022599975556001510640986729945242432234972394438955398129736525929219939853307532515566005162940512269) (((55789947509765625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge6 hBridge8).trans (N3.add hInt10 hInt11 hInt12 hInt13)
  have hInt15 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (((585 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 585 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 584)
  have hInt17 : (((11157989501953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11157989501953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 11157989501953124)
  have hInt18 : ((463647609000806116215 : Int) * ((585 * 2 ^ 520 : Nat) : Int) + (4111916131076078516817018758362242195057497027952077600038982285765598503288395271437439478599227761283724720746964557701011971755802189918295195326894269283 : Int) * 1000000000000000000000) * (((11157989501953125 * 2 ^ 520 : Nat) : Int) : Int) = (17835515401626350978795206899400382542909283676807353544631567599378138710889919346907980500653986564584890738916414887883364494474558621569825620776442230682498401653866903 : Int) * 1000000000000000000000 * ((585 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge19 : ((atTab 2).hi + q11EdgeS004G013082P04AtanSeries.hi) = N3.frac (17835515401626350978795206899400382542909283676807353544631567599378138710889919346907980500653986564584890738916414887883364494474558621569825620776442230682498401653866903) (((11157989501953125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge7 hBridge9).trans (N3.add hInt15 hInt16 hInt17 hInt18)
  have hBridge20 : q11EdgeS004G013082P04AtanShifted.lo = N3.frac (89177577007957592706023725005754121313484435855248239606894705875394148022599975556001510640986729945242432234972394438955398129736525929219939853307532515566005162940512269) (((55789947509765625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_42e5a2f2986d7151
  have hBridge21 : q11EdgeS004G013082P04AtanShifted.hi = N3.frac (17835515401626350978795206899400382542909283676807353544631567599378138710889919346907980500653986564584890738916414887883364494474558621569825620776442230682498401653866903) (((11157989501953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_0f536e1f9699146f
  have hInt22 : (((55789947509765625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55789947509765625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 55789947509765624)
  have hInt23 : (((55789947509765625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55789947509765625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 55789947509765624)
  have hInt24 : (89177577007957592706023725005754121313484435855248239606894705875394148022599975556001510640986729945242432234972394438955398129736525929219939853307532515566005162940512269 : Int) * ((55789947509765625 * 2 ^ 520 : Nat) : Int) = (89177577007957592706023725005754121313484435855248239606894705875394148022599975556001510640986729945242432234972394438955398129736525929219939853307532515566005162940512269 : Int) * ((55789947509765625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((atTab 2).lo + q11EdgeS004G013082P04AtanSeries.lo) = q11EdgeS004G013082P04AtanShifted.lo := by simpa only [hBridge14, hBridge20] using N3.eq hInt22 hInt23 hInt24
  have hInt26 : (((11157989501953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11157989501953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 11157989501953124)
  have hInt27 : (((11157989501953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11157989501953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 11157989501953124)
  have hInt28 : (17835515401626350978795206899400382542909283676807353544631567599378138710889919346907980500653986564584890738916414887883364494474558621569825620776442230682498401653866903 : Int) * ((11157989501953125 * 2 ^ 520 : Nat) : Int) = (17835515401626350978795206899400382542909283676807353544631567599378138710889919346907980500653986564584890738916414887883364494474558621569825620776442230682498401653866903 : Int) * ((11157989501953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge29 : ((atTab 2).hi + q11EdgeS004G013082P04AtanSeries.hi) = q11EdgeS004G013082P04AtanShifted.hi := by simpa only [hBridge19, hBridge21] using N3.eq hInt26 hInt27 hInt28
  simp only [q11QIFields082, q11EdgeS004G013082P04AtanIndex, add]
  exact ⟨hBridge25, hBridge29⟩
private theorem root158SharedFracBridge_035e025c54367687 : q11EdgeS004G013082P04AtanPositive.lo = N3.frac (42323894932037277410744971354795457604959372982756092060271763119252035715563851179348138844021045517198685432506580162532815285940329937929145215531648533326553337910148713) (((11157989501953125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G013082P04AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_00ff91cf47824ef0 : q11EdgeS004G013082P04AtanPositive.hi = N3.frac (211619474660360549242634633018034700922837705428891061169645315516224320560592739800447205217836797770978805124147907779092135127445228189045110375772592781947352129199458291) (((55789947509765625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G013082P04AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G013082P04AtanPositive_exact : atanP q11EdgeS004G013082P04AtanMagnitude = q11EdgeS004G013082P04AtanPositive := by
  refine q11AtanP082_exact q11EdgeS004G013082P04AtanMagnitude q11EdgeS004G013082P04AtanReduced q11EdgeS004G013082P04AtanShifted q11EdgeS004G013082P04AtanPositive
    q11EdgeS004G013082P04AtanReduced_exact q11EdgeS004G013082P04AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G013082P04AtanMagnitude = N3.frac (7759861245093982763299) (3899814456050000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (3899814456050000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3899814456049999999999 rfl
  have hInt7 : (1 : Int) * 3899814456050000000000 < (7759861245093982763299 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3860046789043982763298 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS004G013082P04AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS004G013082P04AtanShifted.lo = N3.frac (89177577007957592706023725005754121313484435855248239606894705875394148022599975556001510640986729945242432234972394438955398129736525929219939853307532515566005162940512269) (((55789947509765625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_42e5a2f2986d7151
  have hBridge24 : q11EdgeS004G013082P04AtanShifted.hi = N3.frac (17835515401626350978795206899400382542909283676807353544631567599378138710889919346907980500653986564584890738916414887883364494474558621569825620776442230682498401653866903) (((11157989501953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_0f536e1f9699146f
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((11157989501953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11157989501953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 11157989501953124)
  have hInt32 : (((11157989501953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11157989501953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 11157989501953124)
  have hInt33 : ((157079632679489661923 : Int) * ((11157989501953125 * 2 ^ 520 : Nat) : Int) - (17835515401626350978795206899400382542909283676807353544631567599378138710889919346907980500653986564584890738916414887883364494474558621569825620776442230682498401653866903 : Int) * 100000000000000000000) * (((11157989501953125 * 2 ^ 520 : Nat) : Int) : Int) = (42323894932037277410744971354795457604959372982756092060271763119252035715563851179348138844021045517198685432506580162532815285940329937929145215531648533326553337910148713 : Int) * 100000000000000000000 * ((11157989501953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS004G013082P04AtanShifted.hi) = N3.frac (42323894932037277410744971354795457604959372982756092060271763119252035715563851179348138844021045517198685432506580162532815285940329937929145215531648533326553337910148713) (((11157989501953125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((55789947509765625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55789947509765625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 55789947509765624)
  have hInt42 : (((55789947509765625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55789947509765625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 55789947509765624)
  have hInt43 : ((314159265358979323847 : Int) * ((55789947509765625 * 2 ^ 520 : Nat) : Int) - (89177577007957592706023725005754121313484435855248239606894705875394148022599975556001510640986729945242432234972394438955398129736525929219939853307532515566005162940512269 : Int) * 200000000000000000000) * (((55789947509765625 * 2 ^ 520 : Nat) : Int) : Int) = (211619474660360549242634633018034700922837705428891061169645315516224320560592739800447205217836797770978805124147907779092135127445228189045110375772592781947352129199458291 : Int) * 200000000000000000000 * ((55789947509765625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS004G013082P04AtanShifted.lo) = N3.frac (211619474660360549242634633018034700922837705428891061169645315516224320560592739800447205217836797770978805124147907779092135127445228189045110375772592781947352129199458291) (((55789947509765625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS004G013082P04AtanPositive.lo = N3.frac (42323894932037277410744971354795457604959372982756092060271763119252035715563851179348138844021045517198685432506580162532815285940329937929145215531648533326553337910148713) (((11157989501953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_035e025c54367687
  have hBridge46 : q11EdgeS004G013082P04AtanPositive.hi = N3.frac (211619474660360549242634633018034700922837705428891061169645315516224320560592739800447205217836797770978805124147907779092135127445228189045110375772592781947352129199458291) (((55789947509765625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_00ff91cf47824ef0
  have hInt47 : (((11157989501953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11157989501953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 11157989501953124)
  have hInt48 : (((11157989501953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11157989501953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 11157989501953124)
  have hInt49 : (42323894932037277410744971354795457604959372982756092060271763119252035715563851179348138844021045517198685432506580162532815285940329937929145215531648533326553337910148713 : Int) * ((11157989501953125 * 2 ^ 520 : Nat) : Int) = (42323894932037277410744971354795457604959372982756092060271763119252035715563851179348138844021045517198685432506580162532815285940329937929145215531648533326553337910148713 : Int) * ((11157989501953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS004G013082P04AtanShifted.hi) = q11EdgeS004G013082P04AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((55789947509765625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55789947509765625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 55789947509765624)
  have hInt52 : (((55789947509765625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55789947509765625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 55789947509765624)
  have hInt53 : (211619474660360549242634633018034700922837705428891061169645315516224320560592739800447205217836797770978805124147907779092135127445228189045110375772592781947352129199458291 : Int) * ((55789947509765625 * 2 ^ 520 : Nat) : Int) = (211619474660360549242634633018034700922837705428891061169645315516224320560592739800447205217836797770978805124147907779092135127445228189045110375772592781947352129199458291 : Int) * ((55789947509765625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS004G013082P04AtanShifted.lo) = q11EdgeS004G013082P04AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS004G013082P04AtanValue_exact : atanI q11EdgeS004G013082P04AtanArgument = q11EdgeS004G013082P04AtanValue := by
  refine q11AtanI082_exact q11EdgeS004G013082P04AtanArgument q11EdgeS004G013082P04AtanMagnitude q11EdgeS004G013082P04AtanPositive q11EdgeS004G013082P04AtanValue
    q11EdgeS004G013082P04AtanMagnitude_exact q11EdgeS004G013082P04AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G013082P04AtanArgument = N3.frac (7759861245093982763299) (3899814456050000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (3899814456050000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3899814456049999999999 rfl
  have hInt7 : (0 : Int) * 3899814456050000000000 ≤ (7759861245093982763299 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 7759861245093982763299 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS004G013082P04AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS004G013082P04AtanPositive.lo = N3.frac (42323894932037277410744971354795457604959372982756092060271763119252035715563851179348138844021045517198685432506580162532815285940329937929145215531648533326553337910148713) (((11157989501953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_035e025c54367687
  have hBridge10 : q11EdgeS004G013082P04AtanPositive.hi = N3.frac (211619474660360549242634633018034700922837705428891061169645315516224320560592739800447205217836797770978805124147907779092135127445228189045110375772592781947352129199458291) (((55789947509765625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_00ff91cf47824ef0
  have hInt11 : 0 < ((11157989501953125 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 11157989501953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 11157989501953124)
  have hInt12 : (1215071292919 : Int) * ((11157989501953125 * 2 ^ 520 : Nat) : Int) ≤ (42323894932037277410744971354795457604959372982756092060271763119252035715563851179348138844021045517198685432506580162532815285940329937929145215531648533326553337910148713 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 10969049914788973179655360799119191230745297954171228190397811274412993760490405385720611319957764496107037613980367454898613992198075407956229935987679929273781460861452288 rfl
  have hInt13 : (42323894932037277410744971354795457604959372982756092060271763119252035715563851179348138844021045517198685432506580162532815285940329937929145215531648533326553337910148713 : Int) * 1099511627776 < ((1215071292919 : Int)+1) * ((11157989501953125 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 27329620197595886699498958653763718850189413984532629846556697732311771657444286906413648760255314142558336590312085375909227909388783690767713836808019270726218539138547711 rfl
  have hBridge14 : (rdn q11EdgeS004G013082P04AtanPositive.lo) = N3.frac (1215071292919) 1099511627776 := root129_rdn_cert (1215071292919 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((55789947509765625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 55789947509765625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 55789947509765624)
  have hInt16 : ((1215071292921 : Int)-1) * ((55789947509765625 * 2 ^ 520 : Nat) : Int) < (211619474660360549242634633018034700922837705428891061169645315516224320560592739800447205217836797770978805124147907779092135127445228189045110375772592781947352129199458291 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 54845250837239859406006709055403481845520015440465353692683982368894579767659312353416333796385786621121472535334176276170634578908549498045773489873046709155845314829090815 rfl
  have hInt17 : (211619474660360549242634633018034700922837705428891061169645315516224320560592739800447205217836797770978805124147907779092135127445228189045110375772592781947352129199458291 : Int) * 1099511627776 ≤ (1215071292921 : Int) * ((55789947509765625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 136648099724684439989764888209011068559153544253053936492088562664729247322014149107254966604679606572205398486128087877868574929025745995573945374105449290844154685170909184 rfl
  have hBridge18 : (rup q11EdgeS004G013082P04AtanPositive.hi) = N3.frac (1215071292921) 1099511627776 := root129_rup_cert (1215071292921 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS004G013082P04AtanValue.lo = N3.frac (1215071292919) (1099511627776) := rfl
  have hBridge20 : q11EdgeS004G013082P04AtanValue.hi = N3.frac (1215071292921) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1215071292919 : Int) * 1099511627776 = (1215071292919 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS004G013082P04AtanPositive.lo) = q11EdgeS004G013082P04AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1215071292921 : Int) * 1099511627776 = (1215071292921 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS004G013082P04AtanPositive.hi) = q11EdgeS004G013082P04AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS004G013082P04 : EV := ⟨⟨((-1718934469 : Rat) / 549755813888), ((-1718934467 : Rat) / 549755813888)⟩, ⟨((972780713693 : Rat) / 2199023255552), ((972780713695 : Rat) / 2199023255552)⟩, ⟨((1215071292919 : Rat) / 1099511627776), ((1215071292921 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS004G013082P04AtU_exact : edge q11EdgeS004G013082P04U q11EdgeS004G013082Y = q11EdgeS004G013082P04 := by
  refine q11Edge082_exact q11EdgeS004G013082P04U q11EdgeS004G013082Y q11EdgeS004G013082P04LogArgument q11EdgeS004G013082P04AtanArgument q11EdgeS004G013082P04LogValue q11EdgeS004G013082P04AtanValue q11EdgeS004G013082P04
    q11EdgeS004G013082P04LogArgument_exact q11EdgeS004G013082P04AtanArgument_exact q11EdgeS004G013082P04LogValue_exact q11EdgeS004G013082P04AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G013082P04U = N3.frac (7759861245093982763299) (5580025277611661005000) := rfl
  have hBridge5 : q11EdgeS004G013082Y = N3.frac (779962891210000000) (1116005055522332201) := rfl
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
  have hInt17 : 0 < (5580025277611661005000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5580025277611661004999 rfl
  have hInt18 : (0 : Int) * 5580025277611661005000 ≤ (7759861245093982763299 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 7759861245093982763299 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS004G013082P04U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (1116005055522332201 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1116005055522332200 rfl
  have hInt22 : (0 : Int) * 1116005055522332201 ≤ (779962891210000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 779962891210000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS004G013082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS004G013082P04LogValue.lo = N3.frac (972780713693) (1099511627776) := rfl
  have hBridge25 : q11EdgeS004G013082P04LogValue.hi = N3.frac (972780713695) (1099511627776) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (972780713693 : Int) * (2199023255552 : Int) = (972780713693 : Int) * 2 * 1099511627776 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G013082P04LogValue.lo) = N3.frac (972780713693) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (972780713695 : Int) * (2199023255552 : Int) = (972780713695 : Int) * 2 * 1099511627776 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G013082P04LogValue.hi) = N3.frac (972780713695) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS004G013082P04AtanValue.lo = N3.frac (1215071292919) (1099511627776) := rfl
  have hBridge37 : q11EdgeS004G013082P04AtanValue.hi = N3.frac (1215071292921) (1099511627776) := rfl
  have hInt38 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((972780713693 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-1226242541859 : Int) * 2199023255552 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G013082P04LogValue.lo) - (1 : Rat)) = N3.frac (-1226242541859) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (5580025277611661005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (12270605352036047362413308149760000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (7759861245093982763299 : Int) * (-1226242541859 : Int) * (12270605352036047362413308149760000 : Int) = (-9515471977657190017013698496432841 : Int) * 5580025277611661005000 * 2199023255552 := rfl
  have hBridge47 : (q11EdgeS004G013082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G013082P04LogValue.lo) - (1 : Rat))) = N3.frac (-9515471977657190017013698496432841) (12270605352036047362413308149760000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (1116005055522332201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (9586410431278162001885396992 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (779962891210000000 : Int) * (1215071292919 : Int) * (9586410431278162001885396992 : Int) = (7403988426963875315171796875 : Int) * 1116005055522332201 * 1099511627776 := rfl
  have hBridge52 : (q11EdgeS004G013082Y * q11EdgeS004G013082P04AtanValue.lo) = N3.frac (7403988426963875315171796875) (9586410431278162001885396992) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (12270605352036047362413308149760000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (9586410431278162001885396992 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (12270605352036047362413308149760000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-9515471977657190017013698496432841 : Int) * 9586410431278162001885396992 + (7403988426963875315171796875 : Int) * 12270605352036047362413308149760000) * (12270605352036047362413308149760000 : Int) = (-38366791143429613593798496432841 : Int) * 12270605352036047362413308149760000 * 9586410431278162001885396992 := rfl
  have hBridge57 : ((q11EdgeS004G013082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G013082P04LogValue.lo) - (1 : Rat))) + (q11EdgeS004G013082Y * q11EdgeS004G013082P04AtanValue.lo)) = N3.frac (-38366791143429613593798496432841) (12270605352036047362413308149760000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((972780713695 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-1226242541857 : Int) * 2199023255552 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G013082P04LogValue.hi) - (1 : Rat)) = N3.frac (-1226242541857) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (5580025277611661005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (12270605352036047362413308149760000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (7759861245093982763299 : Int) * (-1226242541857 : Int) * (12270605352036047362413308149760000 : Int) = (-9515471977641670294523510530906243 : Int) * 5580025277611661005000 * 2199023255552 := rfl
  have hBridge67 : (q11EdgeS004G013082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G013082P04LogValue.hi) - (1 : Rat))) = N3.frac (-9515471977641670294523510530906243) (12270605352036047362413308149760000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (1116005055522332201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (9586410431278162001885396992 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (779962891210000000 : Int) * (1215071292921 : Int) * (9586410431278162001885396992 : Int) = (7403988426976062235346953125 : Int) * 1116005055522332201 * 1099511627776 := rfl
  have hBridge72 : (q11EdgeS004G013082Y * q11EdgeS004G013082P04AtanValue.hi) = N3.frac (7403988426976062235346953125) (9586410431278162001885396992) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (12270605352036047362413308149760000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (9586410431278162001885396992 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (12270605352036047362413308149760000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-9515471977641670294523510530906243 : Int) * 9586410431278162001885396992 + (7403988426976062235346953125 : Int) * 12270605352036047362413308149760000) * (12270605352036047362413308149760000 : Int) = (-38366791112310633279410530906243 : Int) * 12270605352036047362413308149760000 * 9586410431278162001885396992 := rfl
  have hBridge77 : ((q11EdgeS004G013082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G013082P04LogValue.hi) - (1 : Rat))) + (q11EdgeS004G013082Y * q11EdgeS004G013082P04AtanValue.hi)) = N3.frac (-38366791112310633279410530906243) (12270605352036047362413308149760000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (12270605352036047362413308149760000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-3437868938 : Int) * 12270605352036047362413308149760000 ≤ (-38366791143429613593798496432841 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 7567167553737458734067818780688384 rfl
  have hInt80 : (-38366791143429613593798496432841 : Int) * 1099511627776 < ((-3437868938 : Int)+1) * 12270605352036047362413308149760000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4703437798298588628345489369071615 rfl
  have hBridge81 : (rdn ((q11EdgeS004G013082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G013082P04LogValue.lo) - (1 : Rat))) + (q11EdgeS004G013082Y * q11EdgeS004G013082P04AtanValue.lo))) = N3.frac (-3437868938) 1099511627776 := root129_rdn_cert (-3437868938 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (12270605352036047362413308149760000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-3437868934 : Int)-1) * 12270605352036047362413308149760000 < (-38366791112310633279410530906243 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4971032197831328856162634334994431 rfl
  have hInt84 : (-38366791112310633279410530906243 : Int) * 1099511627776 ≤ (-3437868934 : Int) * 12270605352036047362413308149760000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 7299573154204718506250673814765568 rfl
  have hBridge85 : (rup ((q11EdgeS004G013082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G013082P04LogValue.hi) - (1 : Rat))) + (q11EdgeS004G013082Y * q11EdgeS004G013082P04AtanValue.hi))) = N3.frac (-3437868934) 1099511627776 := root129_rup_cert (-3437868934 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS004G013082P04.g.lo = N3.frac (-1718934469) (549755813888) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-3437868938 : Int) * 549755813888 = (-1718934469 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS004G013082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G013082P04LogValue.lo) - (1 : Rat))) + (q11EdgeS004G013082Y * q11EdgeS004G013082P04AtanValue.lo))) = q11EdgeS004G013082P04.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS004G013082P04.g.hi = N3.frac (-1718934467) (549755813888) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-3437868934 : Int) * 549755813888 = (-1718934467 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS004G013082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G013082P04LogValue.hi) - (1 : Rat))) + (q11EdgeS004G013082Y * q11EdgeS004G013082P04AtanValue.hi))) = q11EdgeS004G013082P04.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS004G013082P04.l.lo = N3.frac (972780713693) (2199023255552) := rfl
  have hInt97 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (972780713693 : Int) * 2199023255552 = (972780713693 : Int) * 2199023255552 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G013082P04LogValue.lo) = q11EdgeS004G013082P04.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS004G013082P04.l.hi = N3.frac (972780713695) (2199023255552) := rfl
  have hInt102 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (972780713695 : Int) * 2199023255552 = (972780713695 : Int) * 2199023255552 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G013082P04LogValue.hi) = q11EdgeS004G013082P04.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS004G013082P04.a.lo = N3.frac (1215071292919) (1099511627776) := rfl
  have hInt107 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (1215071292919 : Int) * 1099511627776 = (1215071292919 : Int) * 1099511627776 := rfl
  have hBridge110 : q11EdgeS004G013082P04AtanValue.lo = q11EdgeS004G013082P04.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS004G013082P04.a.hi = N3.frac (1215071292921) (1099511627776) := rfl
  have hInt112 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (1215071292921 : Int) * 1099511627776 = (1215071292921 : Int) * 1099511627776 := rfl
  have hBridge115 : q11EdgeS004G013082P04AtanValue.hi = q11EdgeS004G013082P04.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS004G013082P04_exact : edge (q11EdgeS004G013082X - pinnedEdge 4) q11EdgeS004G013082Y = q11EdgeS004G013082P04 := by
  rw [q11EdgeS004G013082P04U_exact]
  exact q11EdgeS004G013082P04AtU_exact

end Li2Lean.P0.Q11Data
end
