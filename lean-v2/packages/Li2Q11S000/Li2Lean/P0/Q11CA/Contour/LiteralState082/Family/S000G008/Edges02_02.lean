/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S000G008.Coordinates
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
def q11EdgeS000G008082P02U : Rat := ((9531861819419019177629 : Rat) / 5000212520118395605000)
def q11EdgeS000G008082P02LogArgument : Rat := ((90861962128262446523419365165522883454061641 : Rat) / 25002125246348756772881966719283316025000000)
def q11EdgeS000G008082P02AtanArgument : Rat := ((9531861819419019177629 : Rat) / 74648400950000000000)
theorem q11EdgeS000G008082P02U_exact : q11EdgeS000G008082X - pinnedEdge 2 = q11EdgeS000G008082P02U := by
  have hBridge1 : q11EdgeS000G008082X = N3.frac (12031968079478216980129) (5000212520118395605000) := rfl
  have hBridge2 : pinnedEdge 2 = N3.frac (16) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (5000212520118395605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (5000212520118395605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((12031968079478216980129 : Int) * 32 - (16 : Int) * 5000212520118395605000) * (5000212520118395605000 : Int) = (9531861819419019177629 : Int) * 5000212520118395605000 * 32 := rfl
  have hBridge7 : (q11EdgeS000G008082X - pinnedEdge 2) = N3.frac (9531861819419019177629) (5000212520118395605000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS000G008082P02U = N3.frac (9531861819419019177629) (5000212520118395605000) := rfl
  have hInt9 : (5000212520118395605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (5000212520118395605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (9531861819419019177629 : Int) * 5000212520118395605000 = (9531861819419019177629 : Int) * 5000212520118395605000 := rfl
  have hBridge12 : (q11EdgeS000G008082X - pinnedEdge 2) = q11EdgeS000G008082P02U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS000G008082P02LogArgument_exact : q11EdgeS000G008082P02U ^ 2 + q11EdgeS000G008082Y ^ 2 = q11EdgeS000G008082P02LogArgument := by
  have hBridge1 : q11EdgeS000G008082P02U = N3.frac (9531861819419019177629) (5000212520118395605000) := rfl
  have hInt2 : (5000212520118395605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (5000212520118395605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (25002125246348756772881966719283316025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (9531861819419019177629 : Int) * (9531861819419019177629 : Int) * (25002125246348756772881966719283316025000000 : Int) = (90856389744498054562516865165522883454061641 : Int) * 5000212520118395605000 * 5000212520118395605000 := rfl
  have hBridge6 : (q11EdgeS000G008082P02U * q11EdgeS000G008082P02U) = N3.frac (90856389744498054562516865165522883454061641) (25002125246348756772881966719283316025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G008082P02U ^ 2) = (q11EdgeS000G008082P02U * q11EdgeS000G008082P02U) := pow_two q11EdgeS000G008082P02U
  have hBridge8 : (q11EdgeS000G008082P02U ^ 2) = N3.frac (90856389744498054562516865165522883454061641) (25002125246348756772881966719283316025000000) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G008082Y = N3.frac (14929680190000000) (1000042504023679121) := rfl
  have hInt10 : (1000042504023679121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1000042504023679121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1000085009853950270915278668771332641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (14929680190000000 : Int) * (14929680190000000 : Int) * (1000085009853950270915278668771332641 : Int) = (222895350575678436100000000000000 : Int) * 1000042504023679121 * 1000042504023679121 := rfl
  have hBridge14 : (q11EdgeS000G008082Y * q11EdgeS000G008082Y) = N3.frac (222895350575678436100000000000000) (1000085009853950270915278668771332641) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS000G008082Y ^ 2) = (q11EdgeS000G008082Y * q11EdgeS000G008082Y) := pow_two q11EdgeS000G008082Y
  have hBridge16 : (q11EdgeS000G008082Y ^ 2) = N3.frac (222895350575678436100000000000000) (1000085009853950270915278668771332641) := hBridge15.trans hBridge14
  have hInt17 : (25002125246348756772881966719283316025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1000085009853950270915278668771332641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (25002125246348756772881966719283316025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((90856389744498054562516865165522883454061641 : Int) * 1000085009853950270915278668771332641 + (222895350575678436100000000000000 : Int) * 25002125246348756772881966719283316025000000) * (25002125246348756772881966719283316025000000 : Int) = (90861962128262446523419365165522883454061641 : Int) * 25002125246348756772881966719283316025000000 * 1000085009853950270915278668771332641 := rfl
  have hBridge21 : ((q11EdgeS000G008082P02U ^ 2) + (q11EdgeS000G008082Y ^ 2)) = N3.frac (90861962128262446523419365165522883454061641) (25002125246348756772881966719283316025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS000G008082P02LogArgument = N3.frac (90861962128262446523419365165522883454061641) (25002125246348756772881966719283316025000000) := rfl
  have hInt23 : (25002125246348756772881966719283316025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (25002125246348756772881966719283316025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (90861962128262446523419365165522883454061641 : Int) * 25002125246348756772881966719283316025000000 = (90861962128262446523419365165522883454061641 : Int) * 25002125246348756772881966719283316025000000 := rfl
  have hBridge26 : ((q11EdgeS000G008082P02U ^ 2) + (q11EdgeS000G008082Y ^ 2)) = q11EdgeS000G008082P02LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS000G008082P02AtanArgument_exact : q11EdgeS000G008082P02U / q11EdgeS000G008082Y = q11EdgeS000G008082P02AtanArgument := by
  have hBridge1 : q11EdgeS000G008082P02U = N3.frac (9531861819419019177629) (5000212520118395605000) := rfl
  have hBridge2 : q11EdgeS000G008082Y = N3.frac (14929680190000000) (1000042504023679121) := rfl
  have hInt3 : (5000212520118395605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1000042504023679121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (74648400950000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (14929680190000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (9531861819419019177629 : Int) * 1000042504023679121 * (74648400950000000000 : Int) = (9531861819419019177629 : Int) * 5000212520118395605000 * (14929680190000000 : Int) := rfl
  have hBridge8 : (q11EdgeS000G008082P02U / q11EdgeS000G008082Y) = N3.frac (9531861819419019177629) (74648400950000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS000G008082P02AtanArgument = N3.frac (9531861819419019177629) (74648400950000000000) := rfl
  have hInt10 : (74648400950000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (74648400950000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (9531861819419019177629 : Int) * 74648400950000000000 = (9531861819419019177629 : Int) * 74648400950000000000 := rfl
  have hBridge13 : (q11EdgeS000G008082P02U / q11EdgeS000G008082Y) = q11EdgeS000G008082P02AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS000G008082P02LogK : Int := 2
def q11EdgeS000G008082P02LogDown : Rat := ((31217278687 : Rat) / 34359738368)
def q11EdgeS000G008082P02LogUp : Rat := ((998952917985 : Rat) / 1099511627776)
def q11EdgeS000G008082P02LogY : Rat := ((-3142459681 : Rat) / 65577017055)
theorem q11EdgeS000G008082P02LogK_exact : logRed q11EdgeS000G008082P02LogArgument = q11EdgeS000G008082P02LogK := by
  have hBridge1 : q11EdgeS000G008082P02LogArgument = N3.frac (90861962128262446523419365165522883454061641) (25002125246348756772881966719283316025000000) := rfl
  have hInt2 : (25002125246348756772881966719283316025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (7201881415519364175681534181181358648243961 : Int) * 90861962128262446523419365165522883454061641 + (-26172858106321224785321950865364318936741988 : Int) * 25002125246348756772881966719283316025000000 = 1 := rfl
  have hBridge4 : q11EdgeS000G008082P02LogArgument.num = (90861962128262446523419365165522883454061641 : Int) ∧ q11EdgeS000G008082P02LogArgument.den = (25002125246348756772881966719283316025000000 : Nat) := N3.canonical hInt2 (7201881415519364175681534181181358648243961) (-26172858106321224785321950865364318936741988) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 146 ≤ 90861962128262446523419365165522883454061641 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (90861962128262446523419365165522883454061641 : Nat) < 2 ^ (146 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 90861962128262446523419365165522883454061641 = 146 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 144 ≤ 25002125246348756772881966719283316025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (25002125246348756772881966719283316025000000 : Nat) < 2 ^ (144 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 25002125246348756772881966719283316025000000 = 144 := N3.log2 hInt8 hInt9
  have hBridge11 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt12 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt13 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge14 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (2 : Int) = (4 : Rat) := hBridge14
  have hBridge16 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge15.trans hBridge11
  have hInt17 : (25002125246348756772881966719283316025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (100008500985395027091527866877133264100000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (90861962128262446523419365165522883454061641 : Int) * 1 * (100008500985395027091527866877133264100000000 : Int) = (90861962128262446523419365165522883454061641 : Int) * 25002125246348756772881966719283316025000000 * (4 : Int) := rfl
  have hBridge22 : (q11EdgeS000G008082P02LogArgument / pow2z (2 : Int)) = N3.frac (90861962128262446523419365165522883454061641) (100008500985395027091527866877133264100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (100008500985395027091527866877133264100000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 100008500985395027091527866877133264099999999 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (90861962128262446523419365165522883454061641 : Int) * 3 ≤ (4 : Int) * 100008500985395027091527866877133264100000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 127448117556792768795853372011964406037815077 rfl
  have hBridge42 : (q11EdgeS000G008082P02LogArgument / pow2z (2 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (100008500985395027091527866877133264100000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 100008500985395027091527866877133264099999999 rfl
  have hInt45 : (2 : Int) * 100008500985395027091527866877133264100000000 ≤ (90861962128262446523419365165522883454061641 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 72568884413997285387202361742302122162184923 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS000G008082P02LogArgument / pow2z (2 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (146 : Int) - 144 = 2 := rfl
  have he : (Nat.log2 q11EdgeS000G008082P02LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS000G008082P02LogArgument.den : Int) = 2 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 90861962128262446523419365165522883454061641 : Int) - (Nat.log2 25002125246348756772881966719283316025000000 : Int)) = 2
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS000G008082P02LogArgument (2) he hBridge42 hBridge46
theorem q11EdgeS000G008082P02LogDown_exact : rdn (q11EdgeS000G008082P02LogArgument / pow2z q11EdgeS000G008082P02LogK) = q11EdgeS000G008082P02LogDown := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS000G008082P02LogK = pow2z (2 : Int) := by simp only [q11EdgeS000G008082P02LogK]
  have hBridge8 : pow2z q11EdgeS000G008082P02LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G008082P02LogArgument = N3.frac (90861962128262446523419365165522883454061641) (25002125246348756772881966719283316025000000) := rfl
  have hInt10 : (25002125246348756772881966719283316025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (100008500985395027091527866877133264100000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (90861962128262446523419365165522883454061641 : Int) * 1 * (100008500985395027091527866877133264100000000 : Int) = (90861962128262446523419365165522883454061641 : Int) * 25002125246348756772881966719283316025000000 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS000G008082P02LogArgument / pow2z q11EdgeS000G008082P02LogK) = N3.frac (90861962128262446523419365165522883454061641) (100008500985395027091527866877133264100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (100008500985395027091527866877133264100000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (998952917984 : Int) * 100008500985395027091527866877133264100000000 ≤ (90861962128262446523419365165522883454061641 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1006191492483036861241483226940640151740416 rfl
  have hInt18 : (90861962128262446523419365165522883454061641 : Int) * 1099511627776 < ((998952917984 : Int)+1) * 100008500985395027091527866877133264100000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 99002309492911990230286383650192623948259583 rfl
  have hBridge19 : (rdn (q11EdgeS000G008082P02LogArgument / pow2z q11EdgeS000G008082P02LogK)) = N3.frac (998952917984) 1099511627776 := root129_rdn_cert (998952917984 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS000G008082P02LogDown = N3.frac (31217278687) (34359738368) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (998952917984 : Int) * 34359738368 = (31217278687 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS000G008082P02LogArgument / pow2z q11EdgeS000G008082P02LogK)) = q11EdgeS000G008082P02LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS000G008082P02LogUp_exact : rup (q11EdgeS000G008082P02LogArgument / pow2z q11EdgeS000G008082P02LogK) = q11EdgeS000G008082P02LogUp := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS000G008082P02LogK = pow2z (2 : Int) := by simp only [q11EdgeS000G008082P02LogK]
  have hBridge8 : pow2z q11EdgeS000G008082P02LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G008082P02LogArgument = N3.frac (90861962128262446523419365165522883454061641) (25002125246348756772881966719283316025000000) := rfl
  have hInt10 : (25002125246348756772881966719283316025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (100008500985395027091527866877133264100000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (90861962128262446523419365165522883454061641 : Int) * 1 * (100008500985395027091527866877133264100000000 : Int) = (90861962128262446523419365165522883454061641 : Int) * 25002125246348756772881966719283316025000000 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS000G008082P02LogArgument / pow2z q11EdgeS000G008082P02LogK) = N3.frac (90861962128262446523419365165522883454061641) (100008500985395027091527866877133264100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (100008500985395027091527866877133264100000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((998952917985 : Int)-1) * 100008500985395027091527866877133264100000000 < (90861962128262446523419365165522883454061641 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1006191492483036861241483226940640151740415 rfl
  have hInt18 : (90861962128262446523419365165522883454061641 : Int) * 1099511627776 ≤ (998952917985 : Int) * 100008500985395027091527866877133264100000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 99002309492911990230286383650192623948259584 rfl
  have hBridge19 : (rup (q11EdgeS000G008082P02LogArgument / pow2z q11EdgeS000G008082P02LogK)) = N3.frac (998952917985) 1099511627776 := root129_rup_cert (998952917985 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS000G008082P02LogUp = N3.frac (998952917985) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (998952917985 : Int) * 1099511627776 = (998952917985 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS000G008082P02LogArgument / pow2z q11EdgeS000G008082P02LogK)) = q11EdgeS000G008082P02LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS000G008082P02LogY_exact : logCoordinate q11EdgeS000G008082P02LogDown = q11EdgeS000G008082P02LogY := by
  have hBridge1 : q11EdgeS000G008082P02LogDown = N3.frac (31217278687) (34359738368) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((31217278687 : Int) * 1 - (1 : Int) * 34359738368) * (34359738368 : Int) = (-3142459681 : Int) * 34359738368 * 1 := rfl
  have hBridge7 : (q11EdgeS000G008082P02LogDown - (1 : Rat)) = N3.frac (-3142459681) (34359738368) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((31217278687 : Int) * 1 + (1 : Int) * 34359738368) * (34359738368 : Int) = (65577017055 : Int) * 34359738368 * 1 := rfl
  have hBridge13 : (q11EdgeS000G008082P02LogDown + (1 : Rat)) = N3.frac (65577017055) (34359738368) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (65577017055 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (65577017055 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-3142459681 : Int) * 34359738368 * (65577017055 : Int) = (-3142459681 : Int) * 34359738368 * (65577017055 : Int) := rfl
  have hBridge19 : ((q11EdgeS000G008082P02LogDown - (1 : Rat)) / (q11EdgeS000G008082P02LogDown + (1 : Rat))) = N3.frac (-3142459681) (65577017055) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS000G008082P02LogDown = ((q11EdgeS000G008082P02LogDown - (1 : Rat)) / (q11EdgeS000G008082P02LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS000G008082P02LogDown = N3.frac (-3142459681) (65577017055) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS000G008082P02LogY = N3.frac (-3142459681) (65577017055) := rfl
  have hInt23 : (65577017055 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (65577017055 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-3142459681 : Int) * 65577017055 = (-3142459681 : Int) * 65577017055 := rfl
  have hBridge26 : logCoordinate q11EdgeS000G008082P02LogDown = q11EdgeS000G008082P02LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS000G008082P02LogH0 : Rat := ((4197360767833811367593021240186907674130195934645752091659839546906707612143671510006672324468698225297274516 : Rat) / 4194145942816466424073343963519417053751197228905658628763122346167107947610973333674828953640799382333984375)
def q11EdgeS000G008082P02LogH1 : Rat := ((325550158287588417924413995738729167754147279730106503750251712950388352407618584527581 : Rat) / 975304488611961526386047124167263658375441923925180015381144174224304281197105558984375)
def q11EdgeS000G008082P02LogH2 : Rat := ((45433891905772607358371184423740315563112377406681610001720846496 : Rat) / 226796792118271936102711378410973535469385848431771834047407984375)
def q11EdgeS000G008082P02LogH3 : Rat := ((7547653999952742192347314753003360251770261 : Rat) / 52739206592130733669839007976192180862744375)
def q11EdgeS000G008082P02LogH4 : Rat := ((585094719750244014804 : Rat) / 5255977424905485511475)
def q11EdgeS000G008082P02LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS000G008082P02LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS000G008082P02LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS000G008082P02LogP1 : Rat := ((9875052846710621761 : Rat) / 4300345165831760873025)
def q11EdgeS000G008082P02LogP2 : Rat := ((97516668725327554603290146899206741121 : Rat) / 18492968545292594923190301498145310172650625)
def q11EdgeS000G008082P02LogP3 : Rat := ((962982257097782527223886658254783304632779264244476134081 : Rat) / 79526147885627821750301392429821889060693739060491422328311890625)
def q11EdgeS000G008082P02LogP4 : Rat := ((9509500679285277193101895392471196043880631156878745146717350609449112336641 : Rat) / 341989885617181314447055485097611932157622492804933252146634970182548254445738312890625)
def q11EdgeS000G008082P02LogP5 : Rat := ((93906821753772667910584163563752177422383035064490412124492501833050778331461568578836652244801 : Rat) / 1470674551377202512337406324870444940925744482863023155540315627876778111499951688431433529198721861337890625)
def q11EdgeS000G008082P02LogP6 : Rat := ((927334827485139726532006059587047950943986142603192110983735511763650918308512966234388919686449572903191089714561 : Rat) / 6324408197526746463945170315541021571247133964990018766975064564256845259793488130225112219923661825682784104618135025761962890625)
theorem q11EdgeS000G008082P02LogH6_exact : hsum (q11EdgeS000G008082P02LogY ^ 2) 6 0 = q11EdgeS000G008082P02LogH6 := by
  have hBridge1 : q11EdgeS000G008082P02LogY = N3.frac (-3142459681) (65577017055) := rfl
  have hInt2 : (65577017055 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (65577017055 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4300345165831760873025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-3142459681 : Int) * (-3142459681 : Int) * (4300345165831760873025 : Int) = (9875052846710621761 : Int) * 65577017055 * 65577017055 := rfl
  have hBridge6 : (q11EdgeS000G008082P02LogY * q11EdgeS000G008082P02LogY) = N3.frac (9875052846710621761) (4300345165831760873025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G008082P02LogY ^ 2) = (q11EdgeS000G008082P02LogY * q11EdgeS000G008082P02LogY) := pow_two q11EdgeS000G008082P02LogY
  have hBridge8 : (q11EdgeS000G008082P02LogY ^ 2) = N3.frac (9875052846710621761) (4300345165831760873025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G008082P02LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS000G008082P02LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS000G008082P02LogH5_exact : hsum (q11EdgeS000G008082P02LogY ^ 2) 5 1 = q11EdgeS000G008082P02LogH5 := by
  have hBridge1 : q11EdgeS000G008082P02LogY = N3.frac (-3142459681) (65577017055) := rfl
  have hInt2 : (65577017055 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (65577017055 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4300345165831760873025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-3142459681 : Int) * (-3142459681 : Int) * (4300345165831760873025 : Int) = (9875052846710621761 : Int) * 65577017055 * 65577017055 := rfl
  have hBridge6 : (q11EdgeS000G008082P02LogY * q11EdgeS000G008082P02LogY) = N3.frac (9875052846710621761) (4300345165831760873025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G008082P02LogY ^ 2) = (q11EdgeS000G008082P02LogY * q11EdgeS000G008082P02LogY) := pow_two q11EdgeS000G008082P02LogY
  have hBridge8 : (q11EdgeS000G008082P02LogY ^ 2) = N3.frac (9875052846710621761) (4300345165831760873025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G008082P02LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G008082P02LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (4300345165831760873025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (9875052846710621761 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 4300345165831760873025 * 1 := rfl
  have hBridge23 : ((q11EdgeS000G008082P02LogY ^ 2) * q11EdgeS000G008082P02LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS000G008082P02LogY ^ 2) * q11EdgeS000G008082P02LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS000G008082P02LogY ^ 2) * q11EdgeS000G008082P02LogH6)) = q11EdgeS000G008082P02LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G008082P02LogY ^ 2) 5 0 q11EdgeS000G008082P02LogH6 q11EdgeS000G008082P02LogH5 q11EdgeS000G008082P02LogH6_exact hBridge32
theorem q11EdgeS000G008082P02LogH4_exact : hsum (q11EdgeS000G008082P02LogY ^ 2) 4 2 = q11EdgeS000G008082P02LogH4 := by
  have hBridge1 : q11EdgeS000G008082P02LogY = N3.frac (-3142459681) (65577017055) := rfl
  have hInt2 : (65577017055 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (65577017055 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4300345165831760873025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-3142459681 : Int) * (-3142459681 : Int) * (4300345165831760873025 : Int) = (9875052846710621761 : Int) * 65577017055 * 65577017055 := rfl
  have hBridge6 : (q11EdgeS000G008082P02LogY * q11EdgeS000G008082P02LogY) = N3.frac (9875052846710621761) (4300345165831760873025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G008082P02LogY ^ 2) = (q11EdgeS000G008082P02LogY * q11EdgeS000G008082P02LogY) := pow_two q11EdgeS000G008082P02LogY
  have hBridge8 : (q11EdgeS000G008082P02LogY ^ 2) = N3.frac (9875052846710621761) (4300345165831760873025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G008082P02LogH4 = N3.frac (585094719750244014804) (5255977424905485511475) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G008082P02LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (4300345165831760873025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (47303796824149369603275 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (9875052846710621761 : Int) * (1 : Int) * (47303796824149369603275 : Int) = (9875052846710621761 : Int) * 4300345165831760873025 * 11 := rfl
  have hBridge23 : ((q11EdgeS000G008082P02LogY ^ 2) * q11EdgeS000G008082P02LogH5) = N3.frac (9875052846710621761) (47303796824149369603275) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (47303796824149369603275 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (5255977424905485511475 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 47303796824149369603275 + (9875052846710621761 : Int) * 9) * (5255977424905485511475 : Int) = (585094719750244014804 : Int) * 9 * 47303796824149369603275 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS000G008082P02LogY ^ 2) * q11EdgeS000G008082P02LogH5)) = N3.frac (585094719750244014804) (5255977424905485511475) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (5255977424905485511475 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (5255977424905485511475 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (585094719750244014804 : Int) * 5255977424905485511475 = (585094719750244014804 : Int) * 5255977424905485511475 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS000G008082P02LogY ^ 2) * q11EdgeS000G008082P02LogH5)) = q11EdgeS000G008082P02LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G008082P02LogY ^ 2) 4 1 q11EdgeS000G008082P02LogH5 q11EdgeS000G008082P02LogH4 q11EdgeS000G008082P02LogH5_exact hBridge32
theorem q11EdgeS000G008082P02LogH3_exact : hsum (q11EdgeS000G008082P02LogY ^ 2) 3 3 = q11EdgeS000G008082P02LogH3 := by
  have hBridge1 : q11EdgeS000G008082P02LogY = N3.frac (-3142459681) (65577017055) := rfl
  have hInt2 : (65577017055 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (65577017055 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4300345165831760873025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-3142459681 : Int) * (-3142459681 : Int) * (4300345165831760873025 : Int) = (9875052846710621761 : Int) * 65577017055 * 65577017055 := rfl
  have hBridge6 : (q11EdgeS000G008082P02LogY * q11EdgeS000G008082P02LogY) = N3.frac (9875052846710621761) (4300345165831760873025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G008082P02LogY ^ 2) = (q11EdgeS000G008082P02LogY * q11EdgeS000G008082P02LogY) := pow_two q11EdgeS000G008082P02LogY
  have hBridge8 : (q11EdgeS000G008082P02LogY ^ 2) = N3.frac (9875052846710621761) (4300345165831760873025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G008082P02LogH3 = N3.frac (7547653999952742192347314753003360251770261) (52739206592130733669839007976192180862744375) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G008082P02LogH4 = N3.frac (585094719750244014804) (5255977424905485511475) := rfl
  have hInt19 : (4300345165831760873025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (5255977424905485511475 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (7534172370304390524262715425170311551820625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (9875052846710621761 : Int) * (585094719750244014804 : Int) * (7534172370304390524262715425170311551820625 : Int) = (1925947092621666869228475404721242849948 : Int) * 4300345165831760873025 * 5255977424905485511475 := rfl
  have hBridge23 : ((q11EdgeS000G008082P02LogY ^ 2) * q11EdgeS000G008082P02LogH4) = N3.frac (1925947092621666869228475404721242849948) (7534172370304390524262715425170311551820625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (7534172370304390524262715425170311551820625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (52739206592130733669839007976192180862744375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 7534172370304390524262715425170311551820625 + (1925947092621666869228475404721242849948 : Int) * 7) * (52739206592130733669839007976192180862744375 : Int) = (7547653999952742192347314753003360251770261 : Int) * 7 * 7534172370304390524262715425170311551820625 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS000G008082P02LogY ^ 2) * q11EdgeS000G008082P02LogH4)) = N3.frac (7547653999952742192347314753003360251770261) (52739206592130733669839007976192180862744375) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (52739206592130733669839007976192180862744375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (52739206592130733669839007976192180862744375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (7547653999952742192347314753003360251770261 : Int) * 52739206592130733669839007976192180862744375 = (7547653999952742192347314753003360251770261 : Int) * 52739206592130733669839007976192180862744375 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS000G008082P02LogY ^ 2) * q11EdgeS000G008082P02LogH4)) = q11EdgeS000G008082P02LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G008082P02LogY ^ 2) 3 2 q11EdgeS000G008082P02LogH4 q11EdgeS000G008082P02LogH3 q11EdgeS000G008082P02LogH4_exact hBridge32
theorem q11EdgeS000G008082P02LogH2_exact : hsum (q11EdgeS000G008082P02LogY ^ 2) 2 4 = q11EdgeS000G008082P02LogH2 := by
  have hBridge1 : q11EdgeS000G008082P02LogY = N3.frac (-3142459681) (65577017055) := rfl
  have hInt2 : (65577017055 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (65577017055 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4300345165831760873025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-3142459681 : Int) * (-3142459681 : Int) * (4300345165831760873025 : Int) = (9875052846710621761 : Int) * 65577017055 * 65577017055 := rfl
  have hBridge6 : (q11EdgeS000G008082P02LogY * q11EdgeS000G008082P02LogY) = N3.frac (9875052846710621761) (4300345165831760873025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G008082P02LogY ^ 2) = (q11EdgeS000G008082P02LogY * q11EdgeS000G008082P02LogY) := pow_two q11EdgeS000G008082P02LogY
  have hBridge8 : (q11EdgeS000G008082P02LogY ^ 2) = N3.frac (9875052846710621761) (4300345165831760873025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G008082P02LogH2 = N3.frac (45433891905772607358371184423740315563112377406681610001720846496) (226796792118271936102711378410973535469385848431771834047407984375) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G008082P02LogH3 = N3.frac (7547653999952742192347314753003360251770261) (52739206592130733669839007976192180862744375) := rfl
  have hInt19 : (4300345165831760873025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (52739206592130733669839007976192180862744375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (226796792118271936102711378410973535469385848431771834047407984375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (9875052846710621761 : Int) * (7547653999952742192347314753003360251770261 : Int) * (226796792118271936102711378410973535469385848431771834047407984375 : Int) = (74533482118220137828908741545608469235207720327243192239249621 : Int) * 4300345165831760873025 * 52739206592130733669839007976192180862744375 := rfl
  have hBridge23 : ((q11EdgeS000G008082P02LogY ^ 2) * q11EdgeS000G008082P02LogH3) = N3.frac (74533482118220137828908741545608469235207720327243192239249621) (226796792118271936102711378410973535469385848431771834047407984375) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (226796792118271936102711378410973535469385848431771834047407984375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (226796792118271936102711378410973535469385848431771834047407984375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 226796792118271936102711378410973535469385848431771834047407984375 + (74533482118220137828908741545608469235207720327243192239249621 : Int) * 5) * (226796792118271936102711378410973535469385848431771834047407984375 : Int) = (45433891905772607358371184423740315563112377406681610001720846496 : Int) * 5 * 226796792118271936102711378410973535469385848431771834047407984375 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS000G008082P02LogY ^ 2) * q11EdgeS000G008082P02LogH3)) = N3.frac (45433891905772607358371184423740315563112377406681610001720846496) (226796792118271936102711378410973535469385848431771834047407984375) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (226796792118271936102711378410973535469385848431771834047407984375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (226796792118271936102711378410973535469385848431771834047407984375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (45433891905772607358371184423740315563112377406681610001720846496 : Int) * 226796792118271936102711378410973535469385848431771834047407984375 = (45433891905772607358371184423740315563112377406681610001720846496 : Int) * 226796792118271936102711378410973535469385848431771834047407984375 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS000G008082P02LogY ^ 2) * q11EdgeS000G008082P02LogH3)) = q11EdgeS000G008082P02LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G008082P02LogY ^ 2) 2 3 q11EdgeS000G008082P02LogH3 q11EdgeS000G008082P02LogH2 q11EdgeS000G008082P02LogH3_exact hBridge32
theorem q11EdgeS000G008082P02LogH1_exact : hsum (q11EdgeS000G008082P02LogY ^ 2) 1 5 = q11EdgeS000G008082P02LogH1 := by
  have hBridge1 : q11EdgeS000G008082P02LogY = N3.frac (-3142459681) (65577017055) := rfl
  have hInt2 : (65577017055 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (65577017055 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4300345165831760873025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-3142459681 : Int) * (-3142459681 : Int) * (4300345165831760873025 : Int) = (9875052846710621761 : Int) * 65577017055 * 65577017055 := rfl
  have hBridge6 : (q11EdgeS000G008082P02LogY * q11EdgeS000G008082P02LogY) = N3.frac (9875052846710621761) (4300345165831760873025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G008082P02LogY ^ 2) = (q11EdgeS000G008082P02LogY * q11EdgeS000G008082P02LogY) := pow_two q11EdgeS000G008082P02LogY
  have hBridge8 : (q11EdgeS000G008082P02LogY ^ 2) = N3.frac (9875052846710621761) (4300345165831760873025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G008082P02LogH1 = N3.frac (325550158287588417924413995738729167754147279730106503750251712950388352407618584527581) (975304488611961526386047124167263658375441923925180015381144174224304281197105558984375) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G008082P02LogH2 = N3.frac (45433891905772607358371184423740315563112377406681610001720846496) (226796792118271936102711378410973535469385848431771834047407984375) := rfl
  have hInt19 : (4300345165831760873025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (226796792118271936102711378410973535469385848431771834047407984375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (975304488611961526386047124167263658375441923925180015381144174224304281197105558984375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (9875052846710621761 : Int) * (45433891905772607358371184423740315563112377406681610001720846496 : Int) * (975304488611961526386047124167263658375441923925180015381144174224304281197105558984375 : Int) = (448662083601242462398287682974614962333305088379831956536988208953592008583398199456 : Int) * 4300345165831760873025 * 226796792118271936102711378410973535469385848431771834047407984375 := rfl
  have hBridge23 : ((q11EdgeS000G008082P02LogY ^ 2) * q11EdgeS000G008082P02LogH2) = N3.frac (448662083601242462398287682974614962333305088379831956536988208953592008583398199456) (975304488611961526386047124167263658375441923925180015381144174224304281197105558984375) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (975304488611961526386047124167263658375441923925180015381144174224304281197105558984375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (975304488611961526386047124167263658375441923925180015381144174224304281197105558984375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 975304488611961526386047124167263658375441923925180015381144174224304281197105558984375 + (448662083601242462398287682974614962333305088379831956536988208953592008583398199456 : Int) * 3) * (975304488611961526386047124167263658375441923925180015381144174224304281197105558984375 : Int) = (325550158287588417924413995738729167754147279730106503750251712950388352407618584527581 : Int) * 3 * 975304488611961526386047124167263658375441923925180015381144174224304281197105558984375 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS000G008082P02LogY ^ 2) * q11EdgeS000G008082P02LogH2)) = N3.frac (325550158287588417924413995738729167754147279730106503750251712950388352407618584527581) (975304488611961526386047124167263658375441923925180015381144174224304281197105558984375) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (975304488611961526386047124167263658375441923925180015381144174224304281197105558984375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (975304488611961526386047124167263658375441923925180015381144174224304281197105558984375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (325550158287588417924413995738729167754147279730106503750251712950388352407618584527581 : Int) * 975304488611961526386047124167263658375441923925180015381144174224304281197105558984375 = (325550158287588417924413995738729167754147279730106503750251712950388352407618584527581 : Int) * 975304488611961526386047124167263658375441923925180015381144174224304281197105558984375 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS000G008082P02LogY ^ 2) * q11EdgeS000G008082P02LogH2)) = q11EdgeS000G008082P02LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G008082P02LogY ^ 2) 1 4 q11EdgeS000G008082P02LogH2 q11EdgeS000G008082P02LogH1 q11EdgeS000G008082P02LogH2_exact hBridge32
theorem q11EdgeS000G008082P02LogH0_exact : hsum (q11EdgeS000G008082P02LogY ^ 2) 0 6 = q11EdgeS000G008082P02LogH0 := by
  have hBridge1 : q11EdgeS000G008082P02LogY = N3.frac (-3142459681) (65577017055) := rfl
  have hInt2 : (65577017055 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (65577017055 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4300345165831760873025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-3142459681 : Int) * (-3142459681 : Int) * (4300345165831760873025 : Int) = (9875052846710621761 : Int) * 65577017055 * 65577017055 := rfl
  have hBridge6 : (q11EdgeS000G008082P02LogY * q11EdgeS000G008082P02LogY) = N3.frac (9875052846710621761) (4300345165831760873025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G008082P02LogY ^ 2) = (q11EdgeS000G008082P02LogY * q11EdgeS000G008082P02LogY) := pow_two q11EdgeS000G008082P02LogY
  have hBridge8 : (q11EdgeS000G008082P02LogY ^ 2) = N3.frac (9875052846710621761) (4300345165831760873025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G008082P02LogH0 = N3.frac (4197360767833811367593021240186907674130195934645752091659839546906707612143671510006672324468698225297274516) (4194145942816466424073343963519417053751197228905658628763122346167107947610973333674828953640799382333984375) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G008082P02LogH1 = N3.frac (325550158287588417924413995738729167754147279730106503750251712950388352407618584527581) (975304488611961526386047124167263658375441923925180015381144174224304281197105558984375) := rfl
  have hInt19 : (4300345165831760873025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (975304488611961526386047124167263658375441923925180015381144174224304281197105558984375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (4194145942816466424073343963519417053751197228905658628763122346167107947610973333674828953640799382333984375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (9875052846710621761 : Int) * (325550158287588417924413995738729167754147279730106503750251712950388352407618584527581 : Int) * (4194145942816466424073343963519417053751197228905658628763122346167107947610973333674828953640799382333984375 : Int) = (3214825017344943519677276667490620378998705740093462896717200739599664532698176331843370827898842963290141 : Int) * 4300345165831760873025 * 975304488611961526386047124167263658375441923925180015381144174224304281197105558984375 := rfl
  have hBridge23 : ((q11EdgeS000G008082P02LogY ^ 2) * q11EdgeS000G008082P02LogH1) = N3.frac (3214825017344943519677276667490620378998705740093462896717200739599664532698176331843370827898842963290141) (4194145942816466424073343963519417053751197228905658628763122346167107947610973333674828953640799382333984375) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (4194145942816466424073343963519417053751197228905658628763122346167107947610973333674828953640799382333984375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (4194145942816466424073343963519417053751197228905658628763122346167107947610973333674828953640799382333984375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 4194145942816466424073343963519417053751197228905658628763122346167107947610973333674828953640799382333984375 + (3214825017344943519677276667490620378998705740093462896717200739599664532698176331843370827898842963290141 : Int) * 1) * (4194145942816466424073343963519417053751197228905658628763122346167107947610973333674828953640799382333984375 : Int) = (4197360767833811367593021240186907674130195934645752091659839546906707612143671510006672324468698225297274516 : Int) * 1 * 4194145942816466424073343963519417053751197228905658628763122346167107947610973333674828953640799382333984375 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS000G008082P02LogY ^ 2) * q11EdgeS000G008082P02LogH1)) = N3.frac (4197360767833811367593021240186907674130195934645752091659839546906707612143671510006672324468698225297274516) (4194145942816466424073343963519417053751197228905658628763122346167107947610973333674828953640799382333984375) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (4194145942816466424073343963519417053751197228905658628763122346167107947610973333674828953640799382333984375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (4194145942816466424073343963519417053751197228905658628763122346167107947610973333674828953640799382333984375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (4197360767833811367593021240186907674130195934645752091659839546906707612143671510006672324468698225297274516 : Int) * 4194145942816466424073343963519417053751197228905658628763122346167107947610973333674828953640799382333984375 = (4197360767833811367593021240186907674130195934645752091659839546906707612143671510006672324468698225297274516 : Int) * 4194145942816466424073343963519417053751197228905658628763122346167107947610973333674828953640799382333984375 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS000G008082P02LogY ^ 2) * q11EdgeS000G008082P02LogH1)) = q11EdgeS000G008082P02LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G008082P02LogY ^ 2) 0 5 q11EdgeS000G008082P02LogH1 q11EdgeS000G008082P02LogH0 q11EdgeS000G008082P02LogH1_exact hBridge32
theorem q11EdgeS000G008082P02LogP0_exact : (q11EdgeS000G008082P02LogY ^ 2) ^ (0 : Nat) = q11EdgeS000G008082P02LogP0 := by
  have hBridge1 : q11EdgeS000G008082P02LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS000G008082P02LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS000G008082P02LogP1_exact : (q11EdgeS000G008082P02LogY ^ 2) ^ (1 : Nat) = q11EdgeS000G008082P02LogP1 := by
  have hBridge1 : q11EdgeS000G008082P02LogP1 = N3.frac (9875052846710621761) (4300345165831760873025) := rfl
  have hBridge2 : q11EdgeS000G008082P02LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS000G008082P02LogY = N3.frac (-3142459681) (65577017055) := rfl
  have hInt4 : (65577017055 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (65577017055 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4300345165831760873025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-3142459681 : Int) * (-3142459681 : Int) * (4300345165831760873025 : Int) = (9875052846710621761 : Int) * 65577017055 * 65577017055 := rfl
  have hBridge8 : (q11EdgeS000G008082P02LogY * q11EdgeS000G008082P02LogY) = N3.frac (9875052846710621761) (4300345165831760873025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G008082P02LogY ^ 2) = (q11EdgeS000G008082P02LogY * q11EdgeS000G008082P02LogY) := pow_two q11EdgeS000G008082P02LogY
  have hBridge10 : (q11EdgeS000G008082P02LogY ^ 2) = N3.frac (9875052846710621761) (4300345165831760873025) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4300345165831760873025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4300345165831760873025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (9875052846710621761 : Int) * (4300345165831760873025 : Int) = (9875052846710621761 : Int) * 1 * 4300345165831760873025 := rfl
  have hBridge15 : (q11EdgeS000G008082P02LogP0 * (q11EdgeS000G008082P02LogY ^ 2)) = N3.frac (9875052846710621761) (4300345165831760873025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (4300345165831760873025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (4300345165831760873025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (9875052846710621761 : Int) * 4300345165831760873025 = (9875052846710621761 : Int) * 4300345165831760873025 := rfl
  have hBridge19 : (q11EdgeS000G008082P02LogP0 * (q11EdgeS000G008082P02LogY ^ 2)) = q11EdgeS000G008082P02LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G008082P02LogY ^ 2) 0 q11EdgeS000G008082P02LogP0 q11EdgeS000G008082P02LogP1 q11EdgeS000G008082P02LogP0_exact hBridge19
theorem q11EdgeS000G008082P02LogP2_exact : (q11EdgeS000G008082P02LogY ^ 2) ^ (2 : Nat) = q11EdgeS000G008082P02LogP2 := by
  have hBridge1 : q11EdgeS000G008082P02LogP2 = N3.frac (97516668725327554603290146899206741121) (18492968545292594923190301498145310172650625) := rfl
  have hBridge2 : q11EdgeS000G008082P02LogP1 = N3.frac (9875052846710621761) (4300345165831760873025) := rfl
  have hBridge3 : q11EdgeS000G008082P02LogY = N3.frac (-3142459681) (65577017055) := rfl
  have hInt4 : (65577017055 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (65577017055 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4300345165831760873025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-3142459681 : Int) * (-3142459681 : Int) * (4300345165831760873025 : Int) = (9875052846710621761 : Int) * 65577017055 * 65577017055 := rfl
  have hBridge8 : (q11EdgeS000G008082P02LogY * q11EdgeS000G008082P02LogY) = N3.frac (9875052846710621761) (4300345165831760873025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G008082P02LogY ^ 2) = (q11EdgeS000G008082P02LogY * q11EdgeS000G008082P02LogY) := pow_two q11EdgeS000G008082P02LogY
  have hBridge10 : (q11EdgeS000G008082P02LogY ^ 2) = N3.frac (9875052846710621761) (4300345165831760873025) := hBridge9.trans hBridge8
  have hInt11 : (4300345165831760873025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4300345165831760873025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (18492968545292594923190301498145310172650625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9875052846710621761 : Int) * (9875052846710621761 : Int) * (18492968545292594923190301498145310172650625 : Int) = (97516668725327554603290146899206741121 : Int) * 4300345165831760873025 * 4300345165831760873025 := rfl
  have hBridge15 : (q11EdgeS000G008082P02LogP1 * (q11EdgeS000G008082P02LogY ^ 2)) = N3.frac (97516668725327554603290146899206741121) (18492968545292594923190301498145310172650625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (18492968545292594923190301498145310172650625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (18492968545292594923190301498145310172650625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (97516668725327554603290146899206741121 : Int) * 18492968545292594923190301498145310172650625 = (97516668725327554603290146899206741121 : Int) * 18492968545292594923190301498145310172650625 := rfl
  have hBridge19 : (q11EdgeS000G008082P02LogP1 * (q11EdgeS000G008082P02LogY ^ 2)) = q11EdgeS000G008082P02LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G008082P02LogY ^ 2) 1 q11EdgeS000G008082P02LogP1 q11EdgeS000G008082P02LogP2 q11EdgeS000G008082P02LogP1_exact hBridge19
theorem q11EdgeS000G008082P02LogP3_exact : (q11EdgeS000G008082P02LogY ^ 2) ^ (3 : Nat) = q11EdgeS000G008082P02LogP3 := by
  have hBridge1 : q11EdgeS000G008082P02LogP3 = N3.frac (962982257097782527223886658254783304632779264244476134081) (79526147885627821750301392429821889060693739060491422328311890625) := rfl
  have hBridge2 : q11EdgeS000G008082P02LogP2 = N3.frac (97516668725327554603290146899206741121) (18492968545292594923190301498145310172650625) := rfl
  have hBridge3 : q11EdgeS000G008082P02LogY = N3.frac (-3142459681) (65577017055) := rfl
  have hInt4 : (65577017055 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (65577017055 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4300345165831760873025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-3142459681 : Int) * (-3142459681 : Int) * (4300345165831760873025 : Int) = (9875052846710621761 : Int) * 65577017055 * 65577017055 := rfl
  have hBridge8 : (q11EdgeS000G008082P02LogY * q11EdgeS000G008082P02LogY) = N3.frac (9875052846710621761) (4300345165831760873025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G008082P02LogY ^ 2) = (q11EdgeS000G008082P02LogY * q11EdgeS000G008082P02LogY) := pow_two q11EdgeS000G008082P02LogY
  have hBridge10 : (q11EdgeS000G008082P02LogY ^ 2) = N3.frac (9875052846710621761) (4300345165831760873025) := hBridge9.trans hBridge8
  have hInt11 : (18492968545292594923190301498145310172650625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4300345165831760873025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (79526147885627821750301392429821889060693739060491422328311890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (97516668725327554603290146899206741121 : Int) * (9875052846710621761 : Int) * (79526147885627821750301392429821889060693739060491422328311890625 : Int) = (962982257097782527223886658254783304632779264244476134081 : Int) * 18492968545292594923190301498145310172650625 * 4300345165831760873025 := rfl
  have hBridge15 : (q11EdgeS000G008082P02LogP2 * (q11EdgeS000G008082P02LogY ^ 2)) = N3.frac (962982257097782527223886658254783304632779264244476134081) (79526147885627821750301392429821889060693739060491422328311890625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (79526147885627821750301392429821889060693739060491422328311890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (79526147885627821750301392429821889060693739060491422328311890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (962982257097782527223886658254783304632779264244476134081 : Int) * 79526147885627821750301392429821889060693739060491422328311890625 = (962982257097782527223886658254783304632779264244476134081 : Int) * 79526147885627821750301392429821889060693739060491422328311890625 := rfl
  have hBridge19 : (q11EdgeS000G008082P02LogP2 * (q11EdgeS000G008082P02LogY ^ 2)) = q11EdgeS000G008082P02LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G008082P02LogY ^ 2) 2 q11EdgeS000G008082P02LogP2 q11EdgeS000G008082P02LogP3 q11EdgeS000G008082P02LogP2_exact hBridge19
theorem q11EdgeS000G008082P02LogP4_exact : (q11EdgeS000G008082P02LogY ^ 2) ^ (4 : Nat) = q11EdgeS000G008082P02LogP4 := by
  have hBridge1 : q11EdgeS000G008082P02LogP4 = N3.frac (9509500679285277193101895392471196043880631156878745146717350609449112336641) (341989885617181314447055485097611932157622492804933252146634970182548254445738312890625) := rfl
  have hBridge2 : q11EdgeS000G008082P02LogP3 = N3.frac (962982257097782527223886658254783304632779264244476134081) (79526147885627821750301392429821889060693739060491422328311890625) := rfl
  have hBridge3 : q11EdgeS000G008082P02LogY = N3.frac (-3142459681) (65577017055) := rfl
  have hInt4 : (65577017055 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (65577017055 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4300345165831760873025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-3142459681 : Int) * (-3142459681 : Int) * (4300345165831760873025 : Int) = (9875052846710621761 : Int) * 65577017055 * 65577017055 := rfl
  have hBridge8 : (q11EdgeS000G008082P02LogY * q11EdgeS000G008082P02LogY) = N3.frac (9875052846710621761) (4300345165831760873025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G008082P02LogY ^ 2) = (q11EdgeS000G008082P02LogY * q11EdgeS000G008082P02LogY) := pow_two q11EdgeS000G008082P02LogY
  have hBridge10 : (q11EdgeS000G008082P02LogY ^ 2) = N3.frac (9875052846710621761) (4300345165831760873025) := hBridge9.trans hBridge8
  have hInt11 : (79526147885627821750301392429821889060693739060491422328311890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4300345165831760873025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (341989885617181314447055485097611932157622492804933252146634970182548254445738312890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (962982257097782527223886658254783304632779264244476134081 : Int) * (9875052846710621761 : Int) * (341989885617181314447055485097611932157622492804933252146634970182548254445738312890625 : Int) = (9509500679285277193101895392471196043880631156878745146717350609449112336641 : Int) * 79526147885627821750301392429821889060693739060491422328311890625 * 4300345165831760873025 := rfl
  have hBridge15 : (q11EdgeS000G008082P02LogP3 * (q11EdgeS000G008082P02LogY ^ 2)) = N3.frac (9509500679285277193101895392471196043880631156878745146717350609449112336641) (341989885617181314447055485097611932157622492804933252146634970182548254445738312890625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (341989885617181314447055485097611932157622492804933252146634970182548254445738312890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (341989885617181314447055485097611932157622492804933252146634970182548254445738312890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (9509500679285277193101895392471196043880631156878745146717350609449112336641 : Int) * 341989885617181314447055485097611932157622492804933252146634970182548254445738312890625 = (9509500679285277193101895392471196043880631156878745146717350609449112336641 : Int) * 341989885617181314447055485097611932157622492804933252146634970182548254445738312890625 := rfl
  have hBridge19 : (q11EdgeS000G008082P02LogP3 * (q11EdgeS000G008082P02LogY ^ 2)) = q11EdgeS000G008082P02LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G008082P02LogY ^ 2) 3 q11EdgeS000G008082P02LogP3 q11EdgeS000G008082P02LogP4 q11EdgeS000G008082P02LogP3_exact hBridge19
theorem q11EdgeS000G008082P02LogP5_exact : (q11EdgeS000G008082P02LogY ^ 2) ^ (5 : Nat) = q11EdgeS000G008082P02LogP5 := by
  have hBridge1 : q11EdgeS000G008082P02LogP5 = N3.frac (93906821753772667910584163563752177422383035064490412124492501833050778331461568578836652244801) (1470674551377202512337406324870444940925744482863023155540315627876778111499951688431433529198721861337890625) := rfl
  have hBridge2 : q11EdgeS000G008082P02LogP4 = N3.frac (9509500679285277193101895392471196043880631156878745146717350609449112336641) (341989885617181314447055485097611932157622492804933252146634970182548254445738312890625) := rfl
  have hBridge3 : q11EdgeS000G008082P02LogY = N3.frac (-3142459681) (65577017055) := rfl
  have hInt4 : (65577017055 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (65577017055 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4300345165831760873025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-3142459681 : Int) * (-3142459681 : Int) * (4300345165831760873025 : Int) = (9875052846710621761 : Int) * 65577017055 * 65577017055 := rfl
  have hBridge8 : (q11EdgeS000G008082P02LogY * q11EdgeS000G008082P02LogY) = N3.frac (9875052846710621761) (4300345165831760873025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G008082P02LogY ^ 2) = (q11EdgeS000G008082P02LogY * q11EdgeS000G008082P02LogY) := pow_two q11EdgeS000G008082P02LogY
  have hBridge10 : (q11EdgeS000G008082P02LogY ^ 2) = N3.frac (9875052846710621761) (4300345165831760873025) := hBridge9.trans hBridge8
  have hInt11 : (341989885617181314447055485097611932157622492804933252146634970182548254445738312890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4300345165831760873025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1470674551377202512337406324870444940925744482863023155540315627876778111499951688431433529198721861337890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9509500679285277193101895392471196043880631156878745146717350609449112336641 : Int) * (9875052846710621761 : Int) * (1470674551377202512337406324870444940925744482863023155540315627876778111499951688431433529198721861337890625 : Int) = (93906821753772667910584163563752177422383035064490412124492501833050778331461568578836652244801 : Int) * 341989885617181314447055485097611932157622492804933252146634970182548254445738312890625 * 4300345165831760873025 := rfl
  have hBridge15 : (q11EdgeS000G008082P02LogP4 * (q11EdgeS000G008082P02LogY ^ 2)) = N3.frac (93906821753772667910584163563752177422383035064490412124492501833050778331461568578836652244801) (1470674551377202512337406324870444940925744482863023155540315627876778111499951688431433529198721861337890625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1470674551377202512337406324870444940925744482863023155540315627876778111499951688431433529198721861337890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1470674551377202512337406324870444940925744482863023155540315627876778111499951688431433529198721861337890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (93906821753772667910584163563752177422383035064490412124492501833050778331461568578836652244801 : Int) * 1470674551377202512337406324870444940925744482863023155540315627876778111499951688431433529198721861337890625 = (93906821753772667910584163563752177422383035064490412124492501833050778331461568578836652244801 : Int) * 1470674551377202512337406324870444940925744482863023155540315627876778111499951688431433529198721861337890625 := rfl
  have hBridge19 : (q11EdgeS000G008082P02LogP4 * (q11EdgeS000G008082P02LogY ^ 2)) = q11EdgeS000G008082P02LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G008082P02LogY ^ 2) 4 q11EdgeS000G008082P02LogP4 q11EdgeS000G008082P02LogP5 q11EdgeS000G008082P02LogP4_exact hBridge19
theorem q11EdgeS000G008082P02LogP6_exact : (q11EdgeS000G008082P02LogY ^ 2) ^ (6 : Nat) = q11EdgeS000G008082P02LogP6 := by
  have hBridge1 : q11EdgeS000G008082P02LogP6 = N3.frac (927334827485139726532006059587047950943986142603192110983735511763650918308512966234388919686449572903191089714561) (6324408197526746463945170315541021571247133964990018766975064564256845259793488130225112219923661825682784104618135025761962890625) := rfl
  have hBridge2 : q11EdgeS000G008082P02LogP5 = N3.frac (93906821753772667910584163563752177422383035064490412124492501833050778331461568578836652244801) (1470674551377202512337406324870444940925744482863023155540315627876778111499951688431433529198721861337890625) := rfl
  have hBridge3 : q11EdgeS000G008082P02LogY = N3.frac (-3142459681) (65577017055) := rfl
  have hInt4 : (65577017055 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (65577017055 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4300345165831760873025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-3142459681 : Int) * (-3142459681 : Int) * (4300345165831760873025 : Int) = (9875052846710621761 : Int) * 65577017055 * 65577017055 := rfl
  have hBridge8 : (q11EdgeS000G008082P02LogY * q11EdgeS000G008082P02LogY) = N3.frac (9875052846710621761) (4300345165831760873025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G008082P02LogY ^ 2) = (q11EdgeS000G008082P02LogY * q11EdgeS000G008082P02LogY) := pow_two q11EdgeS000G008082P02LogY
  have hBridge10 : (q11EdgeS000G008082P02LogY ^ 2) = N3.frac (9875052846710621761) (4300345165831760873025) := hBridge9.trans hBridge8
  have hInt11 : (1470674551377202512337406324870444940925744482863023155540315627876778111499951688431433529198721861337890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4300345165831760873025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (6324408197526746463945170315541021571247133964990018766975064564256845259793488130225112219923661825682784104618135025761962890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (93906821753772667910584163563752177422383035064490412124492501833050778331461568578836652244801 : Int) * (9875052846710621761 : Int) * (6324408197526746463945170315541021571247133964990018766975064564256845259793488130225112219923661825682784104618135025761962890625 : Int) = (927334827485139726532006059587047950943986142603192110983735511763650918308512966234388919686449572903191089714561 : Int) * 1470674551377202512337406324870444940925744482863023155540315627876778111499951688431433529198721861337890625 * 4300345165831760873025 := rfl
  have hBridge15 : (q11EdgeS000G008082P02LogP5 * (q11EdgeS000G008082P02LogY ^ 2)) = N3.frac (927334827485139726532006059587047950943986142603192110983735511763650918308512966234388919686449572903191089714561) (6324408197526746463945170315541021571247133964990018766975064564256845259793488130225112219923661825682784104618135025761962890625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (6324408197526746463945170315541021571247133964990018766975064564256845259793488130225112219923661825682784104618135025761962890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (6324408197526746463945170315541021571247133964990018766975064564256845259793488130225112219923661825682784104618135025761962890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (927334827485139726532006059587047950943986142603192110983735511763650918308512966234388919686449572903191089714561 : Int) * 6324408197526746463945170315541021571247133964990018766975064564256845259793488130225112219923661825682784104618135025761962890625 = (927334827485139726532006059587047950943986142603192110983735511763650918308512966234388919686449572903191089714561 : Int) * 6324408197526746463945170315541021571247133964990018766975064564256845259793488130225112219923661825682784104618135025761962890625 := rfl
  have hBridge19 : (q11EdgeS000G008082P02LogP5 * (q11EdgeS000G008082P02LogY ^ 2)) = q11EdgeS000G008082P02LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G008082P02LogY ^ 2) 5 q11EdgeS000G008082P02LogP5 q11EdgeS000G008082P02LogP6 q11EdgeS000G008082P02LogP5_exact hBridge19
def q11EdgeS000G008082P02LogPositive : QI := ⟨((354697125103 : Rat) / 274877906944), ((709394250207 : Rat) / 549755813888)⟩
theorem q11EdgeS000G008082P02LogPositive_exact : logPos q11EdgeS000G008082P02LogArgument q11EdgeS000G008082P02LogK = q11EdgeS000G008082P02LogPositive := by
  refine q11LogPos082_exact q11EdgeS000G008082P02LogArgument q11EdgeS000G008082P02LogK q11EdgeS000G008082P02LogDown q11EdgeS000G008082P02LogUp q11EdgeS000G008082P02LogY q11EdgeS000G008082P02LogH0 q11EdgeS000G008082P02LogP6 q11EdgeS000G008082P02LogPositive
    q11EdgeS000G008082P02LogDown_exact q11EdgeS000G008082P02LogUp_exact q11EdgeS000G008082P02LogY_exact q11EdgeS000G008082P02LogH0_exact q11EdgeS000G008082P02LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G008082P02LogDown = N3.frac (31217278687) (34359738368) := rfl
  have hBridge5 : q11EdgeS000G008082P02LogUp = N3.frac (998952917985) (1099511627776) := rfl
  have hBridge6 : q11EdgeS000G008082P02LogY = N3.frac (-3142459681) (65577017055) := rfl
  have hBridge7 : q11EdgeS000G008082P02LogH0 = N3.frac (4197360767833811367593021240186907674130195934645752091659839546906707612143671510006672324468698225297274516) (4194145942816466424073343963519417053751197228905658628763122346167107947610973333674828953640799382333984375) := rfl
  have hBridge8 : q11EdgeS000G008082P02LogP6 = N3.frac (927334827485139726532006059587047950943986142603192110983735511763650918308512966234388919686449572903191089714561) (6324408197526746463945170315541021571247133964990018766975064564256845259793488130225112219923661825682784104618135025761962890625) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (34359738368 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 34359738367 rfl
  have hInt11 : (0 : Int) * 34359738368 < (31217278687 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 31217278686 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS000G008082P02LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (65577017055 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 65577017054 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-3142459681 : Int) * 1 < (0 : Int) * 65577017055 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3142459680 rfl
  have hBridge16 : q11EdgeS000G008082P02LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS000G008082P02LogY) = N3.frac (3142459681) (65577017055) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-3142459681) (65577017055))
  have hInt18 : (65577017055 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (4194145942816466424073343963519417053751197228905658628763122346167107947610973333674828953640799382333984375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (275039580023234473426292539666594109957500112406615114884407187649652051760510844807544464117110505439149159065478515625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-3142459681 : Int) * (4197360767833811367593021240186907674130195934645752091659839546906707612143671510006672324468698225297274516 : Int) * (275039580023234473426292539666594109957500112406615114884407187649652051760510844807544464117110505439149159065478515625 : Int) = (-13190036979528953931220539264263974270023627469254386965962462143083636939617273699504355820621433919552939405718789396 : Int) * 65577017055 * 4194145942816466424073343963519417053751197228905658628763122346167107947610973333674828953640799382333984375 := rfl
  have hBridge22 : (q11EdgeS000G008082P02LogY * q11EdgeS000G008082P02LogH0) = N3.frac (-13190036979528953931220539264263974270023627469254386965962462143083636939617273699504355820621433919552939405718789396) (275039580023234473426292539666594109957500112406615114884407187649652051760510844807544464117110505439149159065478515625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (275039580023234473426292539666594109957500112406615114884407187649652051760510844807544464117110505439149159065478515625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (275039580023234473426292539666594109957500112406615114884407187649652051760510844807544464117110505439149159065478515625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-13190036979528953931220539264263974270023627469254386965962462143083636939617273699504355820621433919552939405718789396 : Int) * (275039580023234473426292539666594109957500112406615114884407187649652051760510844807544464117110505439149159065478515625 : Int) = (-26380073959057907862441078528527948540047254938508773931924924286167273879234547399008711641242867839105878811437578792 : Int) * 1 * 275039580023234473426292539666594109957500112406615114884407187649652051760510844807544464117110505439149159065478515625 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS000G008082P02LogY * q11EdgeS000G008082P02LogH0)) = N3.frac (-26380073959057907862441078528527948540047254938508773931924924286167273879234547399008711641242867839105878811437578792) (275039580023234473426292539666594109957500112406615114884407187649652051760510844807544464117110505439149159065478515625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (65577017055 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (6324408197526746463945170315541021571247133964990018766975064564256845259793488130225112219923661825682784104618135025761962890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (414735824231993261684793376367113303129796201642020233586693879689997285001973476893712245035222882340852370248426344846685104848792724609375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (3142459681 : Int) * (927334827485139726532006059587047950943986142603192110983735511763650918308512966234388919686449572903191089714561 : Int) * (414735824231993261684793376367113303129796201642020233586693879689997285001973476893712245035222882340852370248426344846685104848792724609375 : Int) = (2914112306159142217278194998299981695655142342553247590663666092485174212143126715457281575787814944887948115666461741115041 : Int) * 65577017055 * 6324408197526746463945170315541021571247133964990018766975064564256845259793488130225112219923661825682784104618135025761962890625 := rfl
  have hBridge32 : ((-q11EdgeS000G008082P02LogY) * q11EdgeS000G008082P02LogP6) = N3.frac (2914112306159142217278194998299981695655142342553247590663666092485174212143126715457281575787814944887948115666461741115041) (414735824231993261684793376367113303129796201642020233586693879689997285001973476893712245035222882340852370248426344846685104848792724609375) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (65577017055 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (65577017055 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (4300345165831760873025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-3142459681 : Int) * (-3142459681 : Int) * (4300345165831760873025 : Int) = (9875052846710621761 : Int) * 65577017055 * 65577017055 := rfl
  have hBridge37 : (q11EdgeS000G008082P02LogY * q11EdgeS000G008082P02LogY) = N3.frac (9875052846710621761) (4300345165831760873025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS000G008082P02LogY ^ 2) = (q11EdgeS000G008082P02LogY * q11EdgeS000G008082P02LogY) := pow_two q11EdgeS000G008082P02LogY
  have hBridge39 : (q11EdgeS000G008082P02LogY ^ 2) = N3.frac (9875052846710621761) (4300345165831760873025) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (4300345165831760873025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (4300345165831760873025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 4300345165831760873025 - (9875052846710621761 : Int) * 1) * (4300345165831760873025 : Int) = (4290470112985050251264 : Int) * 1 * 4300345165831760873025 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS000G008082P02LogY ^ 2)) = N3.frac (4290470112985050251264) (4300345165831760873025) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (414735824231993261684793376367113303129796201642020233586693879689997285001973476893712245035222882340852370248426344846685104848792724609375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (4300345165831760873025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (413783449940214086918843640184358728718726779319284840686154228243359687120441623929384609469832042054687799981703223140380626124800000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (4290470112985050251264 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (2914112306159142217278194998299981695655142342553247590663666092485174212143126715457281575787814944887948115666461741115041 : Int) * 4300345165831760873025 * (413783449940214086918843640184358728718726779319284840686154228243359687120441623929384609469832042054687799981703223140380626124800000000000 : Int) = (2914112306159142217278194998299981695655142342553247590663666092485174212143126715457281575787814944887948115666461741115041 : Int) * 414735824231993261684793376367113303129796201642020233586693879689997285001973476893712245035222882340852370248426344846685104848792724609375 * (4290470112985050251264 : Int) := rfl
  have hBridge50 : (((-q11EdgeS000G008082P02LogY) * q11EdgeS000G008082P02LogP6) / ((1 : Rat) - (q11EdgeS000G008082P02LogY ^ 2))) = N3.frac (2914112306159142217278194998299981695655142342553247590663666092485174212143126715457281575787814944887948115666461741115041) (413783449940214086918843640184358728718726779319284840686154228243359687120441623929384609469832042054687799981703223140380626124800000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (413783449940214086918843640184358728718726779319284840686154228243359687120441623929384609469832042054687799981703223140380626124800000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (206891724970107043459421820092179364359363389659642420343077114121679843560220811964692304734916021027343899990851611570190313062400000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (2914112306159142217278194998299981695655142342553247590663666092485174212143126715457281575787814944887948115666461741115041 : Int) * (206891724970107043459421820092179364359363389659642420343077114121679843560220811964692304734916021027343899990851611570190313062400000000000 : Int) = (2914112306159142217278194998299981695655142342553247590663666092485174212143126715457281575787814944887948115666461741115041 : Int) * 1 * 413783449940214086918843640184358728718726779319284840686154228243359687120441623929384609469832042054687799981703223140380626124800000000000 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS000G008082P02LogY) * q11EdgeS000G008082P02LogP6) / ((1 : Rat) - (q11EdgeS000G008082P02LogY ^ 2)))) = N3.frac (2914112306159142217278194998299981695655142342553247590663666092485174212143126715457281575787814944887948115666461741115041) (206891724970107043459421820092179364359363389659642420343077114121679843560220811964692304734916021027343899990851611570190313062400000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge61 : (q11EdgeS000G008082P02LogK : Rat) = (2 : Rat) := by simp only [q11EdgeS000G008082P02LogK, Int.cast_ofNat]
  have hBridge62 : (q11EdgeS000G008082P02LogK : Rat) = N3.frac (2) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (2 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS000G008082P02LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((998952917985 : Int) * 34359738368 - (31217278687 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 34359738368 := rfl
  have hBridge71 : (q11EdgeS000G008082P02LogUp - q11EdgeS000G008082P02LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (998952917984 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (31217278687 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 34359738368 * (998952917984 : Int) = (1 : Int) * 1099511627776 * (31217278687 : Int) := rfl
  have hBridge77 : ((q11EdgeS000G008082P02LogUp - q11EdgeS000G008082P02LogDown) / q11EdgeS000G008082P02LogDown) = N3.frac (1) (998952917984) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (275039580023234473426292539666594109957500112406615114884407187649652051760510844807544464117110505439149159065478515625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (206891724970107043459421820092179364359363389659642420343077114121679843560220811964692304734916021027343899990851611570190313062400000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (455161794934235495610728004202794601590599457251213324754769651067695655832485786322323070416815246260156579979873545454418688737280000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-26380073959057907862441078528527948540047254938508773931924924286167273879234547399008711641242867839105878811437578792 : Int) * 206891724970107043459421820092179364359363389659642420343077114121679843560220811964692304734916021027343899990851611570190313062400000000000 - (2914112306159142217278194998299981695655142342553247590663666092485174212143126715457281575787814944887948115666461741115041 : Int) * 275039580023234473426292539666594109957500112406615114884407187649652051760510844807544464117110505439149159065478515625) * (455161794934235495610728004202794601590599457251213324754769651067695655832485786322323070416815246260156579979873545454418688737280000000000 : Int) = (-43656268718445369607550302903835476572858233746158018682800351596243567671315104106588109387129769459114997863498701148396340251830226667567 : Int) * 275039580023234473426292539666594109957500112406615114884407187649652051760510844807544464117110505439149159065478515625 * 206891724970107043459421820092179364359363389659642420343077114121679843560220811964692304734916021027343899990851611570190313062400000000000 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS000G008082P02LogY * q11EdgeS000G008082P02LogH0)) - ((2 : Rat) * (((-q11EdgeS000G008082P02LogY) * q11EdgeS000G008082P02LogP6) / ((1 : Rat) - (q11EdgeS000G008082P02LogY ^ 2))))) = N3.frac (-43656268718445369607550302903835476572858233746158018682800351596243567671315104106588109387129769459114997863498701148396340251830226667567) (455161794934235495610728004202794601590599457251213324754769651067695655832485786322323070416815246260156579979873545454418688737280000000000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (2 : Int) * (693147180559945309417 : Int) * (500000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS000G008082P02LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (455161794934235495610728004202794601590599457251213324754769651067695655832485786322323070416815246260156579979873545454418688737280000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (22224697018273217559117578330214580155790989123594400622791486868539826944945595035269681172696056946296708006829762961641537536000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-43656268718445369607550302903835476572858233746158018682800351596243567671315104106588109387129769459114997863498701148396340251830226667567 : Int) * 500000000000000000000 + (693147180559945309417 : Int) * 455161794934235495610728004202794601590599457251213324754769651067695655832485786322323070416815246260156579979873545454418688737280000000000) * (22224697018273217559117578330214580155790989123594400622791486868539826944945595035269681172696056946296708006829762961641537536000000000000000000000 : Int) = (28678318408012367825581146500426848205398350686901905443343311407960766310209227689884252632548805269087565729161218991194605718128473249167984631149 : Int) * 455161794934235495610728004202794601590599457251213324754769651067695655832485786322323070416815246260156579979873545454418688737280000000000 * 500000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS000G008082P02LogY * q11EdgeS000G008082P02LogH0)) - ((2 : Rat) * (((-q11EdgeS000G008082P02LogY) * q11EdgeS000G008082P02LogP6) / ((1 : Rat) - (q11EdgeS000G008082P02LogY ^ 2))))) + ((q11EdgeS000G008082P02LogK : Rat) * L2.lo)) = N3.frac (28678318408012367825581146500426848205398350686901905443343311407960766310209227689884252632548805269087565729161218991194605718128473249167984631149) (22224697018273217559117578330214580155790989123594400622791486868539826944945595035269681172696056946296708006829762961641537536000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (275039580023234473426292539666594109957500112406615114884407187649652051760510844807544464117110505439149159065478515625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (206891724970107043459421820092179364359363389659642420343077114121679843560220811964692304734916021027343899990851611570190313062400000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (325115567810168211150520003001996143993285326608009517681978322191211182737489847373087907440582318757254699985623961038870491955200000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-26380073959057907862441078528527948540047254938508773931924924286167273879234547399008711641242867839105878811437578792 : Int) * 206891724970107043459421820092179364359363389659642420343077114121679843560220811964692304734916021027343899990851611570190313062400000000000 + (2914112306159142217278194998299981695655142342553247590663666092485174212143126715457281575787814944887948115666461741115041 : Int) * 275039580023234473426292539666594109957500112406615114884407187649652051760510844807544464117110505439149159065478515625) * (325115567810168211150520003001996143993285326608009517681978322191211182737489847373087907440582318757254699985623961038870491955200000000000 : Int) = (-31183049084603826275325825574006943249143029447313255571552888829967263393703069408443982826694443890768617426509245458160450942427546972419 : Int) * 275039580023234473426292539666594109957500112406615114884407187649652051760510844807544464117110505439149159065478515625 * 206891724970107043459421820092179364359363389659642420343077114121679843560220811964692304734916021027343899990851611570190313062400000000000 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS000G008082P02LogY * q11EdgeS000G008082P02LogH0)) + ((2 : Rat) * (((-q11EdgeS000G008082P02LogY) * q11EdgeS000G008082P02LogP6) / ((1 : Rat) - (q11EdgeS000G008082P02LogY ^ 2))))) = N3.frac (-31183049084603826275325825574006943249143029447313255571552888829967263393703069408443982826694443890768617426509245458160450942427546972419) (325115567810168211150520003001996143993285326608009517681978322191211182737489847373087907440582318757254699985623961038870491955200000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (325115567810168211150520003001996143993285326608009517681978322191211182737489847373087907440582318757254699985623961038870491955200000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (998952917984 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (2275808974671177478053640021013973007952997286256066623773848255338478279162428931611615352084076231300782899899367727272093443686400000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-31183049084603826275325825574006943249143029447313255571552888829967263393703069408443982826694443890768617426509245458160450942427546972419 : Int) * 998952917984 + (1 : Int) * 325115567810168211150520003001996143993285326608009517681978322191211182737489847373087907440582318757254699985623961038870491955200000000000) * (2275808974671177478053640021013973007952997286256066623773848255338478279162428931611615352084076231300782899899367727272093443686400000000000 : Int) = (-218281343589948589496191856978430452518378797556814956487800659962830064065552203856361542703079189952443282796869164962922616027392828806933 : Int) * 325115567810168211150520003001996143993285326608009517681978322191211182737489847373087907440582318757254699985623961038870491955200000000000 * 998952917984 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS000G008082P02LogY * q11EdgeS000G008082P02LogH0)) + ((2 : Rat) * (((-q11EdgeS000G008082P02LogY) * q11EdgeS000G008082P02LogP6) / ((1 : Rat) - (q11EdgeS000G008082P02LogY ^ 2))))) + ((q11EdgeS000G008082P02LogUp - q11EdgeS000G008082P02LogDown) / q11EdgeS000G008082P02LogDown)) = N3.frac (-218281343589948589496191856978430452518378797556814956487800659962830064065552203856361542703079189952443282796869164962922616027392828806933) (2275808974671177478053640021013973007952997286256066623773848255338478279162428931611615352084076231300782899899367727272093443686400000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (2 : Int) * (693147180559945309418 : Int) * (250000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS000G008082P02LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (250000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (2275808974671177478053640021013973007952997286256066623773848255338478279162428931611615352084076231300782899899367727272093443686400000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (22224697018273217559117578330214580155790989123594400622791486868539826944945595035269681172696056946296708006829762961641537536000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-218281343589948589496191856978430452518378797556814956487800659962830064065552203856361542703079189952443282796869164962922616027392828806933 : Int) * 250000000000000000000 + (346573590279972654709 : Int) * 2275808974671177478053640021013973007952997286256066623773848255338478279162428931611615352084076231300782899899367727272093443686400000000000) * (22224697018273217559117578330214580155790989123594400622791486868539826944945595035269681172696056946296708006829762961641537536000000000000000000000 : Int) = (28678318408034616444195514425134751382175886343308185550199825984043773219765585240541049124647384519149625662997083183007698013358522467775857549971 : Int) * 2275808974671177478053640021013973007952997286256066623773848255338478279162428931611615352084076231300782899899367727272093443686400000000000 * 250000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS000G008082P02LogY * q11EdgeS000G008082P02LogH0)) + ((2 : Rat) * (((-q11EdgeS000G008082P02LogY) * q11EdgeS000G008082P02LogP6) / ((1 : Rat) - (q11EdgeS000G008082P02LogY ^ 2))))) + ((q11EdgeS000G008082P02LogUp - q11EdgeS000G008082P02LogDown) / q11EdgeS000G008082P02LogDown)) + ((q11EdgeS000G008082P02LogK : Rat) * L2.hi)) = N3.frac (28678318408034616444195514425134751382175886343308185550199825984043773219765585240541049124647384519149625662997083183007698013358522467775857549971) (22224697018273217559117578330214580155790989123594400622791486868539826944945595035269681172696056946296708006829762961641537536000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (22224697018273217559117578330214580155790989123594400622791486868539826944945595035269681172696056946296708006829762961641537536000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (1418788500412 : Int) * 22224697018273217559117578330214580155790989123594400622791486868539826944945595035269681172696056946296708006829762961641537536000000000000000000000 ≤ (28678318408012367825581146500426848205398350686901905443343311407960766310209227689884252632548805269087565729161218991194605718128473249167984631149 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5197366242120124746558619717934157894499989516146746193601719165137241425143540024161847276852719329211397623968625338505589654362419459987943194624 rfl
  have hInt115 : (28678318408012367825581146500426848205398350686901905443343311407960766310209227689884252632548805269087565729161218991194605718128473249167984631149 : Int) * 1099511627776 < ((1418788500412 : Int)+1) * 22224697018273217559117578330214580155790989123594400622791486868539826944945595035269681172696056946296708006829762961641537536000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 17027330776153092812558958612280422261290999607447654429189767703402585519802055011107833895843337617085310382861137623135947881637580540012056805375 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS000G008082P02LogY * q11EdgeS000G008082P02LogH0)) - ((2 : Rat) * (((-q11EdgeS000G008082P02LogY) * q11EdgeS000G008082P02LogP6) / ((1 : Rat) - (q11EdgeS000G008082P02LogY ^ 2))))) + ((q11EdgeS000G008082P02LogK : Rat) * L2.lo))) = N3.frac (1418788500412) 1099511627776 := root129_rdn_cert (1418788500412 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (22224697018273217559117578330214580155790989123594400622791486868539826944945595035269681172696056946296708006829762961641537536000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((1418788500414 : Int)-1) * 22224697018273217559117578330214580155790989123594400622791486868539826944945595035269681172696056946296708006829762961641537536000000000000000000000 < (28678318408034616444195514425134751382175886343308185550199825984043773219765585240541049124647384519149625662997083183007698013358522467775857549971 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7435284092297997704390672618189289543858683071365905589707757515563315012320633933767759596829529254456586765222664653379428858501641082913471594495 rfl
  have hInt119 : (28678318408034616444195514425134751382175886343308185550199825984043773219765585240541049124647384519149625662997083183007698013358522467775857549971 : Int) * 1099511627776 ≤ (1418788500414 : Int) * 22224697018273217559117578330214580155790989123594400622791486868539826944945595035269681172696056946296708006829762961641537536000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 14789412925975219854726905712025290611932306052228495033083729352976511932624961101501921575866527691840121241607098308262108677498358917086528405504 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS000G008082P02LogY * q11EdgeS000G008082P02LogH0)) + ((2 : Rat) * (((-q11EdgeS000G008082P02LogY) * q11EdgeS000G008082P02LogP6) / ((1 : Rat) - (q11EdgeS000G008082P02LogY ^ 2))))) + ((q11EdgeS000G008082P02LogUp - q11EdgeS000G008082P02LogDown) / q11EdgeS000G008082P02LogDown)) + ((q11EdgeS000G008082P02LogK : Rat) * L2.hi))) = N3.frac (1418788500414) 1099511627776 := root129_rup_cert (1418788500414 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS000G008082P02LogPositive.lo = N3.frac (354697125103) (274877906944) := rfl
  have hBridge122 : q11EdgeS000G008082P02LogPositive.hi = N3.frac (709394250207) (549755813888) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (1418788500412 : Int) * 274877906944 = (354697125103 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS000G008082P02LogY * q11EdgeS000G008082P02LogH0)) - ((2 : Rat) * (((-q11EdgeS000G008082P02LogY) * q11EdgeS000G008082P02LogP6) / ((1 : Rat) - (q11EdgeS000G008082P02LogY ^ 2))))) + ((q11EdgeS000G008082P02LogK : Rat) * L2.lo))) = q11EdgeS000G008082P02LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (1418788500414 : Int) * 549755813888 = (709394250207 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS000G008082P02LogY * q11EdgeS000G008082P02LogH0)) + ((2 : Rat) * (((-q11EdgeS000G008082P02LogY) * q11EdgeS000G008082P02LogP6) / ((1 : Rat) - (q11EdgeS000G008082P02LogY ^ 2))))) + ((q11EdgeS000G008082P02LogUp - q11EdgeS000G008082P02LogDown) / q11EdgeS000G008082P02LogDown)) + ((q11EdgeS000G008082P02LogK : Rat) * L2.hi))) = q11EdgeS000G008082P02LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS000G008082P02LogValue : QI := ⟨((354697125103 : Rat) / 274877906944), ((709394250207 : Rat) / 549755813888)⟩
theorem q11EdgeS000G008082P02LogValue_exact : logI q11EdgeS000G008082P02LogArgument = q11EdgeS000G008082P02LogValue := by
  refine q11LogI082_exact q11EdgeS000G008082P02LogArgument q11EdgeS000G008082P02LogK q11EdgeS000G008082P02LogPositive q11EdgeS000G008082P02LogValue q11EdgeS000G008082P02LogK_exact q11EdgeS000G008082P02LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G008082P02LogArgument = N3.frac (90861962128262446523419365165522883454061641) (25002125246348756772881966719283316025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (25002125246348756772881966719283316025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 25002125246348756772881966719283316024999999 rfl
  have hInt7 : (0 : Int) * 25002125246348756772881966719283316025000000 < (90861962128262446523419365165522883454061641 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 90861962128262446523419365165522883454061640 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS000G008082P02LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS000G008082P02LogPositive.lo = N3.frac (354697125103) (274877906944) := rfl
  have hBridge10 : q11EdgeS000G008082P02LogPositive.hi = N3.frac (709394250207) (549755813888) := rfl
  have hBridge11 : q11EdgeS000G008082P02LogValue.lo = N3.frac (354697125103) (274877906944) := rfl
  have hBridge12 : q11EdgeS000G008082P02LogValue.hi = N3.frac (709394250207) (549755813888) := rfl
  have hInt13 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (354697125103 : Int) * 274877906944 = (354697125103 : Int) * 274877906944 := rfl
  have hBridge16 : q11EdgeS000G008082P02LogPositive.lo = q11EdgeS000G008082P02LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (709394250207 : Int) * 549755813888 = (709394250207 : Int) * 549755813888 := rfl
  have hBridge20 : q11EdgeS000G008082P02LogPositive.hi = q11EdgeS000G008082P02LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS000G008082P02AtanMagnitude : Rat := ((9531861819419019177629 : Rat) / 74648400950000000000)
def q11EdgeS000G008082P02AtanReduced : Rat := ((74648400950000000000 : Rat) / 9531861819419019177629)
def q11EdgeS000G008082P02AtanRatio : Rat := ((74648400950000000000 : Rat) / 9531861819419019177629)
def q11EdgeS000G008082P02AtanDown : Rat := ((8610782069 : Rat) / 1099511627776)
def q11EdgeS000G008082P02AtanUp : Rat := ((4305391035 : Rat) / 549755813888)
def q11EdgeS000G008082P02AtanIndex : Nat := 0
theorem q11EdgeS000G008082P02AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS000G008082P02AtanArgument = q11EdgeS000G008082P02AtanMagnitude := by
  have hBridge1 : q11EdgeS000G008082P02AtanArgument = N3.frac (9531861819419019177629) (74648400950000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (74648400950000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 74648400949999999999 rfl
  have hInt5 : (0 : Int) * 74648400950000000000 ≤ (9531861819419019177629 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 9531861819419019177629 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS000G008082P02AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS000G008082P02AtanMagnitude = N3.frac (9531861819419019177629) (74648400950000000000) := rfl
  have hInt8 : (74648400950000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (74648400950000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (9531861819419019177629 : Int) * 74648400950000000000 = (9531861819419019177629 : Int) * 74648400950000000000 := rfl
  have hBridge11 : q11EdgeS000G008082P02AtanArgument = q11EdgeS000G008082P02AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS000G008082P02AtanReduced_exact : q11AtanPArg082 q11EdgeS000G008082P02AtanMagnitude = q11EdgeS000G008082P02AtanReduced := by
  have hBridge1 : q11EdgeS000G008082P02AtanMagnitude = N3.frac (9531861819419019177629) (74648400950000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (74648400950000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 74648400949999999999 rfl
  have hInt5 : (1 : Int) * 74648400950000000000 < (9531861819419019177629 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 9457213418469019177628 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS000G008082P02AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (74648400950000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (9531861819419019177629 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (9531861819419019177629 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 74648400950000000000 * (9531861819419019177629 : Int) = (74648400950000000000 : Int) * 1 * (9531861819419019177629 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS000G008082P02AtanMagnitude) = N3.frac (74648400950000000000) (9531861819419019177629) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS000G008082P02AtanReduced = N3.frac (74648400950000000000) (9531861819419019177629) := rfl
  have hInt14 : (9531861819419019177629 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9531861819419019177629 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (74648400950000000000 : Int) * 9531861819419019177629 = (74648400950000000000 : Int) * 9531861819419019177629 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS000G008082P02AtanMagnitude) = q11EdgeS000G008082P02AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS000G008082P02AtanIndex_exact : atIdx q11EdgeS000G008082P02AtanReduced = q11EdgeS000G008082P02AtanIndex := by
  have hBridge1 : q11EdgeS000G008082P02AtanReduced = N3.frac (74648400950000000000) (9531861819419019177629) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (9531861819419019177629 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 9531861819419019177628 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (74648400950000000000 : Int) * 8 < (1 : Int) * 9531861819419019177629 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 8934674611819019177628 rfl
  have hBridge13 : q11EdgeS000G008082P02AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS000G008082P02AtanIndex]
theorem q11EdgeS000G008082P02AtanRatio_exact : (q11EdgeS000G008082P02AtanReduced - (q11EdgeS000G008082P02AtanIndex : Rat) / 4) / (1 + q11EdgeS000G008082P02AtanReduced * ((q11EdgeS000G008082P02AtanIndex : Rat) / 4)) = q11EdgeS000G008082P02AtanRatio := by
  have hBridge1 : q11EdgeS000G008082P02AtanReduced = N3.frac (74648400950000000000) (9531861819419019177629) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS000G008082P02AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS000G008082P02AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS000G008082P02AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS000G008082P02AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (9531861819419019177629 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9531861819419019177629 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((74648400950000000000 : Int) * 1 - (0 : Int) * 9531861819419019177629) * (9531861819419019177629 : Int) = (74648400950000000000 : Int) * 9531861819419019177629 * 1 := rfl
  have hBridge16 : (q11EdgeS000G008082P02AtanReduced - ((q11EdgeS000G008082P02AtanIndex : Rat) / (4 : Rat))) = N3.frac (74648400950000000000) (9531861819419019177629) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (9531861819419019177629 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (74648400950000000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 9531861819419019177629 * 1 := rfl
  have hBridge22 : (q11EdgeS000G008082P02AtanReduced * ((q11EdgeS000G008082P02AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS000G008082P02AtanReduced * ((q11EdgeS000G008082P02AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (9531861819419019177629 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (9531861819419019177629 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (74648400950000000000 : Int) * 1 * (9531861819419019177629 : Int) = (74648400950000000000 : Int) * 9531861819419019177629 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS000G008082P02AtanReduced - ((q11EdgeS000G008082P02AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS000G008082P02AtanReduced * ((q11EdgeS000G008082P02AtanIndex : Rat) / (4 : Rat))))) = N3.frac (74648400950000000000) (9531861819419019177629) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS000G008082P02AtanRatio = N3.frac (74648400950000000000) (9531861819419019177629) := rfl
  have hInt35 : (9531861819419019177629 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (9531861819419019177629 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (74648400950000000000 : Int) * 9531861819419019177629 = (74648400950000000000 : Int) * 9531861819419019177629 := rfl
  have hBridge38 : ((q11EdgeS000G008082P02AtanReduced - ((q11EdgeS000G008082P02AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS000G008082P02AtanReduced * ((q11EdgeS000G008082P02AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS000G008082P02AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS000G008082P02AtanDown_exact : rdn q11EdgeS000G008082P02AtanRatio = q11EdgeS000G008082P02AtanDown := by
  have hBridge1 : q11EdgeS000G008082P02AtanRatio = N3.frac (74648400950000000000) (9531861819419019177629) := rfl
  have hInt2 : 0 < (9531861819419019177629 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (8610782069 : Int) * 9531861819419019177629 ≤ (74648400950000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 570998454905080865599 rfl
  have hInt4 : (74648400950000000000 : Int) * 1099511627776 < ((8610782069 : Int)+1) * 9531861819419019177629 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 8960863364513938312029 rfl
  have hBridge5 : (rdn q11EdgeS000G008082P02AtanRatio) = N3.frac (8610782069) 1099511627776 := root129_rdn_cert (8610782069 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS000G008082P02AtanDown = N3.frac (8610782069) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (8610782069 : Int) * 1099511627776 = (8610782069 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS000G008082P02AtanRatio) = q11EdgeS000G008082P02AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS000G008082P02AtanUp_exact : rup q11EdgeS000G008082P02AtanRatio = q11EdgeS000G008082P02AtanUp := by
  have hBridge1 : q11EdgeS000G008082P02AtanRatio = N3.frac (74648400950000000000) (9531861819419019177629) := rfl
  have hInt2 : 0 < (9531861819419019177629 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((8610782070 : Int)-1) * 9531861819419019177629 < (74648400950000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 570998454905080865598 rfl
  have hInt4 : (74648400950000000000 : Int) * 1099511627776 ≤ (8610782070 : Int) * 9531861819419019177629 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 8960863364513938312030 rfl
  have hBridge5 : (rup q11EdgeS000G008082P02AtanRatio) = N3.frac (8610782070) 1099511627776 := root129_rup_cert (8610782070 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS000G008082P02AtanUp = N3.frac (4305391035) (549755813888) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (8610782070 : Int) * 549755813888 = (4305391035 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS000G008082P02AtanRatio) = q11EdgeS000G008082P02AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS000G008082P02AtanH0 : Rat := ((8947312912364913039975495463950079477172480073874018309633839685619552185869994227021200404226625386584327621416751665442813 : Rat) / (3465 * 2 ^ 400))
def q11EdgeS000G008082P02AtanH1 : Rat := ((2466974244777557683116900964717011328130933369922540870186146122684215004477193013511613037597807707 : Rat) / (3465 * 2 ^ 320))
def q11EdgeS000G008082P02AtanH2 : Rat := ((1224371378335003768799736491670278393987781147355745529083368146609995018893 : Rat) / (3465 * 2 ^ 240))
def q11EdgeS000G008082P02AtanH3 : Rat := ((144681760432270390083164688308044535090949881724175 : Rat) / (693 * 2 ^ 160))
def q11EdgeS000G008082P02AtanH4 : Rat := ((13297516705650362614481087 : Rat) / (99 * 2 ^ 80))
def q11EdgeS000G008082P02AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS000G008082P02AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS000G008082P02AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS000G008082P02AtanP1 : Rat := ((74145567839811920761 : Rat) / (1 * 2 ^ 80))
def q11EdgeS000G008082P02AtanP2 : Rat := ((5497565230288151781650895226280142819121 : Rat) / (1 * 2 ^ 160))
def q11EdgeS000G008082P02AtanP3 : Rat := ((407620095736121402789747863859077085702197452606408407671081 : Rat) / (1 * 2 ^ 240))
def q11EdgeS000G008082P02AtanP4 : Rat := ((30223223461273219331616058638009976002485284437782432332208560831797061323212641 : Rat) / (1 * 2 ^ 320))
def q11EdgeS000G008082P02AtanP5 : Rat := ((2240918065485628735858814719515016241340228373122337901242222601462165058142373441714959273445539801 : Rat) / (1 * 2 ^ 400))
def q11EdgeS000G008082P02AtanP6 : Rat := ((166154142447924777815255298229714350737105332656691226983455378802727748130221290109862990401521821465399969806283708561 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS000G008082P02AtanH6_exact : hsum (-q11EdgeS000G008082P02AtanDown ^ 2) 6 0 = q11EdgeS000G008082P02AtanH6 := by
  have hBridge1 : q11EdgeS000G008082P02AtanDown = N3.frac (8610782069) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (8610782069 : Int) * (8610782069 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (74145567839811920761 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G008082P02AtanDown * q11EdgeS000G008082P02AtanDown) = N3.frac (74145567839811920761) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G008082P02AtanDown ^ 2) = (q11EdgeS000G008082P02AtanDown * q11EdgeS000G008082P02AtanDown) := pow_two q11EdgeS000G008082P02AtanDown
  have hBridge8 : (q11EdgeS000G008082P02AtanDown ^ 2) = N3.frac (74145567839811920761) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G008082P02AtanDown ^ 2)) = N3.frac (-74145567839811920761) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (74145567839811920761) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G008082P02AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS000G008082P02AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS000G008082P02AtanH5_exact : hsum (-q11EdgeS000G008082P02AtanDown ^ 2) 5 1 = q11EdgeS000G008082P02AtanH5 := by
  have hBridge1 : q11EdgeS000G008082P02AtanDown = N3.frac (8610782069) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (8610782069 : Int) * (8610782069 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (74145567839811920761 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G008082P02AtanDown * q11EdgeS000G008082P02AtanDown) = N3.frac (74145567839811920761) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G008082P02AtanDown ^ 2) = (q11EdgeS000G008082P02AtanDown * q11EdgeS000G008082P02AtanDown) := pow_two q11EdgeS000G008082P02AtanDown
  have hBridge8 : (q11EdgeS000G008082P02AtanDown ^ 2) = N3.frac (74145567839811920761) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G008082P02AtanDown ^ 2)) = N3.frac (-74145567839811920761) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (74145567839811920761) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G008082P02AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G008082P02AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-74145567839811920761 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS000G008082P02AtanDown ^ 2)) * q11EdgeS000G008082P02AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS000G008082P02AtanDown ^ 2)) * q11EdgeS000G008082P02AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS000G008082P02AtanDown ^ 2)) * q11EdgeS000G008082P02AtanH6)) = q11EdgeS000G008082P02AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G008082P02AtanDown ^ 2) 5 0 q11EdgeS000G008082P02AtanH6 q11EdgeS000G008082P02AtanH5 q11EdgeS000G008082P02AtanH6_exact hBridge33
private theorem root158SharedFracBridge_9233234acdbc0729 : q11EdgeS000G008082P02AtanH4 = N3.frac (13297516705650362614481087) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS000G008082P02AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G008082P02AtanH4_exact : hsum (-q11EdgeS000G008082P02AtanDown ^ 2) 4 2 = q11EdgeS000G008082P02AtanH4 := by
  have hBridge1 : q11EdgeS000G008082P02AtanDown = N3.frac (8610782069) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (8610782069 : Int) * (8610782069 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (74145567839811920761 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G008082P02AtanDown * q11EdgeS000G008082P02AtanDown) = N3.frac (74145567839811920761) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G008082P02AtanDown ^ 2) = (q11EdgeS000G008082P02AtanDown * q11EdgeS000G008082P02AtanDown) := pow_two q11EdgeS000G008082P02AtanDown
  have hBridge8 : (q11EdgeS000G008082P02AtanDown ^ 2) = N3.frac (74145567839811920761) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G008082P02AtanDown ^ 2)) = N3.frac (-74145567839811920761) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (74145567839811920761) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G008082P02AtanH4 = N3.frac (13297516705650362614481087) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_9233234acdbc0729
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G008082P02AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-74145567839811920761 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-74145567839811920761 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS000G008082P02AtanDown ^ 2)) * q11EdgeS000G008082P02AtanH5) = N3.frac (-74145567839811920761) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-74145567839811920761 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13297516705650362614481087 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS000G008082P02AtanDown ^ 2)) * q11EdgeS000G008082P02AtanH5)) = N3.frac (13297516705650362614481087) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (13297516705650362614481087 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13297516705650362614481087 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS000G008082P02AtanDown ^ 2)) * q11EdgeS000G008082P02AtanH5)) = q11EdgeS000G008082P02AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G008082P02AtanDown ^ 2) 4 1 q11EdgeS000G008082P02AtanH5 q11EdgeS000G008082P02AtanH4 q11EdgeS000G008082P02AtanH5_exact hBridge33
private theorem root158SharedFracBridge_a1e1a0150d27a5b9 : q11EdgeS000G008082P02AtanH3 = N3.frac (144681760432270390083164688308044535090949881724175) (((693 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS000G008082P02AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G008082P02AtanH3_exact : hsum (-q11EdgeS000G008082P02AtanDown ^ 2) 3 3 = q11EdgeS000G008082P02AtanH3 := by
  have hBridge1 : q11EdgeS000G008082P02AtanDown = N3.frac (8610782069) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (8610782069 : Int) * (8610782069 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (74145567839811920761 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G008082P02AtanDown * q11EdgeS000G008082P02AtanDown) = N3.frac (74145567839811920761) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G008082P02AtanDown ^ 2) = (q11EdgeS000G008082P02AtanDown * q11EdgeS000G008082P02AtanDown) := pow_two q11EdgeS000G008082P02AtanDown
  have hBridge8 : (q11EdgeS000G008082P02AtanDown ^ 2) = N3.frac (74145567839811920761) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G008082P02AtanDown ^ 2)) = N3.frac (-74145567839811920761) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (74145567839811920761) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G008082P02AtanH3 = N3.frac (144681760432270390083164688308044535090949881724175) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_a1e1a0150d27a5b9
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G008082P02AtanH4 = N3.frac (13297516705650362614481087) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_9233234acdbc0729
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-74145567839811920761 : Int) * (13297516705650362614481087 : Int) * (((99 * 2 ^ 160 : Nat) : Int) : Int) = (-985951926999831285730018695354836426777147207 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G008082P02AtanDown ^ 2)) * q11EdgeS000G008082P02AtanH4) = N3.frac (-985951926999831285730018695354836426777147207) (((99 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 160 : Nat) : Int) + (-985951926999831285730018695354836426777147207 : Int) * 7) * (((693 * 2 ^ 160 : Nat) : Int) : Int) = (144681760432270390083164688308044535090949881724175 : Int) * 7 * ((99 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS000G008082P02AtanDown ^ 2)) * q11EdgeS000G008082P02AtanH4)) = N3.frac (144681760432270390083164688308044535090949881724175) (((693 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (144681760432270390083164688308044535090949881724175 : Int) * ((693 * 2 ^ 160 : Nat) : Int) = (144681760432270390083164688308044535090949881724175 : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS000G008082P02AtanDown ^ 2)) * q11EdgeS000G008082P02AtanH4)) = q11EdgeS000G008082P02AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G008082P02AtanDown ^ 2) 3 2 q11EdgeS000G008082P02AtanH4 q11EdgeS000G008082P02AtanH3 q11EdgeS000G008082P02AtanH4_exact hBridge33
private theorem root158SharedFracBridge_e275977a45dcd285 : q11EdgeS000G008082P02AtanH2 = N3.frac (1224371378335003768799736491670278393987781147355745529083368146609995018893) (((3465 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS000G008082P02AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G008082P02AtanH2_exact : hsum (-q11EdgeS000G008082P02AtanDown ^ 2) 2 4 = q11EdgeS000G008082P02AtanH2 := by
  have hBridge1 : q11EdgeS000G008082P02AtanDown = N3.frac (8610782069) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (8610782069 : Int) * (8610782069 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (74145567839811920761 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G008082P02AtanDown * q11EdgeS000G008082P02AtanDown) = N3.frac (74145567839811920761) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G008082P02AtanDown ^ 2) = (q11EdgeS000G008082P02AtanDown * q11EdgeS000G008082P02AtanDown) := pow_two q11EdgeS000G008082P02AtanDown
  have hBridge8 : (q11EdgeS000G008082P02AtanDown ^ 2) = N3.frac (74145567839811920761) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G008082P02AtanDown ^ 2)) = N3.frac (-74145567839811920761) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (74145567839811920761) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G008082P02AtanH2 = N3.frac (1224371378335003768799736491670278393987781147355745529083368146609995018893) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_e275977a45dcd285
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G008082P02AtanH3 = N3.frac (144681760432270390083164688308044535090949881724175) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_a1e1a0150d27a5b9
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-74145567839811920761 : Int) * (144681760432270390083164688308044535090949881724175 : Int) * (((693 * 2 ^ 240 : Nat) : Int) : Int) = (-10727511283314320297735268912827496133038635811681778980990177158097175 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G008082P02AtanDown ^ 2)) * q11EdgeS000G008082P02AtanH3) = N3.frac (-10727511283314320297735268912827496133038635811681778980990177158097175) (((693 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 240 : Nat) : Int) + (-10727511283314320297735268912827496133038635811681778980990177158097175 : Int) * 5) * (((3465 * 2 ^ 240 : Nat) : Int) : Int) = (1224371378335003768799736491670278393987781147355745529083368146609995018893 : Int) * 5 * ((693 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS000G008082P02AtanDown ^ 2)) * q11EdgeS000G008082P02AtanH3)) = N3.frac (1224371378335003768799736491670278393987781147355745529083368146609995018893) (((3465 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (1224371378335003768799736491670278393987781147355745529083368146609995018893 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) = (1224371378335003768799736491670278393987781147355745529083368146609995018893 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS000G008082P02AtanDown ^ 2)) * q11EdgeS000G008082P02AtanH3)) = q11EdgeS000G008082P02AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G008082P02AtanDown ^ 2) 2 3 q11EdgeS000G008082P02AtanH3 q11EdgeS000G008082P02AtanH2 q11EdgeS000G008082P02AtanH3_exact hBridge33
private theorem root158SharedFracBridge_d96bf6110c2c651a : q11EdgeS000G008082P02AtanH1 = N3.frac (2466974244777557683116900964717011328130933369922540870186146122684215004477193013511613037597807707) (((3465 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS000G008082P02AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G008082P02AtanH1_exact : hsum (-q11EdgeS000G008082P02AtanDown ^ 2) 1 5 = q11EdgeS000G008082P02AtanH1 := by
  have hBridge1 : q11EdgeS000G008082P02AtanDown = N3.frac (8610782069) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (8610782069 : Int) * (8610782069 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (74145567839811920761 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G008082P02AtanDown * q11EdgeS000G008082P02AtanDown) = N3.frac (74145567839811920761) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G008082P02AtanDown ^ 2) = (q11EdgeS000G008082P02AtanDown * q11EdgeS000G008082P02AtanDown) := pow_two q11EdgeS000G008082P02AtanDown
  have hBridge8 : (q11EdgeS000G008082P02AtanDown ^ 2) = N3.frac (74145567839811920761) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G008082P02AtanDown ^ 2)) = N3.frac (-74145567839811920761) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (74145567839811920761) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G008082P02AtanH1 = N3.frac (2466974244777557683116900964717011328130933369922540870186146122684215004477193013511613037597807707) (((3465 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_d96bf6110c2c651a
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G008082P02AtanH2 = N3.frac (1224371378335003768799736491670278393987781147355745529083368146609995018893) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_e275977a45dcd285
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-74145567839811920761 : Int) * (1224371378335003768799736491670278393987781147355745529083368146609995018893 : Int) * (((3465 * 2 ^ 320 : Nat) : Int) : Int) = (-90781711093462049349105908821364235190353399393079102686934350448778799446821764908172813937573 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G008082P02AtanDown ^ 2)) * q11EdgeS000G008082P02AtanH2) = N3.frac (-90781711093462049349105908821364235190353399393079102686934350448778799446821764908172813937573) (((3465 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) + (-90781711093462049349105908821364235190353399393079102686934350448778799446821764908172813937573 : Int) * 3) * (((3465 * 2 ^ 320 : Nat) : Int) : Int) = (2466974244777557683116900964717011328130933369922540870186146122684215004477193013511613037597807707 : Int) * 3 * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS000G008082P02AtanDown ^ 2)) * q11EdgeS000G008082P02AtanH2)) = N3.frac (2466974244777557683116900964717011328130933369922540870186146122684215004477193013511613037597807707) (((3465 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (2466974244777557683116900964717011328130933369922540870186146122684215004477193013511613037597807707 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) = (2466974244777557683116900964717011328130933369922540870186146122684215004477193013511613037597807707 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS000G008082P02AtanDown ^ 2)) * q11EdgeS000G008082P02AtanH2)) = q11EdgeS000G008082P02AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G008082P02AtanDown ^ 2) 1 4 q11EdgeS000G008082P02AtanH2 q11EdgeS000G008082P02AtanH1 q11EdgeS000G008082P02AtanH2_exact hBridge33
private theorem root158SharedFracBridge_0f38f02bd042c752 : q11EdgeS000G008082P02AtanH0 = N3.frac (8947312912364913039975495463950079477172480073874018309633839685619552185869994227021200404226625386584327621416751665442813) (((3465 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS000G008082P02AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G008082P02AtanH0_exact : hsum (-q11EdgeS000G008082P02AtanDown ^ 2) 0 6 = q11EdgeS000G008082P02AtanH0 := by
  have hBridge1 : q11EdgeS000G008082P02AtanDown = N3.frac (8610782069) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (8610782069 : Int) * (8610782069 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (74145567839811920761 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G008082P02AtanDown * q11EdgeS000G008082P02AtanDown) = N3.frac (74145567839811920761) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G008082P02AtanDown ^ 2) = (q11EdgeS000G008082P02AtanDown * q11EdgeS000G008082P02AtanDown) := pow_two q11EdgeS000G008082P02AtanDown
  have hBridge8 : (q11EdgeS000G008082P02AtanDown ^ 2) = N3.frac (74145567839811920761) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G008082P02AtanDown ^ 2)) = N3.frac (-74145567839811920761) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (74145567839811920761) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G008082P02AtanH0 = N3.frac (8947312912364913039975495463950079477172480073874018309633839685619552185869994227021200404226625386584327621416751665442813) (((3465 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_0f38f02bd042c752
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G008082P02AtanH1 = N3.frac (2466974244777557683116900964717011328130933369922540870186146122684215004477193013511613037597807707) (((3465 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_d96bf6110c2c651a
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-74145567839811920761 : Int) * (2466974244777557683116900964717011328130933369922540870186146122684215004477193013511613037597807707 : Int) * (((3465 * 2 ^ 400 : Nat) : Int) : Int) = (-182915206225223182264467040356667379950498279241162324394984793791824418360512370520744889052199341076869468818399105027 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G008082P02AtanDown ^ 2)) * q11EdgeS000G008082P02AtanH1) = N3.frac (-182915206225223182264467040356667379950498279241162324394984793791824418360512370520744889052199341076869468818399105027) (((3465 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) + (-182915206225223182264467040356667379950498279241162324394984793791824418360512370520744889052199341076869468818399105027 : Int) * 1) * (((3465 * 2 ^ 400 : Nat) : Int) : Int) = (8947312912364913039975495463950079477172480073874018309633839685619552185869994227021200404226625386584327621416751665442813 : Int) * 1 * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS000G008082P02AtanDown ^ 2)) * q11EdgeS000G008082P02AtanH1)) = N3.frac (8947312912364913039975495463950079477172480073874018309633839685619552185869994227021200404226625386584327621416751665442813) (((3465 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (8947312912364913039975495463950079477172480073874018309633839685619552185869994227021200404226625386584327621416751665442813 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) = (8947312912364913039975495463950079477172480073874018309633839685619552185869994227021200404226625386584327621416751665442813 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS000G008082P02AtanDown ^ 2)) * q11EdgeS000G008082P02AtanH1)) = q11EdgeS000G008082P02AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G008082P02AtanDown ^ 2) 0 5 q11EdgeS000G008082P02AtanH1 q11EdgeS000G008082P02AtanH0 q11EdgeS000G008082P02AtanH1_exact hBridge33
theorem q11EdgeS000G008082P02AtanP0_exact : (q11EdgeS000G008082P02AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS000G008082P02AtanP0 := by
  have hBridge1 : q11EdgeS000G008082P02AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS000G008082P02AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_b373e4ecca6674d0 : q11EdgeS000G008082P02AtanP1 = N3.frac (74145567839811920761) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS000G008082P02AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G008082P02AtanP1_exact : (q11EdgeS000G008082P02AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS000G008082P02AtanP1 := by
  have hBridge1 : q11EdgeS000G008082P02AtanP1 = N3.frac (74145567839811920761) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_b373e4ecca6674d0
  have hBridge2 : q11EdgeS000G008082P02AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS000G008082P02AtanDown = N3.frac (8610782069) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (8610782069 : Int) * (8610782069 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (74145567839811920761 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G008082P02AtanDown * q11EdgeS000G008082P02AtanDown) = N3.frac (74145567839811920761) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G008082P02AtanDown ^ 2) = (q11EdgeS000G008082P02AtanDown * q11EdgeS000G008082P02AtanDown) := pow_two q11EdgeS000G008082P02AtanDown
  have hBridge10 : (q11EdgeS000G008082P02AtanDown ^ 2) = N3.frac (74145567839811920761) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (74145567839811920761 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (74145567839811920761 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G008082P02AtanP0 * (q11EdgeS000G008082P02AtanDown ^ 2)) = N3.frac (74145567839811920761) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (74145567839811920761 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (74145567839811920761 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G008082P02AtanP0 * (q11EdgeS000G008082P02AtanDown ^ 2)) = q11EdgeS000G008082P02AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G008082P02AtanDown ^ 2) 0 q11EdgeS000G008082P02AtanP0 q11EdgeS000G008082P02AtanP1 q11EdgeS000G008082P02AtanP0_exact hBridge19
private theorem root158SharedFracBridge_e9a1c2d95c493971 : q11EdgeS000G008082P02AtanP2 = N3.frac (5497565230288151781650895226280142819121) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS000G008082P02AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G008082P02AtanP2_exact : (q11EdgeS000G008082P02AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS000G008082P02AtanP2 := by
  have hBridge1 : q11EdgeS000G008082P02AtanP2 = N3.frac (5497565230288151781650895226280142819121) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_e9a1c2d95c493971
  have hBridge2 : q11EdgeS000G008082P02AtanP1 = N3.frac (74145567839811920761) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_b373e4ecca6674d0
  have hBridge3 : q11EdgeS000G008082P02AtanDown = N3.frac (8610782069) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (8610782069 : Int) * (8610782069 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (74145567839811920761 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G008082P02AtanDown * q11EdgeS000G008082P02AtanDown) = N3.frac (74145567839811920761) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G008082P02AtanDown ^ 2) = (q11EdgeS000G008082P02AtanDown * q11EdgeS000G008082P02AtanDown) := pow_two q11EdgeS000G008082P02AtanDown
  have hBridge10 : (q11EdgeS000G008082P02AtanDown ^ 2) = N3.frac (74145567839811920761) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (74145567839811920761 : Int) * (74145567839811920761 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (5497565230288151781650895226280142819121 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G008082P02AtanP1 * (q11EdgeS000G008082P02AtanDown ^ 2)) = N3.frac (5497565230288151781650895226280142819121) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (5497565230288151781650895226280142819121 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (5497565230288151781650895226280142819121 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G008082P02AtanP1 * (q11EdgeS000G008082P02AtanDown ^ 2)) = q11EdgeS000G008082P02AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G008082P02AtanDown ^ 2) 1 q11EdgeS000G008082P02AtanP1 q11EdgeS000G008082P02AtanP2 q11EdgeS000G008082P02AtanP1_exact hBridge19
private theorem root158SharedFracBridge_8dc553c04f8bbac6 : q11EdgeS000G008082P02AtanP3 = N3.frac (407620095736121402789747863859077085702197452606408407671081) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS000G008082P02AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G008082P02AtanP3_exact : (q11EdgeS000G008082P02AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS000G008082P02AtanP3 := by
  have hBridge1 : q11EdgeS000G008082P02AtanP3 = N3.frac (407620095736121402789747863859077085702197452606408407671081) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_8dc553c04f8bbac6
  have hBridge2 : q11EdgeS000G008082P02AtanP2 = N3.frac (5497565230288151781650895226280142819121) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_e9a1c2d95c493971
  have hBridge3 : q11EdgeS000G008082P02AtanDown = N3.frac (8610782069) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (8610782069 : Int) * (8610782069 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (74145567839811920761 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G008082P02AtanDown * q11EdgeS000G008082P02AtanDown) = N3.frac (74145567839811920761) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G008082P02AtanDown ^ 2) = (q11EdgeS000G008082P02AtanDown * q11EdgeS000G008082P02AtanDown) := pow_two q11EdgeS000G008082P02AtanDown
  have hBridge10 : (q11EdgeS000G008082P02AtanDown ^ 2) = N3.frac (74145567839811920761) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (5497565230288151781650895226280142819121 : Int) * (74145567839811920761 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (407620095736121402789747863859077085702197452606408407671081 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G008082P02AtanP2 * (q11EdgeS000G008082P02AtanDown ^ 2)) = N3.frac (407620095736121402789747863859077085702197452606408407671081) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (407620095736121402789747863859077085702197452606408407671081 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (407620095736121402789747863859077085702197452606408407671081 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G008082P02AtanP2 * (q11EdgeS000G008082P02AtanDown ^ 2)) = q11EdgeS000G008082P02AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G008082P02AtanDown ^ 2) 2 q11EdgeS000G008082P02AtanP2 q11EdgeS000G008082P02AtanP3 q11EdgeS000G008082P02AtanP2_exact hBridge19
private theorem root158SharedFracBridge_66a5c4ecea9017fc : q11EdgeS000G008082P02AtanP4 = N3.frac (30223223461273219331616058638009976002485284437782432332208560831797061323212641) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS000G008082P02AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G008082P02AtanP4_exact : (q11EdgeS000G008082P02AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS000G008082P02AtanP4 := by
  have hBridge1 : q11EdgeS000G008082P02AtanP4 = N3.frac (30223223461273219331616058638009976002485284437782432332208560831797061323212641) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_66a5c4ecea9017fc
  have hBridge2 : q11EdgeS000G008082P02AtanP3 = N3.frac (407620095736121402789747863859077085702197452606408407671081) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_8dc553c04f8bbac6
  have hBridge3 : q11EdgeS000G008082P02AtanDown = N3.frac (8610782069) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (8610782069 : Int) * (8610782069 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (74145567839811920761 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G008082P02AtanDown * q11EdgeS000G008082P02AtanDown) = N3.frac (74145567839811920761) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G008082P02AtanDown ^ 2) = (q11EdgeS000G008082P02AtanDown * q11EdgeS000G008082P02AtanDown) := pow_two q11EdgeS000G008082P02AtanDown
  have hBridge10 : (q11EdgeS000G008082P02AtanDown ^ 2) = N3.frac (74145567839811920761) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (407620095736121402789747863859077085702197452606408407671081 : Int) * (74145567839811920761 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (30223223461273219331616058638009976002485284437782432332208560831797061323212641 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G008082P02AtanP3 * (q11EdgeS000G008082P02AtanDown ^ 2)) = N3.frac (30223223461273219331616058638009976002485284437782432332208560831797061323212641) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (30223223461273219331616058638009976002485284437782432332208560831797061323212641 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (30223223461273219331616058638009976002485284437782432332208560831797061323212641 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G008082P02AtanP3 * (q11EdgeS000G008082P02AtanDown ^ 2)) = q11EdgeS000G008082P02AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G008082P02AtanDown ^ 2) 3 q11EdgeS000G008082P02AtanP3 q11EdgeS000G008082P02AtanP4 q11EdgeS000G008082P02AtanP3_exact hBridge19
private theorem root158SharedFracBridge_8a7f9e18227504a7 : q11EdgeS000G008082P02AtanP5 = N3.frac (2240918065485628735858814719515016241340228373122337901242222601462165058142373441714959273445539801) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS000G008082P02AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G008082P02AtanP5_exact : (q11EdgeS000G008082P02AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS000G008082P02AtanP5 := by
  have hBridge1 : q11EdgeS000G008082P02AtanP5 = N3.frac (2240918065485628735858814719515016241340228373122337901242222601462165058142373441714959273445539801) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_8a7f9e18227504a7
  have hBridge2 : q11EdgeS000G008082P02AtanP4 = N3.frac (30223223461273219331616058638009976002485284437782432332208560831797061323212641) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_66a5c4ecea9017fc
  have hBridge3 : q11EdgeS000G008082P02AtanDown = N3.frac (8610782069) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (8610782069 : Int) * (8610782069 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (74145567839811920761 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G008082P02AtanDown * q11EdgeS000G008082P02AtanDown) = N3.frac (74145567839811920761) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G008082P02AtanDown ^ 2) = (q11EdgeS000G008082P02AtanDown * q11EdgeS000G008082P02AtanDown) := pow_two q11EdgeS000G008082P02AtanDown
  have hBridge10 : (q11EdgeS000G008082P02AtanDown ^ 2) = N3.frac (74145567839811920761) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (30223223461273219331616058638009976002485284437782432332208560831797061323212641 : Int) * (74145567839811920761 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (2240918065485628735858814719515016241340228373122337901242222601462165058142373441714959273445539801 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G008082P02AtanP4 * (q11EdgeS000G008082P02AtanDown ^ 2)) = N3.frac (2240918065485628735858814719515016241340228373122337901242222601462165058142373441714959273445539801) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (2240918065485628735858814719515016241340228373122337901242222601462165058142373441714959273445539801 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (2240918065485628735858814719515016241340228373122337901242222601462165058142373441714959273445539801 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G008082P02AtanP4 * (q11EdgeS000G008082P02AtanDown ^ 2)) = q11EdgeS000G008082P02AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G008082P02AtanDown ^ 2) 4 q11EdgeS000G008082P02AtanP4 q11EdgeS000G008082P02AtanP5 q11EdgeS000G008082P02AtanP4_exact hBridge19
private theorem root158SharedFracBridge_185d03de5f7320ce : q11EdgeS000G008082P02AtanP6 = N3.frac (166154142447924777815255298229714350737105332656691226983455378802727748130221290109862990401521821465399969806283708561) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS000G008082P02AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G008082P02AtanP6_exact : (q11EdgeS000G008082P02AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS000G008082P02AtanP6 := by
  have hBridge1 : q11EdgeS000G008082P02AtanP6 = N3.frac (166154142447924777815255298229714350737105332656691226983455378802727748130221290109862990401521821465399969806283708561) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_185d03de5f7320ce
  have hBridge2 : q11EdgeS000G008082P02AtanP5 = N3.frac (2240918065485628735858814719515016241340228373122337901242222601462165058142373441714959273445539801) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_8a7f9e18227504a7
  have hBridge3 : q11EdgeS000G008082P02AtanDown = N3.frac (8610782069) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (8610782069 : Int) * (8610782069 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (74145567839811920761 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G008082P02AtanDown * q11EdgeS000G008082P02AtanDown) = N3.frac (74145567839811920761) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G008082P02AtanDown ^ 2) = (q11EdgeS000G008082P02AtanDown * q11EdgeS000G008082P02AtanDown) := pow_two q11EdgeS000G008082P02AtanDown
  have hBridge10 : (q11EdgeS000G008082P02AtanDown ^ 2) = N3.frac (74145567839811920761) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (2240918065485628735858814719515016241340228373122337901242222601462165058142373441714959273445539801 : Int) * (74145567839811920761 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (166154142447924777815255298229714350737105332656691226983455378802727748130221290109862990401521821465399969806283708561 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G008082P02AtanP5 * (q11EdgeS000G008082P02AtanDown ^ 2)) = N3.frac (166154142447924777815255298229714350737105332656691226983455378802727748130221290109862990401521821465399969806283708561) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (166154142447924777815255298229714350737105332656691226983455378802727748130221290109862990401521821465399969806283708561 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (166154142447924777815255298229714350737105332656691226983455378802727748130221290109862990401521821465399969806283708561 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G008082P02AtanP5 * (q11EdgeS000G008082P02AtanDown ^ 2)) = q11EdgeS000G008082P02AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G008082P02AtanDown ^ 2) 5 q11EdgeS000G008082P02AtanP5 q11EdgeS000G008082P02AtanP6 q11EdgeS000G008082P02AtanP5_exact hBridge19
def q11EdgeS000G008082P02AtanSeries : QI := ⟨((1210816217752691504163765778020826550651711769523054176097290579689836178215480061920202414537705523134646547912076660375912065686245851534347644728224742911251 : Rat) / (45045 * 2 ^ 520)), ((1210816217893310667612749657998280173498735676257296343843579601211258576095107396634052247607011030034153833581754139615548276378914877571969072682739091362541 : Rat) / (45045 * 2 ^ 520))⟩
def q11EdgeS000G008082P02AtanShifted : QI := ⟨((1210816217752691504163765778020826550651711769523054176097290579689836178215480061920202414537705523134646547912076660375912065686245851534347644728224742911251 : Rat) / (45045 * 2 ^ 520)), ((1210816217893310667612749657998280173498735676257296343843579601211258576095107396634052247607011030034153833581754139615548276378914877571969072682739091362541 : Rat) / (45045 * 2 ^ 520))⟩
def q11EdgeS000G008082P02AtanPositive : QI := ⟨((4609180109114239303985988728739311224941895174918318593593479400797260350695966144642318032351428218168082858302945974800633560598757277282028644092173430353917072905169436807 : Rat) / (859165191650390625 * 2 ^ 520)), ((4609180109116921401692250285488252873603993548531119107078930971389354970032953856568041715037464786791991073505347432211675144452655176226183895172269340216485613340215312249 : Rat) / (859165191650390625 * 2 ^ 520))⟩
def q11EdgeS000G008082P02AtanValue : QI := ⟨((429624555035 : Rat) / 274877906944), ((859249110071 : Rat) / 549755813888)⟩
private theorem root158SharedFracBridge_78ef8b530e0e11e7 : q11EdgeS000G008082P02AtanSeries.lo = N3.frac (1210816217752691504163765778020826550651711769523054176097290579689836178215480061920202414537705523134646547912076660375912065686245851534347644728224742911251) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G008082P02AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_dfbd8fc3d29808a3 : q11EdgeS000G008082P02AtanSeries.hi = N3.frac (1210816217893310667612749657998280173498735676257296343843579601211258576095107396634052247607011030034153833581754139615548276378914877571969072682739091362541) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G008082P02AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G008082P02AtanSeries_exact : atser q11EdgeS000G008082P02AtanRatio = q11EdgeS000G008082P02AtanSeries := by
  refine q11Atser082_exact q11EdgeS000G008082P02AtanRatio q11EdgeS000G008082P02AtanDown q11EdgeS000G008082P02AtanUp q11EdgeS000G008082P02AtanH0 q11EdgeS000G008082P02AtanP6 q11EdgeS000G008082P02AtanSeries
    q11EdgeS000G008082P02AtanDown_exact q11EdgeS000G008082P02AtanUp_exact q11EdgeS000G008082P02AtanH0_exact q11EdgeS000G008082P02AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G008082P02AtanDown = N3.frac (8610782069) (1099511627776) := rfl
  have hBridge5 : q11EdgeS000G008082P02AtanUp = N3.frac (4305391035) (549755813888) := rfl
  have hBridge6 : q11EdgeS000G008082P02AtanH0 = N3.frac (8947312912364913039975495463950079477172480073874018309633839685619552185869994227021200404226625386584327621416751665442813) (((3465 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_0f38f02bd042c752
  have hBridge7 : q11EdgeS000G008082P02AtanP6 = N3.frac (166154142447924777815255298229714350737105332656691226983455378802727748130221290109862990401521821465399969806283708561) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_185d03de5f7320ce
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt10 : (0 : Int) * 1099511627776 ≤ (8610782069 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 8610782069 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS000G008082P02AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt14 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt15 : (8610782069 : Int) * (8947312912364913039975495463950079477172480073874018309633839685619552185869994227021200404226625386584327621416751665442813 : Int) * (((3465 * 2 ^ 440 : Nat) : Int) : Int) = (77043361591523961589365276540372180273161686240374192225572756720553437117899101455167667723570177691180521438916785617020861125320097 : Int) * 1099511627776 * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS000G008082P02AtanDown * q11EdgeS000G008082P02AtanH0) = N3.frac (77043361591523961589365276540372180273161686240374192225572756720553437117899101455167667723570177691180521438916785617020861125320097) (((3465 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (8610782069 : Int) * (166154142447924777815255298229714350737105332656691226983455378802727748130221290109862990401521821465399969806283708561 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (1430717110480662443072409316653671774319043531404516950178746535456130781888457761880055277796143210586485363921089161203880592709 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS000G008082P02AtanDown * q11EdgeS000G008082P02AtanP6) = N3.frac (1430717110480662443072409316653671774319043531404516950178746535456130781888457761880055277796143210586485363921089161203880592709) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1430717110480662443072409316653671774319043531404516950178746535456130781888457761880055277796143210586485363921089161203880592709 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (1430717110480662443072409316653671774319043531404516950178746535456130781888457761880055277796143210586485363921089161203880592709 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS000G008082P02AtanDown * q11EdgeS000G008082P02AtanP6) / (13 : Rat)) = N3.frac (1430717110480662443072409316653671774319043531404516950178746535456130781888457761880055277796143210586485363921089161203880592709) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt30 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : ((77043361591523961589365276540372180273161686240374192225572756720553437117899101455167667723570177691180521438916785617020861125320097 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (1430717110480662443072409316653671774319043531404516950178746535456130781888457761880055277796143210586485363921089161203880592709 : Int) * ((3465 * 2 ^ 440 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (1210816217752691504163765778020826550651711769523054176097290579689836178215480061920202414537705523134646547912076660375912065686245851534347644728224742911251 : Int) * ((3465 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS000G008082P02AtanDown * q11EdgeS000G008082P02AtanH0) - ((q11EdgeS000G008082P02AtanDown * q11EdgeS000G008082P02AtanP6) / (13 : Rat))) = N3.frac (1210816217752691504163765778020826550651711769523054176097290579689836178215480061920202414537705523134646547912076660375912065686245851534347644728224742911251) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt35 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt37 : ((77043361591523961589365276540372180273161686240374192225572756720553437117899101455167667723570177691180521438916785617020861125320097 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (1430717110480662443072409316653671774319043531404516950178746535456130781888457761880055277796143210586485363921089161203880592709 : Int) * ((3465 * 2 ^ 440 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (1210816217752691504163765787935696126282702500014850740507235975720807850848782526658915905248691841621658837740859735503184515050589423507495531871117250384621 : Int) * ((3465 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS000G008082P02AtanDown * q11EdgeS000G008082P02AtanH0) + ((q11EdgeS000G008082P02AtanDown * q11EdgeS000G008082P02AtanP6) / (13 : Rat))) = N3.frac (1210816217752691504163765787935696126282702500014850740507235975720807850848782526658915905248691841621658837740859735503184515050589423507495531871117250384621) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((4305391035 : Int) * 1099511627776 - (8610782069 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := rfl
  have hBridge43 : (q11EdgeS000G008082P02AtanUp - q11EdgeS000G008082P02AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt47 : ((1210816217752691504163765787935696126282702500014850740507235975720807850848782526658915905248691841621658837740859735503184515050589423507495531871117250384621 : Int) * 1099511627776 + (1 : Int) * ((45045 * 2 ^ 520 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (1210816217893310667612749657998280173498735676257296343843579601211258576095107396634052247607011030034153833581754139615548276378914877571969072682739091362541 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS000G008082P02AtanDown * q11EdgeS000G008082P02AtanH0) + ((q11EdgeS000G008082P02AtanDown * q11EdgeS000G008082P02AtanP6) / (13 : Rat))) + (q11EdgeS000G008082P02AtanUp - q11EdgeS000G008082P02AtanDown)) = N3.frac (1210816217893310667612749657998280173498735676257296343843579601211258576095107396634052247607011030034153833581754139615548276378914877571969072682739091362541) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS000G008082P02AtanSeries.lo = N3.frac (1210816217752691504163765778020826550651711769523054176097290579689836178215480061920202414537705523134646547912076660375912065686245851534347644728224742911251) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_78ef8b530e0e11e7
  have hBridge52 : q11EdgeS000G008082P02AtanSeries.hi = N3.frac (1210816217893310667612749657998280173498735676257296343843579601211258576095107396634052247607011030034153833581754139615548276378914877571969072682739091362541) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_dfbd8fc3d29808a3
  have hInt53 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt54 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt55 : (1210816217752691504163765778020826550651711769523054176097290579689836178215480061920202414537705523134646547912076660375912065686245851534347644728224742911251 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (1210816217752691504163765778020826550651711769523054176097290579689836178215480061920202414537705523134646547912076660375912065686245851534347644728224742911251 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS000G008082P02AtanDown * q11EdgeS000G008082P02AtanH0) - ((q11EdgeS000G008082P02AtanDown * q11EdgeS000G008082P02AtanP6) / (13 : Rat))) = q11EdgeS000G008082P02AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt58 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt59 : (1210816217893310667612749657998280173498735676257296343843579601211258576095107396634052247607011030034153833581754139615548276378914877571969072682739091362541 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (1210816217893310667612749657998280173498735676257296343843579601211258576095107396634052247607011030034153833581754139615548276378914877571969072682739091362541 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS000G008082P02AtanDown * q11EdgeS000G008082P02AtanH0) + ((q11EdgeS000G008082P02AtanDown * q11EdgeS000G008082P02AtanP6) / (13 : Rat))) + (q11EdgeS000G008082P02AtanUp - q11EdgeS000G008082P02AtanDown)) = q11EdgeS000G008082P02AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_41db4bfcceff35e6 : q11EdgeS000G008082P02AtanShifted.lo = N3.frac (1210816217752691504163765778020826550651711769523054176097290579689836178215480061920202414537705523134646547912076660375912065686245851534347644728224742911251) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G008082P02AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_942ce5ffa62cb370 : q11EdgeS000G008082P02AtanShifted.hi = N3.frac (1210816217893310667612749657998280173498735676257296343843579601211258576095107396634052247607011030034153833581754139615548276378914877571969072682739091362541) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G008082P02AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G008082P02AtanShifted_exact : atanS q11EdgeS000G008082P02AtanReduced = q11EdgeS000G008082P02AtanShifted := by
  refine q11AtanS082_exact q11EdgeS000G008082P02AtanReduced q11EdgeS000G008082P02AtanRatio q11EdgeS000G008082P02AtanIndex q11EdgeS000G008082P02AtanSeries q11EdgeS000G008082P02AtanShifted
    q11EdgeS000G008082P02AtanIndex_exact q11EdgeS000G008082P02AtanRatio_exact q11EdgeS000G008082P02AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G008082P02AtanSeries.lo = N3.frac (1210816217752691504163765778020826550651711769523054176097290579689836178215480061920202414537705523134646547912076660375912065686245851534347644728224742911251) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_78ef8b530e0e11e7
  have hBridge5 : q11EdgeS000G008082P02AtanSeries.hi = N3.frac (1210816217893310667612749657998280173498735676257296343843579601211258576095107396634052247607011030034153833581754139615548276378914877571969072682739091362541) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_dfbd8fc3d29808a3
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt8 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt9 : ((0 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) + (1210816217752691504163765778020826550651711769523054176097290579689836178215480061920202414537705523134646547912076660375912065686245851534347644728224742911251 : Int) * 1) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (1210816217752691504163765778020826550651711769523054176097290579689836178215480061920202414537705523134646547912076660375912065686245851534347644728224742911251 : Int) * 1 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS000G008082P02AtanSeries.lo) = N3.frac (1210816217752691504163765778020826550651711769523054176097290579689836178215480061920202414537705523134646547912076660375912065686245851534347644728224742911251) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt13 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt14 : ((0 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) + (1210816217893310667612749657998280173498735676257296343843579601211258576095107396634052247607011030034153833581754139615548276378914877571969072682739091362541 : Int) * 1) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (1210816217893310667612749657998280173498735676257296343843579601211258576095107396634052247607011030034153833581754139615548276378914877571969072682739091362541 : Int) * 1 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS000G008082P02AtanSeries.hi) = N3.frac (1210816217893310667612749657998280173498735676257296343843579601211258576095107396634052247607011030034153833581754139615548276378914877571969072682739091362541) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS000G008082P02AtanShifted.lo = N3.frac (1210816217752691504163765778020826550651711769523054176097290579689836178215480061920202414537705523134646547912076660375912065686245851534347644728224742911251) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_41db4bfcceff35e6
  have hBridge17 : q11EdgeS000G008082P02AtanShifted.hi = N3.frac (1210816217893310667612749657998280173498735676257296343843579601211258576095107396634052247607011030034153833581754139615548276378914877571969072682739091362541) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_942ce5ffa62cb370
  have hInt18 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt19 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt20 : (1210816217752691504163765778020826550651711769523054176097290579689836178215480061920202414537705523134646547912076660375912065686245851534347644728224742911251 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (1210816217752691504163765778020826550651711769523054176097290579689836178215480061920202414537705523134646547912076660375912065686245851534347644728224742911251 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS000G008082P02AtanSeries.lo) = q11EdgeS000G008082P02AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt23 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt24 : (1210816217893310667612749657998280173498735676257296343843579601211258576095107396634052247607011030034153833581754139615548276378914877571969072682739091362541 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (1210816217893310667612749657998280173498735676257296343843579601211258576095107396634052247607011030034153833581754139615548276378914877571969072682739091362541 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS000G008082P02AtanSeries.hi) = q11EdgeS000G008082P02AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS000G008082P02AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_c297fa92208def04 : q11EdgeS000G008082P02AtanPositive.lo = N3.frac (4609180109114239303985988728739311224941895174918318593593479400797260350695966144642318032351428218168082858302945974800633560598757277282028644092173430353917072905169436807) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G008082P02AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_c148dfc10207e968 : q11EdgeS000G008082P02AtanPositive.hi = N3.frac (4609180109116921401692250285488252873603993548531119107078930971389354970032953856568041715037464786791991073505347432211675144452655176226183895172269340216485613340215312249) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G008082P02AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G008082P02AtanPositive_exact : atanP q11EdgeS000G008082P02AtanMagnitude = q11EdgeS000G008082P02AtanPositive := by
  refine q11AtanP082_exact q11EdgeS000G008082P02AtanMagnitude q11EdgeS000G008082P02AtanReduced q11EdgeS000G008082P02AtanShifted q11EdgeS000G008082P02AtanPositive
    q11EdgeS000G008082P02AtanReduced_exact q11EdgeS000G008082P02AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G008082P02AtanMagnitude = N3.frac (9531861819419019177629) (74648400950000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (74648400950000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 74648400949999999999 rfl
  have hInt7 : (1 : Int) * 74648400950000000000 < (9531861819419019177629 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 9457213418469019177628 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS000G008082P02AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS000G008082P02AtanShifted.lo = N3.frac (1210816217752691504163765778020826550651711769523054176097290579689836178215480061920202414537705523134646547912076660375912065686245851534347644728224742911251) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_41db4bfcceff35e6
  have hBridge24 : q11EdgeS000G008082P02AtanShifted.hi = N3.frac (1210816217893310667612749657998280173498735676257296343843579601211258576095107396634052247607011030034153833581754139615548276378914877571969072682739091362541) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_942ce5ffa62cb370
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt33 : ((157079632679489661923 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) - (1210816217893310667612749657998280173498735676257296343843579601211258576095107396634052247607011030034153833581754139615548276378914877571969072682739091362541 : Int) * 100000000000000000000) * (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) = (4609180109114239303985988728739311224941895174918318593593479400797260350695966144642318032351428218168082858302945974800633560598757277282028644092173430353917072905169436807 : Int) * 100000000000000000000 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS000G008082P02AtanShifted.hi) = N3.frac (4609180109114239303985988728739311224941895174918318593593479400797260350695966144642318032351428218168082858302945974800633560598757277282028644092173430353917072905169436807) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt42 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt43 : ((314159265358979323847 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) - (1210816217752691504163765778020826550651711769523054176097290579689836178215480061920202414537705523134646547912076660375912065686245851534347644728224742911251 : Int) * 200000000000000000000) * (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) = (4609180109116921401692250285488252873603993548531119107078930971389354970032953856568041715037464786791991073505347432211675144452655176226183895172269340216485613340215312249 : Int) * 200000000000000000000 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS000G008082P02AtanShifted.lo) = N3.frac (4609180109116921401692250285488252873603993548531119107078930971389354970032953856568041715037464786791991073505347432211675144452655176226183895172269340216485613340215312249) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS000G008082P02AtanPositive.lo = N3.frac (4609180109114239303985988728739311224941895174918318593593479400797260350695966144642318032351428218168082858302945974800633560598757277282028644092173430353917072905169436807) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_c297fa92208def04
  have hBridge46 : q11EdgeS000G008082P02AtanPositive.hi = N3.frac (4609180109116921401692250285488252873603993548531119107078930971389354970032953856568041715037464786791991073505347432211675144452655176226183895172269340216485613340215312249) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_c148dfc10207e968
  have hInt47 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt48 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt49 : (4609180109114239303985988728739311224941895174918318593593479400797260350695966144642318032351428218168082858302945974800633560598757277282028644092173430353917072905169436807 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) = (4609180109114239303985988728739311224941895174918318593593479400797260350695966144642318032351428218168082858302945974800633560598757277282028644092173430353917072905169436807 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS000G008082P02AtanShifted.hi) = q11EdgeS000G008082P02AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt52 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt53 : (4609180109116921401692250285488252873603993548531119107078930971389354970032953856568041715037464786791991073505347432211675144452655176226183895172269340216485613340215312249 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) = (4609180109116921401692250285488252873603993548531119107078930971389354970032953856568041715037464786791991073505347432211675144452655176226183895172269340216485613340215312249 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS000G008082P02AtanShifted.lo) = q11EdgeS000G008082P02AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS000G008082P02AtanValue_exact : atanI q11EdgeS000G008082P02AtanArgument = q11EdgeS000G008082P02AtanValue := by
  refine q11AtanI082_exact q11EdgeS000G008082P02AtanArgument q11EdgeS000G008082P02AtanMagnitude q11EdgeS000G008082P02AtanPositive q11EdgeS000G008082P02AtanValue
    q11EdgeS000G008082P02AtanMagnitude_exact q11EdgeS000G008082P02AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G008082P02AtanArgument = N3.frac (9531861819419019177629) (74648400950000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (74648400950000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 74648400949999999999 rfl
  have hInt7 : (0 : Int) * 74648400950000000000 ≤ (9531861819419019177629 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 9531861819419019177629 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS000G008082P02AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS000G008082P02AtanPositive.lo = N3.frac (4609180109114239303985988728739311224941895174918318593593479400797260350695966144642318032351428218168082858302945974800633560598757277282028644092173430353917072905169436807) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_c297fa92208def04
  have hBridge10 : q11EdgeS000G008082P02AtanPositive.hi = N3.frac (4609180109116921401692250285488252873603993548531119107078930971389354970032953856568041715037464786791991073505347432211675144452655176226183895172269340216485613340215312249) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_c148dfc10207e968
  have hInt11 : 0 < ((859165191650390625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt12 : (1718498220140 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) ≤ (4609180109114239303985988728739311224941895174918318593593479400797260350695966144642318032351428218168082858302945974800633560598757277282028644092173430353917072905169436807 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 1554099243862255183685010721864287098924185923501569476404473413342370885731840072920015054192959157393917480311756590206510133794331753428660907527843231680112748749737951232 rfl
  have hInt13 : (4609180109114239303985988728739311224941895174918318593593479400797260350695966144642318032351428218168082858302945974800633560598757277282028644092173430353917072905169436807 : Int) * 1099511627776 < ((1718498220140 : Int)+1) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 1394898354791379027009871876007696977307786895778627592441023780175436051449131233574322971983447897783316333418762277765693692627856397173082762977425606719887251250262048767 rfl
  have hBridge14 : (rdn q11EdgeS000G008082P02AtanPositive.lo) = N3.frac (1718498220140) 1099511627776 := root129_rdn_cert (1718498220140 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((859165191650390625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt16 : ((1718498220142 : Int)-1) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) < (4609180109116921401692250285488252873603993548531119107078930971389354970032953856568041715037464786791991073505347432211675144452655176226183895172269340216485613340215312249 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 1554099260074541141630758809697178389544711636578868083688703244447008972513082723343052541551402150228019408830308301058784537966635439161153244215082739385878453218101428223 rfl
  have hInt17 : (4609180109116921401692250285488252873603993548531119107078930971389354970032953856568041715037464786791991073505347432211675144452655176226183895172269340216485613340215312249 : Int) * 1099511627776 ≤ (1718498220142 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 1394898338579093069064123788174805686687261182701328985156793949070797964667888583151285484625004904949214404900210566913419288455552711440590426290186099014121546781898571776 rfl
  have hBridge18 : (rup q11EdgeS000G008082P02AtanPositive.hi) = N3.frac (1718498220142) 1099511627776 := root129_rup_cert (1718498220142 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS000G008082P02AtanValue.lo = N3.frac (429624555035) (274877906944) := rfl
  have hBridge20 : q11EdgeS000G008082P02AtanValue.hi = N3.frac (859249110071) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1718498220140 : Int) * 274877906944 = (429624555035 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS000G008082P02AtanPositive.lo) = q11EdgeS000G008082P02AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1718498220142 : Int) * 549755813888 = (859249110071 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS000G008082P02AtanPositive.hi) = q11EdgeS000G008082P02AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS000G008082P02 : EV := ⟨⟨((-179505459905 : Rat) / 274877906944), ((-718021839617 : Rat) / 1099511627776)⟩, ⟨((354697125103 : Rat) / 549755813888), ((709394250207 : Rat) / 1099511627776)⟩, ⟨((429624555035 : Rat) / 274877906944), ((859249110071 : Rat) / 549755813888)⟩⟩
theorem q11EdgeS000G008082P02AtU_exact : edge q11EdgeS000G008082P02U q11EdgeS000G008082Y = q11EdgeS000G008082P02 := by
  refine q11Edge082_exact q11EdgeS000G008082P02U q11EdgeS000G008082Y q11EdgeS000G008082P02LogArgument q11EdgeS000G008082P02AtanArgument q11EdgeS000G008082P02LogValue q11EdgeS000G008082P02AtanValue q11EdgeS000G008082P02
    q11EdgeS000G008082P02LogArgument_exact q11EdgeS000G008082P02AtanArgument_exact q11EdgeS000G008082P02LogValue_exact q11EdgeS000G008082P02AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G008082P02U = N3.frac (9531861819419019177629) (5000212520118395605000) := rfl
  have hBridge5 : q11EdgeS000G008082Y = N3.frac (14929680190000000) (1000042504023679121) := rfl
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
  have hInt17 : 0 < (5000212520118395605000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5000212520118395604999 rfl
  have hInt18 : (0 : Int) * 5000212520118395605000 ≤ (9531861819419019177629 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 9531861819419019177629 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS000G008082P02U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (1000042504023679121 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1000042504023679120 rfl
  have hInt22 : (0 : Int) * 1000042504023679121 ≤ (14929680190000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 14929680190000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS000G008082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS000G008082P02LogValue.lo = N3.frac (354697125103) (274877906944) := rfl
  have hBridge25 : q11EdgeS000G008082P02LogValue.hi = N3.frac (709394250207) (549755813888) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (354697125103 : Int) * (549755813888 : Int) = (354697125103 : Int) * 2 * 274877906944 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G008082P02LogValue.lo) = N3.frac (354697125103) (549755813888) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (709394250207 : Int) * (1099511627776 : Int) = (709394250207 : Int) * 2 * 549755813888 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G008082P02LogValue.hi) = N3.frac (709394250207) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS000G008082P02AtanValue.lo = N3.frac (429624555035) (274877906944) := rfl
  have hBridge37 : q11EdgeS000G008082P02AtanValue.hi = N3.frac (859249110071) (549755813888) := rfl
  have hInt38 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((354697125103 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (-195058688785 : Int) * 549755813888 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G008082P02LogValue.lo) - (1 : Rat)) = N3.frac (-195058688785) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (5000212520118395605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (549779180722131229989507432448000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (9531861819419019177629 : Int) * (-195058688785 : Int) * (549779180722131229989507432448000 : Int) = (-371854493635135666255816349038153 : Int) * 5000212520118395605000 * 549755813888 := rfl
  have hBridge47 : (q11EdgeS000G008082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G008082P02LogValue.lo) - (1 : Rat))) = N3.frac (-371854493635135666255816349038153) (549779180722131229989507432448000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (1000042504023679121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (2147574924695825117146513408 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (14929680190000000 : Int) * (429624555035 : Int) * (2147574924695825117146513408 : Int) = (50110603190965658255078125 : Int) * 1000042504023679121 * 274877906944 := rfl
  have hBridge52 : (q11EdgeS000G008082Y * q11EdgeS000G008082P02AtanValue.lo) = N3.frac (50110603190965658255078125) (2147574924695825117146513408) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (549779180722131229989507432448000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2147574924695825117146513408 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (549779180722131229989507432448000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-371854493635135666255816349038153 : Int) * 2147574924695825117146513408 + (50110603190965658255078125 : Int) * 549779180722131229989507432448000) * (549779180722131229989507432448000 : Int) = (-359026179218248457742516349038153 : Int) * 549779180722131229989507432448000 * 2147574924695825117146513408 := rfl
  have hBridge57 : ((q11EdgeS000G008082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G008082P02LogValue.lo) - (1 : Rat))) + (q11EdgeS000G008082Y * q11EdgeS000G008082P02AtanValue.lo)) = N3.frac (-359026179218248457742516349038153) (549779180722131229989507432448000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((709394250207 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-390117377569 : Int) * 1099511627776 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G008082P02LogValue.hi) - (1 : Rat)) = N3.frac (-390117377569) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (5000212520118395605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (5497791807221312299895074324480000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (9531861819419019177629 : Int) * (-390117377569 : Int) * (5497791807221312299895074324480000 : Int) = (-3718544936341824800738744471203901 : Int) * 5000212520118395605000 * 1099511627776 := rfl
  have hBridge67 : (q11EdgeS000G008082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G008082P02LogValue.hi) - (1 : Rat))) = N3.frac (-3718544936341824800738744471203901) (5497791807221312299895074324480000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (1000042504023679121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (4295149849391650234293026816 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (14929680190000000 : Int) * (859249110071 : Int) * (4295149849391650234293026816 : Int) = (100221206382047954636640625 : Int) * 1000042504023679121 * 549755813888 := rfl
  have hBridge72 : (q11EdgeS000G008082Y * q11EdgeS000G008082P02AtanValue.hi) = N3.frac (100221206382047954636640625) (4295149849391650234293026816) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (5497791807221312299895074324480000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (4295149849391650234293026816 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (5497791807221312299895074324480000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-3718544936341824800738744471203901 : Int) * 4295149849391650234293026816 + (100221206382047954636640625 : Int) * 5497791807221312299895074324480000) * (5497791807221312299895074324480000 : Int) = (-3590261792172803418803844471203901 : Int) * 5497791807221312299895074324480000 * 4295149849391650234293026816 := rfl
  have hBridge77 : ((q11EdgeS000G008082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G008082P02LogValue.hi) - (1 : Rat))) + (q11EdgeS000G008082Y * q11EdgeS000G008082P02AtanValue.hi)) = N3.frac (-3590261792172803418803844471203901) (5497791807221312299895074324480000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (549779180722131229989507432448000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-718021839620 : Int) * 549779180722131229989507432448000 ≤ (-359026179218248457742516349038153 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 426840868043738730743663031222272 rfl
  have hInt80 : (-359026179218248457742516349038153 : Int) * 1099511627776 < ((-718021839620 : Int)+1) * 549779180722131229989507432448000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 122938312678392499245844401225727 rfl
  have hBridge81 : (rdn ((q11EdgeS000G008082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G008082P02LogValue.lo) - (1 : Rat))) + (q11EdgeS000G008082Y * q11EdgeS000G008082P02AtanValue.lo))) = N3.frac (-718021839620) 1099511627776 := root129_rdn_cert (-718021839620 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (5497791807221312299895074324480000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-718021839617 : Int)-1) * 5497791807221312299895074324480000 < (-3590261792172803418803844471203901 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3917371540478893459829104337485823 rfl
  have hInt84 : (-3590261792172803418803844471203901 : Int) * 1099511627776 ≤ (-718021839617 : Int) * 5497791807221312299895074324480000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1580420266742418840065969986994176 rfl
  have hBridge85 : (rup ((q11EdgeS000G008082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G008082P02LogValue.hi) - (1 : Rat))) + (q11EdgeS000G008082Y * q11EdgeS000G008082P02AtanValue.hi))) = N3.frac (-718021839617) 1099511627776 := root129_rup_cert (-718021839617 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS000G008082P02.g.lo = N3.frac (-179505459905) (274877906944) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-718021839620 : Int) * 274877906944 = (-179505459905 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS000G008082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G008082P02LogValue.lo) - (1 : Rat))) + (q11EdgeS000G008082Y * q11EdgeS000G008082P02AtanValue.lo))) = q11EdgeS000G008082P02.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS000G008082P02.g.hi = N3.frac (-718021839617) (1099511627776) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-718021839617 : Int) * 1099511627776 = (-718021839617 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS000G008082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G008082P02LogValue.hi) - (1 : Rat))) + (q11EdgeS000G008082Y * q11EdgeS000G008082P02AtanValue.hi))) = q11EdgeS000G008082P02.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS000G008082P02.l.lo = N3.frac (354697125103) (549755813888) := rfl
  have hInt97 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (354697125103 : Int) * 549755813888 = (354697125103 : Int) * 549755813888 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G008082P02LogValue.lo) = q11EdgeS000G008082P02.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS000G008082P02.l.hi = N3.frac (709394250207) (1099511627776) := rfl
  have hInt102 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (709394250207 : Int) * 1099511627776 = (709394250207 : Int) * 1099511627776 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G008082P02LogValue.hi) = q11EdgeS000G008082P02.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS000G008082P02.a.lo = N3.frac (429624555035) (274877906944) := rfl
  have hInt107 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (429624555035 : Int) * 274877906944 = (429624555035 : Int) * 274877906944 := rfl
  have hBridge110 : q11EdgeS000G008082P02AtanValue.lo = q11EdgeS000G008082P02.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS000G008082P02.a.hi = N3.frac (859249110071) (549755813888) := rfl
  have hInt112 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (859249110071 : Int) * 549755813888 = (859249110071 : Int) * 549755813888 := rfl
  have hBridge115 : q11EdgeS000G008082P02AtanValue.hi = q11EdgeS000G008082P02.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS000G008082P02_exact : edge (q11EdgeS000G008082X - pinnedEdge 2) q11EdgeS000G008082Y = q11EdgeS000G008082P02 := by
  rw [q11EdgeS000G008082P02U_exact]
  exact q11EdgeS000G008082P02AtU_exact

end Li2Lean.P0.Q11Data
end
