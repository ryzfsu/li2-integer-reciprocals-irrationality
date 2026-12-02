/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S004G014.Coordinates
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
def q11EdgeS004G014082P00U : Rat := ((10540426126949669035791 : Rat) / 5603632866192731045000)
def q11EdgeS004G014082P00LogArgument : Rat := ((126928138505689704874133742228872207638995681 : Rat) / 31400701299075361992158195195706792025000000)
def q11EdgeS004G014082P00AtanArgument : Rat := ((3513475375649889678597 : Rat) / 1326128683550000000000)
theorem q11EdgeS004G014082P00U_exact : q11EdgeS004G014082X - pinnedEdge 0 = q11EdgeS004G014082P00U := by
  have hBridge1 : q11EdgeS004G014082X = N3.frac (11941334343497851797041) (5603632866192731045000) := rfl
  have hBridge2 : pinnedEdge 0 = N3.frac (8) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (5603632866192731045000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (5603632866192731045000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((11941334343497851797041 : Int) * 32 - (8 : Int) * 5603632866192731045000) * (5603632866192731045000 : Int) = (10540426126949669035791 : Int) * 5603632866192731045000 * 32 := rfl
  have hBridge7 : (q11EdgeS004G014082X - pinnedEdge 0) = N3.frac (10540426126949669035791) (5603632866192731045000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS004G014082P00U = N3.frac (10540426126949669035791) (5603632866192731045000) := rfl
  have hInt9 : (5603632866192731045000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (5603632866192731045000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (10540426126949669035791 : Int) * 5603632866192731045000 = (10540426126949669035791 : Int) * 5603632866192731045000 := rfl
  have hBridge12 : (q11EdgeS004G014082X - pinnedEdge 0) = q11EdgeS004G014082P00U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS004G014082P00LogArgument_exact : q11EdgeS004G014082P00U ^ 2 + q11EdgeS004G014082Y ^ 2 = q11EdgeS004G014082P00LogArgument := by
  have hBridge1 : q11EdgeS004G014082P00U = N3.frac (10540426126949669035791) (5603632866192731045000) := rfl
  have hInt2 : (5603632866192731045000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (5603632866192731045000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (31400701299075361992158195195706792025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (10540426126949669035791 : Int) * (10540426126949669035791 : Int) * (31400701299075361992158195195706792025000000 : Int) = (111100582937683200508711242228872207638995681 : Int) * 5603632866192731045000 * 5603632866192731045000 := rfl
  have hBridge6 : (q11EdgeS004G014082P00U * q11EdgeS004G014082P00U) = N3.frac (111100582937683200508711242228872207638995681) (31400701299075361992158195195706792025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G014082P00U ^ 2) = (q11EdgeS004G014082P00U * q11EdgeS004G014082P00U) := pow_two q11EdgeS004G014082P00U
  have hBridge8 : (q11EdgeS004G014082P00U ^ 2) = N3.frac (111100582937683200508711242228872207638995681) (31400701299075361992158195195706792025000000) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G014082Y = N3.frac (795677210130000000) (1120726573238546209) := rfl
  have hInt10 : (1120726573238546209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1120726573238546209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1256028051963014479686327807828271681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (795677210130000000 : Int) * (795677210130000000 : Int) * (1256028051963014479686327807828271681 : Int) = (633102222720260174616900000000000000 : Int) * 1120726573238546209 * 1120726573238546209 := rfl
  have hBridge14 : (q11EdgeS004G014082Y * q11EdgeS004G014082Y) = N3.frac (633102222720260174616900000000000000) (1256028051963014479686327807828271681) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS004G014082Y ^ 2) = (q11EdgeS004G014082Y * q11EdgeS004G014082Y) := pow_two q11EdgeS004G014082Y
  have hBridge16 : (q11EdgeS004G014082Y ^ 2) = N3.frac (633102222720260174616900000000000000) (1256028051963014479686327807828271681) := hBridge15.trans hBridge14
  have hInt17 : (31400701299075361992158195195706792025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1256028051963014479686327807828271681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (31400701299075361992158195195706792025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((111100582937683200508711242228872207638995681 : Int) * 1256028051963014479686327807828271681 + (633102222720260174616900000000000000 : Int) * 31400701299075361992158195195706792025000000) * (31400701299075361992158195195706792025000000 : Int) = (126928138505689704874133742228872207638995681 : Int) * 31400701299075361992158195195706792025000000 * 1256028051963014479686327807828271681 := rfl
  have hBridge21 : ((q11EdgeS004G014082P00U ^ 2) + (q11EdgeS004G014082Y ^ 2)) = N3.frac (126928138505689704874133742228872207638995681) (31400701299075361992158195195706792025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS004G014082P00LogArgument = N3.frac (126928138505689704874133742228872207638995681) (31400701299075361992158195195706792025000000) := rfl
  have hInt23 : (31400701299075361992158195195706792025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (31400701299075361992158195195706792025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (126928138505689704874133742228872207638995681 : Int) * 31400701299075361992158195195706792025000000 = (126928138505689704874133742228872207638995681 : Int) * 31400701299075361992158195195706792025000000 := rfl
  have hBridge26 : ((q11EdgeS004G014082P00U ^ 2) + (q11EdgeS004G014082Y ^ 2)) = q11EdgeS004G014082P00LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS004G014082P00AtanArgument_exact : q11EdgeS004G014082P00U / q11EdgeS004G014082Y = q11EdgeS004G014082P00AtanArgument := by
  have hBridge1 : q11EdgeS004G014082P00U = N3.frac (10540426126949669035791) (5603632866192731045000) := rfl
  have hBridge2 : q11EdgeS004G014082Y = N3.frac (795677210130000000) (1120726573238546209) := rfl
  have hInt3 : (5603632866192731045000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1120726573238546209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1326128683550000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (795677210130000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (10540426126949669035791 : Int) * 1120726573238546209 * (1326128683550000000000 : Int) = (3513475375649889678597 : Int) * 5603632866192731045000 * (795677210130000000 : Int) := rfl
  have hBridge8 : (q11EdgeS004G014082P00U / q11EdgeS004G014082Y) = N3.frac (3513475375649889678597) (1326128683550000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS004G014082P00AtanArgument = N3.frac (3513475375649889678597) (1326128683550000000000) := rfl
  have hInt10 : (1326128683550000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1326128683550000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3513475375649889678597 : Int) * 1326128683550000000000 = (3513475375649889678597 : Int) * 1326128683550000000000 := rfl
  have hBridge13 : (q11EdgeS004G014082P00U / q11EdgeS004G014082Y) = q11EdgeS004G014082P00AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS004G014082P00LogK : Int := 2
def q11EdgeS004G014082P00LogDown : Rat := ((1111113433819 : Rat) / 1099511627776)
def q11EdgeS004G014082P00LogUp : Rat := ((277778358455 : Rat) / 274877906944)
def q11EdgeS004G014082P00LogY : Rat := ((11601806043 : Rat) / 2210625061595)
theorem q11EdgeS004G014082P00LogK_exact : logRed q11EdgeS004G014082P00LogArgument = q11EdgeS004G014082P00LogK := by
  have hBridge1 : q11EdgeS004G014082P00LogArgument = N3.frac (126928138505689704874133742228872207638995681) (31400701299075361992158195195706792025000000) := rfl
  have hInt2 : (31400701299075361992158195195706792025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (-4160644043580423910668736271794928987805279 : Int) * 126928138505689704874133742228872207638995681 + (16818184995505168917553025401526415345610078 : Int) * 31400701299075361992158195195706792025000000 = 1 := rfl
  have hBridge4 : q11EdgeS004G014082P00LogArgument.num = (126928138505689704874133742228872207638995681 : Int) ∧ q11EdgeS004G014082P00LogArgument.den = (31400701299075361992158195195706792025000000 : Nat) := N3.canonical hInt2 (-4160644043580423910668736271794928987805279) (16818184995505168917553025401526415345610078) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 146 ≤ 126928138505689704874133742228872207638995681 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (126928138505689704874133742228872207638995681 : Nat) < 2 ^ (146 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 126928138505689704874133742228872207638995681 = 146 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 144 ≤ 31400701299075361992158195195706792025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (31400701299075361992158195195706792025000000 : Nat) < 2 ^ (144 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 31400701299075361992158195195706792025000000 = 144 := N3.log2 hInt8 hInt9
  have hBridge11 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt12 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt13 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge14 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (2 : Int) = (4 : Rat) := hBridge14
  have hBridge16 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge15.trans hBridge11
  have hInt17 : (31400701299075361992158195195706792025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (125602805196301447968632780782827168100000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (126928138505689704874133742228872207638995681 : Int) * 1 * (125602805196301447968632780782827168100000000 : Int) = (126928138505689704874133742228872207638995681 : Int) * 31400701299075361992158195195706792025000000 * (4 : Int) := rfl
  have hBridge22 : (q11EdgeS004G014082P00LogArgument / pow2z (2 : Int)) = N3.frac (126928138505689704874133742228872207638995681) (125602805196301447968632780782827168100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (125602805196301447968632780782827168100000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 125602805196301447968632780782827168099999999 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (126928138505689704874133742228872207638995681 : Int) * 3 ≤ (4 : Int) * 125602805196301447968632780782827168100000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 121626805268136677252129896444692049483012957 rfl
  have hBridge42 : (q11EdgeS004G014082P00LogArgument / pow2z (2 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (125602805196301447968632780782827168100000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 125602805196301447968632780782827168099999999 rfl
  have hInt45 : (2 : Int) * 125602805196301447968632780782827168100000000 ≤ (126928138505689704874133742228872207638995681 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 129578805124466218685135665120962286716987043 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS004G014082P00LogArgument / pow2z (2 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (146 : Int) - 144 = 2 := rfl
  have he : (Nat.log2 q11EdgeS004G014082P00LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS004G014082P00LogArgument.den : Int) = 2 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 126928138505689704874133742228872207638995681 : Int) - (Nat.log2 31400701299075361992158195195706792025000000 : Int)) = 2
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS004G014082P00LogArgument (2) he hBridge42 hBridge46
theorem q11EdgeS004G014082P00LogDown_exact : rdn (q11EdgeS004G014082P00LogArgument / pow2z q11EdgeS004G014082P00LogK) = q11EdgeS004G014082P00LogDown := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS004G014082P00LogK = pow2z (2 : Int) := by simp only [q11EdgeS004G014082P00LogK]
  have hBridge8 : pow2z q11EdgeS004G014082P00LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G014082P00LogArgument = N3.frac (126928138505689704874133742228872207638995681) (31400701299075361992158195195706792025000000) := rfl
  have hInt10 : (31400701299075361992158195195706792025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (125602805196301447968632780782827168100000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (126928138505689704874133742228872207638995681 : Int) * 1 * (125602805196301447968632780782827168100000000 : Int) = (126928138505689704874133742228872207638995681 : Int) * 31400701299075361992158195195706792025000000 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS004G014082P00LogArgument / pow2z q11EdgeS004G014082P00LogK) = N3.frac (126928138505689704874133742228872207638995681) (125602805196301447968632780782827168100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (125602805196301447968632780782827168100000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (1111113433819 : Int) * 125602805196301447968632780782827168100000000 ≤ (126928138505689704874133742228872207638995681 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 7033432654500857739901711444265016243635456 rfl
  have hInt18 : (126928138505689704874133742228872207638995681 : Int) * 1099511627776 < ((1111113433819 : Int)+1) * 125602805196301447968632780782827168100000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 118569372541800590228731069338562151856364543 rfl
  have hBridge19 : (rdn (q11EdgeS004G014082P00LogArgument / pow2z q11EdgeS004G014082P00LogK)) = N3.frac (1111113433819) 1099511627776 := root129_rdn_cert (1111113433819 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS004G014082P00LogDown = N3.frac (1111113433819) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1111113433819 : Int) * 1099511627776 = (1111113433819 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS004G014082P00LogArgument / pow2z q11EdgeS004G014082P00LogK)) = q11EdgeS004G014082P00LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS004G014082P00LogUp_exact : rup (q11EdgeS004G014082P00LogArgument / pow2z q11EdgeS004G014082P00LogK) = q11EdgeS004G014082P00LogUp := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS004G014082P00LogK = pow2z (2 : Int) := by simp only [q11EdgeS004G014082P00LogK]
  have hBridge8 : pow2z q11EdgeS004G014082P00LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G014082P00LogArgument = N3.frac (126928138505689704874133742228872207638995681) (31400701299075361992158195195706792025000000) := rfl
  have hInt10 : (31400701299075361992158195195706792025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (125602805196301447968632780782827168100000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (126928138505689704874133742228872207638995681 : Int) * 1 * (125602805196301447968632780782827168100000000 : Int) = (126928138505689704874133742228872207638995681 : Int) * 31400701299075361992158195195706792025000000 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS004G014082P00LogArgument / pow2z q11EdgeS004G014082P00LogK) = N3.frac (126928138505689704874133742228872207638995681) (125602805196301447968632780782827168100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (125602805196301447968632780782827168100000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((1111113433820 : Int)-1) * 125602805196301447968632780782827168100000000 < (126928138505689704874133742228872207638995681 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7033432654500857739901711444265016243635455 rfl
  have hInt18 : (126928138505689704874133742228872207638995681 : Int) * 1099511627776 ≤ (1111113433820 : Int) * 125602805196301447968632780782827168100000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 118569372541800590228731069338562151856364544 rfl
  have hBridge19 : (rup (q11EdgeS004G014082P00LogArgument / pow2z q11EdgeS004G014082P00LogK)) = N3.frac (1111113433820) 1099511627776 := root129_rup_cert (1111113433820 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS004G014082P00LogUp = N3.frac (277778358455) (274877906944) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1111113433820 : Int) * 274877906944 = (277778358455 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS004G014082P00LogArgument / pow2z q11EdgeS004G014082P00LogK)) = q11EdgeS004G014082P00LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS004G014082P00LogY_exact : logCoordinate q11EdgeS004G014082P00LogDown = q11EdgeS004G014082P00LogY := by
  have hBridge1 : q11EdgeS004G014082P00LogDown = N3.frac (1111113433819) (1099511627776) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((1111113433819 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (11601806043 : Int) * 1099511627776 * 1 := rfl
  have hBridge7 : (q11EdgeS004G014082P00LogDown - (1 : Rat)) = N3.frac (11601806043) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((1111113433819 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (2210625061595 : Int) * 1099511627776 * 1 := rfl
  have hBridge13 : (q11EdgeS004G014082P00LogDown + (1 : Rat)) = N3.frac (2210625061595) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (2210625061595 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2210625061595 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (11601806043 : Int) * 1099511627776 * (2210625061595 : Int) = (11601806043 : Int) * 1099511627776 * (2210625061595 : Int) := rfl
  have hBridge19 : ((q11EdgeS004G014082P00LogDown - (1 : Rat)) / (q11EdgeS004G014082P00LogDown + (1 : Rat))) = N3.frac (11601806043) (2210625061595) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS004G014082P00LogDown = ((q11EdgeS004G014082P00LogDown - (1 : Rat)) / (q11EdgeS004G014082P00LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS004G014082P00LogDown = N3.frac (11601806043) (2210625061595) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS004G014082P00LogY = N3.frac (11601806043) (2210625061595) := rfl
  have hInt23 : (2210625061595 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (2210625061595 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (11601806043 : Int) * 2210625061595 = (11601806043 : Int) * 2210625061595 := rfl
  have hBridge26 : logCoordinate q11EdgeS004G014082P00LogDown = q11EdgeS004G014082P00LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS004G014082P00LogH0 : Rat := ((214607850726421128842919880631094388172315864473235961449390661833968363752870022041809326220844386645802639863239923934203068 : Rat) / 214605880352896831751663691383406796345411154466923005194411627968036286044740553371547120236274904457221178371099703876953125)
def q11EdgeS004G014082P00LogH1 : Rat := ((43915579356384269648372164525463062845173108596041046541743999275583827149961283261546562544494675021 : Rat) / 131744560793020864906331547962323922626403801342502229265828594083230083818863591763971673651590234375)
def q11EdgeS004G014082P00LogH2 : Rat := ((1797296798919267615533563845300548810770325082209106924736516022776268083168 : Rat) / 8986307194070677334075401874172613569981703635722598252433403948385316203125)
def q11EdgeS004G014082P00LogH3 : Rat := ((262701375117006982937857361212337563642274024222407 : Rat) / 1838870231153049273248513510156919059458329656448125)
def q11EdgeS004G014082P00LogH4 : Rat := ((53756706209602007505244916 : Rat) / 483799453132237856850458475)
def q11EdgeS004G014082P00LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS004G014082P00LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS004G014082P00LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS004G014082P00LogP1 : Rat := ((134601903459391317849 : Rat) / 4886863162951897543944025)
def q11EdgeS004G014082P00LogP2 : Rat := ((18117672414891300419346916209040945986801 : Rat) / 23881431573416224327902772859180767005952333200625)
def q11EdgeS004G014082P00LogP3 : Rat := ((2438673193298075981622181730647603307929126827581139149711049 : Rat) / 116705288234684121221758465898345630778983164100293483797836414914095015625)
def q11EdgeS004G014082P00LogP4 : Rat := ((328250053733313165437170927830549197689129495963707540873269210488653107666213601 : Rat) / 570322773995761319940829211958112219161921217932910083401855385641688674540535029281262656500390625)
def q11EdgeS004G014082P00LogP5 : Rat := ((44183082043151431331348831285471294290426099057984678509377051040870443102074363890873853975317864249 : Rat) / 2787089355232426386385242745239049303187157850219779288239112051532938779801825368461650912159414343600275043780515634765625)
def q11EdgeS004G014082P00LogP6 : Rat := ((5947126943710635060807199772229340654323006225209800062197153341102604799695242643960618731448818559749927023020192680401 : Rat) / 13620124301940699967501104011838233463706045651652164152684923136257390853550591616003476579091673213704859904862289782917319228617635090468994140625)
theorem q11EdgeS004G014082P00LogH6_exact : hsum (q11EdgeS004G014082P00LogY ^ 2) 6 0 = q11EdgeS004G014082P00LogH6 := by
  have hBridge1 : q11EdgeS004G014082P00LogY = N3.frac (11601806043) (2210625061595) := rfl
  have hInt2 : (2210625061595 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2210625061595 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4886863162951897543944025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (11601806043 : Int) * (11601806043 : Int) * (4886863162951897543944025 : Int) = (134601903459391317849 : Int) * 2210625061595 * 2210625061595 := rfl
  have hBridge6 : (q11EdgeS004G014082P00LogY * q11EdgeS004G014082P00LogY) = N3.frac (134601903459391317849) (4886863162951897543944025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G014082P00LogY ^ 2) = (q11EdgeS004G014082P00LogY * q11EdgeS004G014082P00LogY) := pow_two q11EdgeS004G014082P00LogY
  have hBridge8 : (q11EdgeS004G014082P00LogY ^ 2) = N3.frac (134601903459391317849) (4886863162951897543944025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G014082P00LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS004G014082P00LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS004G014082P00LogH5_exact : hsum (q11EdgeS004G014082P00LogY ^ 2) 5 1 = q11EdgeS004G014082P00LogH5 := by
  have hBridge1 : q11EdgeS004G014082P00LogY = N3.frac (11601806043) (2210625061595) := rfl
  have hInt2 : (2210625061595 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2210625061595 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4886863162951897543944025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (11601806043 : Int) * (11601806043 : Int) * (4886863162951897543944025 : Int) = (134601903459391317849 : Int) * 2210625061595 * 2210625061595 := rfl
  have hBridge6 : (q11EdgeS004G014082P00LogY * q11EdgeS004G014082P00LogY) = N3.frac (134601903459391317849) (4886863162951897543944025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G014082P00LogY ^ 2) = (q11EdgeS004G014082P00LogY * q11EdgeS004G014082P00LogY) := pow_two q11EdgeS004G014082P00LogY
  have hBridge8 : (q11EdgeS004G014082P00LogY ^ 2) = N3.frac (134601903459391317849) (4886863162951897543944025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G014082P00LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G014082P00LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (4886863162951897543944025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (134601903459391317849 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 4886863162951897543944025 * 1 := rfl
  have hBridge23 : ((q11EdgeS004G014082P00LogY ^ 2) * q11EdgeS004G014082P00LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS004G014082P00LogY ^ 2) * q11EdgeS004G014082P00LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS004G014082P00LogY ^ 2) * q11EdgeS004G014082P00LogH6)) = q11EdgeS004G014082P00LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G014082P00LogY ^ 2) 5 0 q11EdgeS004G014082P00LogH6 q11EdgeS004G014082P00LogH5 q11EdgeS004G014082P00LogH6_exact hBridge32
theorem q11EdgeS004G014082P00LogH4_exact : hsum (q11EdgeS004G014082P00LogY ^ 2) 4 2 = q11EdgeS004G014082P00LogH4 := by
  have hBridge1 : q11EdgeS004G014082P00LogY = N3.frac (11601806043) (2210625061595) := rfl
  have hInt2 : (2210625061595 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2210625061595 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4886863162951897543944025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (11601806043 : Int) * (11601806043 : Int) * (4886863162951897543944025 : Int) = (134601903459391317849 : Int) * 2210625061595 * 2210625061595 := rfl
  have hBridge6 : (q11EdgeS004G014082P00LogY * q11EdgeS004G014082P00LogY) = N3.frac (134601903459391317849) (4886863162951897543944025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G014082P00LogY ^ 2) = (q11EdgeS004G014082P00LogY * q11EdgeS004G014082P00LogY) := pow_two q11EdgeS004G014082P00LogY
  have hBridge8 : (q11EdgeS004G014082P00LogY ^ 2) = N3.frac (134601903459391317849) (4886863162951897543944025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G014082P00LogH4 = N3.frac (53756706209602007505244916) (483799453132237856850458475) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G014082P00LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (4886863162951897543944025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (53755494792470872983384275 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (134601903459391317849 : Int) * (1 : Int) * (53755494792470872983384275 : Int) = (134601903459391317849 : Int) * 4886863162951897543944025 * 11 := rfl
  have hBridge23 : ((q11EdgeS004G014082P00LogY ^ 2) * q11EdgeS004G014082P00LogH5) = N3.frac (134601903459391317849) (53755494792470872983384275) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (53755494792470872983384275 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (483799453132237856850458475 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 53755494792470872983384275 + (134601903459391317849 : Int) * 9) * (483799453132237856850458475 : Int) = (53756706209602007505244916 : Int) * 9 * 53755494792470872983384275 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS004G014082P00LogY ^ 2) * q11EdgeS004G014082P00LogH5)) = N3.frac (53756706209602007505244916) (483799453132237856850458475) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (483799453132237856850458475 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (483799453132237856850458475 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (53756706209602007505244916 : Int) * 483799453132237856850458475 = (53756706209602007505244916 : Int) * 483799453132237856850458475 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS004G014082P00LogY ^ 2) * q11EdgeS004G014082P00LogH5)) = q11EdgeS004G014082P00LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G014082P00LogY ^ 2) 4 1 q11EdgeS004G014082P00LogH5 q11EdgeS004G014082P00LogH4 q11EdgeS004G014082P00LogH5_exact hBridge32
theorem q11EdgeS004G014082P00LogH3_exact : hsum (q11EdgeS004G014082P00LogY ^ 2) 3 3 = q11EdgeS004G014082P00LogH3 := by
  have hBridge1 : q11EdgeS004G014082P00LogY = N3.frac (11601806043) (2210625061595) := rfl
  have hInt2 : (2210625061595 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2210625061595 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4886863162951897543944025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (11601806043 : Int) * (11601806043 : Int) * (4886863162951897543944025 : Int) = (134601903459391317849 : Int) * 2210625061595 * 2210625061595 := rfl
  have hBridge6 : (q11EdgeS004G014082P00LogY * q11EdgeS004G014082P00LogY) = N3.frac (134601903459391317849) (4886863162951897543944025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G014082P00LogY ^ 2) = (q11EdgeS004G014082P00LogY * q11EdgeS004G014082P00LogY) := pow_two q11EdgeS004G014082P00LogY
  have hBridge8 : (q11EdgeS004G014082P00LogY ^ 2) = N3.frac (134601903459391317849) (4886863162951897543944025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G014082P00LogH3 = N3.frac (262701375117006982937857361212337563642274024222407) (1838870231153049273248513510156919059458329656448125) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G014082P00LogH4 = N3.frac (53756706209602007505244916) (483799453132237856850458475) := rfl
  have hInt19 : (4886863162951897543944025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (483799453132237856850458475 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (262695747307578467606930501450988437065475665206875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (134601903459391317849 : Int) * (53756706209602007505244916 : Int) * (262695747307578467606930501450988437065475665206875 : Int) = (803972775502190132408537335589510971194145076 : Int) * 4886863162951897543944025 * 483799453132237856850458475 := rfl
  have hBridge23 : ((q11EdgeS004G014082P00LogY ^ 2) * q11EdgeS004G014082P00LogH4) = N3.frac (803972775502190132408537335589510971194145076) (262695747307578467606930501450988437065475665206875) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (262695747307578467606930501450988437065475665206875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1838870231153049273248513510156919059458329656448125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 262695747307578467606930501450988437065475665206875 + (803972775502190132408537335589510971194145076 : Int) * 7) * (1838870231153049273248513510156919059458329656448125 : Int) = (262701375117006982937857361212337563642274024222407 : Int) * 7 * 262695747307578467606930501450988437065475665206875 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS004G014082P00LogY ^ 2) * q11EdgeS004G014082P00LogH4)) = N3.frac (262701375117006982937857361212337563642274024222407) (1838870231153049273248513510156919059458329656448125) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1838870231153049273248513510156919059458329656448125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1838870231153049273248513510156919059458329656448125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (262701375117006982937857361212337563642274024222407 : Int) * 1838870231153049273248513510156919059458329656448125 = (262701375117006982937857361212337563642274024222407 : Int) * 1838870231153049273248513510156919059458329656448125 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS004G014082P00LogY ^ 2) * q11EdgeS004G014082P00LogH4)) = q11EdgeS004G014082P00LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G014082P00LogY ^ 2) 3 2 q11EdgeS004G014082P00LogH4 q11EdgeS004G014082P00LogH3 q11EdgeS004G014082P00LogH4_exact hBridge32
theorem q11EdgeS004G014082P00LogH2_exact : hsum (q11EdgeS004G014082P00LogY ^ 2) 2 4 = q11EdgeS004G014082P00LogH2 := by
  have hBridge1 : q11EdgeS004G014082P00LogY = N3.frac (11601806043) (2210625061595) := rfl
  have hInt2 : (2210625061595 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2210625061595 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4886863162951897543944025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (11601806043 : Int) * (11601806043 : Int) * (4886863162951897543944025 : Int) = (134601903459391317849 : Int) * 2210625061595 * 2210625061595 := rfl
  have hBridge6 : (q11EdgeS004G014082P00LogY * q11EdgeS004G014082P00LogY) = N3.frac (134601903459391317849) (4886863162951897543944025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G014082P00LogY ^ 2) = (q11EdgeS004G014082P00LogY * q11EdgeS004G014082P00LogY) := pow_two q11EdgeS004G014082P00LogY
  have hBridge8 : (q11EdgeS004G014082P00LogY ^ 2) = N3.frac (134601903459391317849) (4886863162951897543944025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G014082P00LogH2 = N3.frac (1797296798919267615533563845300548810770325082209106924736516022776268083168) (8986307194070677334075401874172613569981703635722598252433403948385316203125) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G014082P00LogH3 = N3.frac (262701375117006982937857361212337563642274024222407) (1838870231153049273248513510156919059458329656448125) := rfl
  have hInt19 : (4886863162951897543944025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1838870231153049273248513510156919059458329656448125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (8986307194070677334075401874172613569981703635722598252433403948385316203125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (134601903459391317849 : Int) * (262701375117006982937857361212337563642274024222407 : Int) * (8986307194070677334075401874172613569981703635722598252433403948385316203125 : Int) = (35360105132148718483470466026096773984355064587274249835233099204842543 : Int) * 4886863162951897543944025 * 1838870231153049273248513510156919059458329656448125 := rfl
  have hBridge23 : ((q11EdgeS004G014082P00LogY ^ 2) * q11EdgeS004G014082P00LogH3) = N3.frac (35360105132148718483470466026096773984355064587274249835233099204842543) (8986307194070677334075401874172613569981703635722598252433403948385316203125) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (8986307194070677334075401874172613569981703635722598252433403948385316203125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (8986307194070677334075401874172613569981703635722598252433403948385316203125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 8986307194070677334075401874172613569981703635722598252433403948385316203125 + (35360105132148718483470466026096773984355064587274249835233099204842543 : Int) * 5) * (8986307194070677334075401874172613569981703635722598252433403948385316203125 : Int) = (1797296798919267615533563845300548810770325082209106924736516022776268083168 : Int) * 5 * 8986307194070677334075401874172613569981703635722598252433403948385316203125 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS004G014082P00LogY ^ 2) * q11EdgeS004G014082P00LogH3)) = N3.frac (1797296798919267615533563845300548810770325082209106924736516022776268083168) (8986307194070677334075401874172613569981703635722598252433403948385316203125) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (8986307194070677334075401874172613569981703635722598252433403948385316203125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (8986307194070677334075401874172613569981703635722598252433403948385316203125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1797296798919267615533563845300548810770325082209106924736516022776268083168 : Int) * 8986307194070677334075401874172613569981703635722598252433403948385316203125 = (1797296798919267615533563845300548810770325082209106924736516022776268083168 : Int) * 8986307194070677334075401874172613569981703635722598252433403948385316203125 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS004G014082P00LogY ^ 2) * q11EdgeS004G014082P00LogH3)) = q11EdgeS004G014082P00LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G014082P00LogY ^ 2) 2 3 q11EdgeS004G014082P00LogH3 q11EdgeS004G014082P00LogH2 q11EdgeS004G014082P00LogH3_exact hBridge32
theorem q11EdgeS004G014082P00LogH1_exact : hsum (q11EdgeS004G014082P00LogY ^ 2) 1 5 = q11EdgeS004G014082P00LogH1 := by
  have hBridge1 : q11EdgeS004G014082P00LogY = N3.frac (11601806043) (2210625061595) := rfl
  have hInt2 : (2210625061595 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2210625061595 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4886863162951897543944025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (11601806043 : Int) * (11601806043 : Int) * (4886863162951897543944025 : Int) = (134601903459391317849 : Int) * 2210625061595 * 2210625061595 := rfl
  have hBridge6 : (q11EdgeS004G014082P00LogY * q11EdgeS004G014082P00LogY) = N3.frac (134601903459391317849) (4886863162951897543944025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G014082P00LogY ^ 2) = (q11EdgeS004G014082P00LogY * q11EdgeS004G014082P00LogY) := pow_two q11EdgeS004G014082P00LogY
  have hBridge8 : (q11EdgeS004G014082P00LogY ^ 2) = N3.frac (134601903459391317849) (4886863162951897543944025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G014082P00LogH1 = N3.frac (43915579356384269648372164525463062845173108596041046541743999275583827149961283261546562544494675021) (131744560793020864906331547962323922626403801342502229265828594083230083818863591763971673651590234375) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G014082P00LogH2 = N3.frac (1797296798919267615533563845300548810770325082209106924736516022776268083168) (8986307194070677334075401874172613569981703635722598252433403948385316203125) := rfl
  have hInt19 : (4886863162951897543944025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (8986307194070677334075401874172613569981703635722598252433403948385316203125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (43914853597673621635443849320774640875467933780834076421942864694410027939621197254657224550530078125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (134601903459391317849 : Int) * (1797296798919267615533563845300548810770325082209106924736516022776268083168 : Int) * (43914853597673621635443849320774640875467933780834076421942864694410027939621197254657224550530078125 : Int) = (241919570216004309438401562807323235058271735656706600378193724599736780028668963112664654865632 : Int) * 4886863162951897543944025 * 8986307194070677334075401874172613569981703635722598252433403948385316203125 := rfl
  have hBridge23 : ((q11EdgeS004G014082P00LogY ^ 2) * q11EdgeS004G014082P00LogH2) = N3.frac (241919570216004309438401562807323235058271735656706600378193724599736780028668963112664654865632) (43914853597673621635443849320774640875467933780834076421942864694410027939621197254657224550530078125) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (43914853597673621635443849320774640875467933780834076421942864694410027939621197254657224550530078125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (131744560793020864906331547962323922626403801342502229265828594083230083818863591763971673651590234375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 43914853597673621635443849320774640875467933780834076421942864694410027939621197254657224550530078125 + (241919570216004309438401562807323235058271735656706600378193724599736780028668963112664654865632 : Int) * 3) * (131744560793020864906331547962323922626403801342502229265828594083230083818863591763971673651590234375 : Int) = (43915579356384269648372164525463062845173108596041046541743999275583827149961283261546562544494675021 : Int) * 3 * 43914853597673621635443849320774640875467933780834076421942864694410027939621197254657224550530078125 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS004G014082P00LogY ^ 2) * q11EdgeS004G014082P00LogH2)) = N3.frac (43915579356384269648372164525463062845173108596041046541743999275583827149961283261546562544494675021) (131744560793020864906331547962323922626403801342502229265828594083230083818863591763971673651590234375) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (131744560793020864906331547962323922626403801342502229265828594083230083818863591763971673651590234375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (131744560793020864906331547962323922626403801342502229265828594083230083818863591763971673651590234375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (43915579356384269648372164525463062845173108596041046541743999275583827149961283261546562544494675021 : Int) * 131744560793020864906331547962323922626403801342502229265828594083230083818863591763971673651590234375 = (43915579356384269648372164525463062845173108596041046541743999275583827149961283261546562544494675021 : Int) * 131744560793020864906331547962323922626403801342502229265828594083230083818863591763971673651590234375 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS004G014082P00LogY ^ 2) * q11EdgeS004G014082P00LogH2)) = q11EdgeS004G014082P00LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G014082P00LogY ^ 2) 1 4 q11EdgeS004G014082P00LogH2 q11EdgeS004G014082P00LogH1 q11EdgeS004G014082P00LogH2_exact hBridge32
theorem q11EdgeS004G014082P00LogH0_exact : hsum (q11EdgeS004G014082P00LogY ^ 2) 0 6 = q11EdgeS004G014082P00LogH0 := by
  have hBridge1 : q11EdgeS004G014082P00LogY = N3.frac (11601806043) (2210625061595) := rfl
  have hInt2 : (2210625061595 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2210625061595 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4886863162951897543944025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (11601806043 : Int) * (11601806043 : Int) * (4886863162951897543944025 : Int) = (134601903459391317849 : Int) * 2210625061595 * 2210625061595 := rfl
  have hBridge6 : (q11EdgeS004G014082P00LogY * q11EdgeS004G014082P00LogY) = N3.frac (134601903459391317849) (4886863162951897543944025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G014082P00LogY ^ 2) = (q11EdgeS004G014082P00LogY * q11EdgeS004G014082P00LogY) := pow_two q11EdgeS004G014082P00LogY
  have hBridge8 : (q11EdgeS004G014082P00LogY ^ 2) = N3.frac (134601903459391317849) (4886863162951897543944025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G014082P00LogH0 = N3.frac (214607850726421128842919880631094388172315864473235961449390661833968363752870022041809326220844386645802639863239923934203068) (214605880352896831751663691383406796345411154466923005194411627968036286044740553371547120236274904457221178371099703876953125) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G014082P00LogH1 = N3.frac (43915579356384269648372164525463062845173108596041046541743999275583827149961283261546562544494675021) (131744560793020864906331547962323922626403801342502229265828594083230083818863591763971673651590234375) := rfl
  have hInt19 : (4886863162951897543944025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (131744560793020864906331547962323922626403801342502229265828594083230083818863591763971673651590234375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (214605880352896831751663691383406796345411154466923005194411627968036286044740553371547120236274904457221178371099703876953125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (134601903459391317849 : Int) * (43915579356384269648372164525463062845173108596041046541743999275583827149961283261546562544494675021 : Int) * (214605880352896831751663691383406796345411154466923005194411627968036286044740553371547120236274904457221178371099703876953125 : Int) = (1970373524297091256189247687591826904710006312956254979033865932077708129468670262205984569482188581461492140220057249943 : Int) * 4886863162951897543944025 * 131744560793020864906331547962323922626403801342502229265828594083230083818863591763971673651590234375 := rfl
  have hBridge23 : ((q11EdgeS004G014082P00LogY ^ 2) * q11EdgeS004G014082P00LogH1) = N3.frac (1970373524297091256189247687591826904710006312956254979033865932077708129468670262205984569482188581461492140220057249943) (214605880352896831751663691383406796345411154466923005194411627968036286044740553371547120236274904457221178371099703876953125) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (214605880352896831751663691383406796345411154466923005194411627968036286044740553371547120236274904457221178371099703876953125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (214605880352896831751663691383406796345411154466923005194411627968036286044740553371547120236274904457221178371099703876953125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 214605880352896831751663691383406796345411154466923005194411627968036286044740553371547120236274904457221178371099703876953125 + (1970373524297091256189247687591826904710006312956254979033865932077708129468670262205984569482188581461492140220057249943 : Int) * 1) * (214605880352896831751663691383406796345411154466923005194411627968036286044740553371547120236274904457221178371099703876953125 : Int) = (214607850726421128842919880631094388172315864473235961449390661833968363752870022041809326220844386645802639863239923934203068 : Int) * 1 * 214605880352896831751663691383406796345411154466923005194411627968036286044740553371547120236274904457221178371099703876953125 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS004G014082P00LogY ^ 2) * q11EdgeS004G014082P00LogH1)) = N3.frac (214607850726421128842919880631094388172315864473235961449390661833968363752870022041809326220844386645802639863239923934203068) (214605880352896831751663691383406796345411154466923005194411627968036286044740553371547120236274904457221178371099703876953125) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (214605880352896831751663691383406796345411154466923005194411627968036286044740553371547120236274904457221178371099703876953125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (214605880352896831751663691383406796345411154466923005194411627968036286044740553371547120236274904457221178371099703876953125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (214607850726421128842919880631094388172315864473235961449390661833968363752870022041809326220844386645802639863239923934203068 : Int) * 214605880352896831751663691383406796345411154466923005194411627968036286044740553371547120236274904457221178371099703876953125 = (214607850726421128842919880631094388172315864473235961449390661833968363752870022041809326220844386645802639863239923934203068 : Int) * 214605880352896831751663691383406796345411154466923005194411627968036286044740553371547120236274904457221178371099703876953125 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS004G014082P00LogY ^ 2) * q11EdgeS004G014082P00LogH1)) = q11EdgeS004G014082P00LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G014082P00LogY ^ 2) 0 5 q11EdgeS004G014082P00LogH1 q11EdgeS004G014082P00LogH0 q11EdgeS004G014082P00LogH1_exact hBridge32
theorem q11EdgeS004G014082P00LogP0_exact : (q11EdgeS004G014082P00LogY ^ 2) ^ (0 : Nat) = q11EdgeS004G014082P00LogP0 := by
  have hBridge1 : q11EdgeS004G014082P00LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS004G014082P00LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS004G014082P00LogP1_exact : (q11EdgeS004G014082P00LogY ^ 2) ^ (1 : Nat) = q11EdgeS004G014082P00LogP1 := by
  have hBridge1 : q11EdgeS004G014082P00LogP1 = N3.frac (134601903459391317849) (4886863162951897543944025) := rfl
  have hBridge2 : q11EdgeS004G014082P00LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS004G014082P00LogY = N3.frac (11601806043) (2210625061595) := rfl
  have hInt4 : (2210625061595 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2210625061595 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4886863162951897543944025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (11601806043 : Int) * (11601806043 : Int) * (4886863162951897543944025 : Int) = (134601903459391317849 : Int) * 2210625061595 * 2210625061595 := rfl
  have hBridge8 : (q11EdgeS004G014082P00LogY * q11EdgeS004G014082P00LogY) = N3.frac (134601903459391317849) (4886863162951897543944025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G014082P00LogY ^ 2) = (q11EdgeS004G014082P00LogY * q11EdgeS004G014082P00LogY) := pow_two q11EdgeS004G014082P00LogY
  have hBridge10 : (q11EdgeS004G014082P00LogY ^ 2) = N3.frac (134601903459391317849) (4886863162951897543944025) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4886863162951897543944025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4886863162951897543944025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (134601903459391317849 : Int) * (4886863162951897543944025 : Int) = (134601903459391317849 : Int) * 1 * 4886863162951897543944025 := rfl
  have hBridge15 : (q11EdgeS004G014082P00LogP0 * (q11EdgeS004G014082P00LogY ^ 2)) = N3.frac (134601903459391317849) (4886863162951897543944025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (4886863162951897543944025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (4886863162951897543944025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (134601903459391317849 : Int) * 4886863162951897543944025 = (134601903459391317849 : Int) * 4886863162951897543944025 := rfl
  have hBridge19 : (q11EdgeS004G014082P00LogP0 * (q11EdgeS004G014082P00LogY ^ 2)) = q11EdgeS004G014082P00LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G014082P00LogY ^ 2) 0 q11EdgeS004G014082P00LogP0 q11EdgeS004G014082P00LogP1 q11EdgeS004G014082P00LogP0_exact hBridge19
theorem q11EdgeS004G014082P00LogP2_exact : (q11EdgeS004G014082P00LogY ^ 2) ^ (2 : Nat) = q11EdgeS004G014082P00LogP2 := by
  have hBridge1 : q11EdgeS004G014082P00LogP2 = N3.frac (18117672414891300419346916209040945986801) (23881431573416224327902772859180767005952333200625) := rfl
  have hBridge2 : q11EdgeS004G014082P00LogP1 = N3.frac (134601903459391317849) (4886863162951897543944025) := rfl
  have hBridge3 : q11EdgeS004G014082P00LogY = N3.frac (11601806043) (2210625061595) := rfl
  have hInt4 : (2210625061595 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2210625061595 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4886863162951897543944025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (11601806043 : Int) * (11601806043 : Int) * (4886863162951897543944025 : Int) = (134601903459391317849 : Int) * 2210625061595 * 2210625061595 := rfl
  have hBridge8 : (q11EdgeS004G014082P00LogY * q11EdgeS004G014082P00LogY) = N3.frac (134601903459391317849) (4886863162951897543944025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G014082P00LogY ^ 2) = (q11EdgeS004G014082P00LogY * q11EdgeS004G014082P00LogY) := pow_two q11EdgeS004G014082P00LogY
  have hBridge10 : (q11EdgeS004G014082P00LogY ^ 2) = N3.frac (134601903459391317849) (4886863162951897543944025) := hBridge9.trans hBridge8
  have hInt11 : (4886863162951897543944025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4886863162951897543944025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (23881431573416224327902772859180767005952333200625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (134601903459391317849 : Int) * (134601903459391317849 : Int) * (23881431573416224327902772859180767005952333200625 : Int) = (18117672414891300419346916209040945986801 : Int) * 4886863162951897543944025 * 4886863162951897543944025 := rfl
  have hBridge15 : (q11EdgeS004G014082P00LogP1 * (q11EdgeS004G014082P00LogY ^ 2)) = N3.frac (18117672414891300419346916209040945986801) (23881431573416224327902772859180767005952333200625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (23881431573416224327902772859180767005952333200625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (23881431573416224327902772859180767005952333200625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (18117672414891300419346916209040945986801 : Int) * 23881431573416224327902772859180767005952333200625 = (18117672414891300419346916209040945986801 : Int) * 23881431573416224327902772859180767005952333200625 := rfl
  have hBridge19 : (q11EdgeS004G014082P00LogP1 * (q11EdgeS004G014082P00LogY ^ 2)) = q11EdgeS004G014082P00LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G014082P00LogY ^ 2) 1 q11EdgeS004G014082P00LogP1 q11EdgeS004G014082P00LogP2 q11EdgeS004G014082P00LogP1_exact hBridge19
theorem q11EdgeS004G014082P00LogP3_exact : (q11EdgeS004G014082P00LogY ^ 2) ^ (3 : Nat) = q11EdgeS004G014082P00LogP3 := by
  have hBridge1 : q11EdgeS004G014082P00LogP3 = N3.frac (2438673193298075981622181730647603307929126827581139149711049) (116705288234684121221758465898345630778983164100293483797836414914095015625) := rfl
  have hBridge2 : q11EdgeS004G014082P00LogP2 = N3.frac (18117672414891300419346916209040945986801) (23881431573416224327902772859180767005952333200625) := rfl
  have hBridge3 : q11EdgeS004G014082P00LogY = N3.frac (11601806043) (2210625061595) := rfl
  have hInt4 : (2210625061595 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2210625061595 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4886863162951897543944025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (11601806043 : Int) * (11601806043 : Int) * (4886863162951897543944025 : Int) = (134601903459391317849 : Int) * 2210625061595 * 2210625061595 := rfl
  have hBridge8 : (q11EdgeS004G014082P00LogY * q11EdgeS004G014082P00LogY) = N3.frac (134601903459391317849) (4886863162951897543944025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G014082P00LogY ^ 2) = (q11EdgeS004G014082P00LogY * q11EdgeS004G014082P00LogY) := pow_two q11EdgeS004G014082P00LogY
  have hBridge10 : (q11EdgeS004G014082P00LogY ^ 2) = N3.frac (134601903459391317849) (4886863162951897543944025) := hBridge9.trans hBridge8
  have hInt11 : (23881431573416224327902772859180767005952333200625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4886863162951897543944025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (116705288234684121221758465898345630778983164100293483797836414914095015625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (18117672414891300419346916209040945986801 : Int) * (134601903459391317849 : Int) * (116705288234684121221758465898345630778983164100293483797836414914095015625 : Int) = (2438673193298075981622181730647603307929126827581139149711049 : Int) * 23881431573416224327902772859180767005952333200625 * 4886863162951897543944025 := rfl
  have hBridge15 : (q11EdgeS004G014082P00LogP2 * (q11EdgeS004G014082P00LogY ^ 2)) = N3.frac (2438673193298075981622181730647603307929126827581139149711049) (116705288234684121221758465898345630778983164100293483797836414914095015625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (116705288234684121221758465898345630778983164100293483797836414914095015625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (116705288234684121221758465898345630778983164100293483797836414914095015625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (2438673193298075981622181730647603307929126827581139149711049 : Int) * 116705288234684121221758465898345630778983164100293483797836414914095015625 = (2438673193298075981622181730647603307929126827581139149711049 : Int) * 116705288234684121221758465898345630778983164100293483797836414914095015625 := rfl
  have hBridge19 : (q11EdgeS004G014082P00LogP2 * (q11EdgeS004G014082P00LogY ^ 2)) = q11EdgeS004G014082P00LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G014082P00LogY ^ 2) 2 q11EdgeS004G014082P00LogP2 q11EdgeS004G014082P00LogP3 q11EdgeS004G014082P00LogP2_exact hBridge19
theorem q11EdgeS004G014082P00LogP4_exact : (q11EdgeS004G014082P00LogY ^ 2) ^ (4 : Nat) = q11EdgeS004G014082P00LogP4 := by
  have hBridge1 : q11EdgeS004G014082P00LogP4 = N3.frac (328250053733313165437170927830549197689129495963707540873269210488653107666213601) (570322773995761319940829211958112219161921217932910083401855385641688674540535029281262656500390625) := rfl
  have hBridge2 : q11EdgeS004G014082P00LogP3 = N3.frac (2438673193298075981622181730647603307929126827581139149711049) (116705288234684121221758465898345630778983164100293483797836414914095015625) := rfl
  have hBridge3 : q11EdgeS004G014082P00LogY = N3.frac (11601806043) (2210625061595) := rfl
  have hInt4 : (2210625061595 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2210625061595 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4886863162951897543944025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (11601806043 : Int) * (11601806043 : Int) * (4886863162951897543944025 : Int) = (134601903459391317849 : Int) * 2210625061595 * 2210625061595 := rfl
  have hBridge8 : (q11EdgeS004G014082P00LogY * q11EdgeS004G014082P00LogY) = N3.frac (134601903459391317849) (4886863162951897543944025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G014082P00LogY ^ 2) = (q11EdgeS004G014082P00LogY * q11EdgeS004G014082P00LogY) := pow_two q11EdgeS004G014082P00LogY
  have hBridge10 : (q11EdgeS004G014082P00LogY ^ 2) = N3.frac (134601903459391317849) (4886863162951897543944025) := hBridge9.trans hBridge8
  have hInt11 : (116705288234684121221758465898345630778983164100293483797836414914095015625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4886863162951897543944025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (570322773995761319940829211958112219161921217932910083401855385641688674540535029281262656500390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (2438673193298075981622181730647603307929126827581139149711049 : Int) * (134601903459391317849 : Int) * (570322773995761319940829211958112219161921217932910083401855385641688674540535029281262656500390625 : Int) = (328250053733313165437170927830549197689129495963707540873269210488653107666213601 : Int) * 116705288234684121221758465898345630778983164100293483797836414914095015625 * 4886863162951897543944025 := rfl
  have hBridge15 : (q11EdgeS004G014082P00LogP3 * (q11EdgeS004G014082P00LogY ^ 2)) = N3.frac (328250053733313165437170927830549197689129495963707540873269210488653107666213601) (570322773995761319940829211958112219161921217932910083401855385641688674540535029281262656500390625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (570322773995761319940829211958112219161921217932910083401855385641688674540535029281262656500390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (570322773995761319940829211958112219161921217932910083401855385641688674540535029281262656500390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (328250053733313165437170927830549197689129495963707540873269210488653107666213601 : Int) * 570322773995761319940829211958112219161921217932910083401855385641688674540535029281262656500390625 = (328250053733313165437170927830549197689129495963707540873269210488653107666213601 : Int) * 570322773995761319940829211958112219161921217932910083401855385641688674540535029281262656500390625 := rfl
  have hBridge19 : (q11EdgeS004G014082P00LogP3 * (q11EdgeS004G014082P00LogY ^ 2)) = q11EdgeS004G014082P00LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G014082P00LogY ^ 2) 3 q11EdgeS004G014082P00LogP3 q11EdgeS004G014082P00LogP4 q11EdgeS004G014082P00LogP3_exact hBridge19
theorem q11EdgeS004G014082P00LogP5_exact : (q11EdgeS004G014082P00LogY ^ 2) ^ (5 : Nat) = q11EdgeS004G014082P00LogP5 := by
  have hBridge1 : q11EdgeS004G014082P00LogP5 = N3.frac (44183082043151431331348831285471294290426099057984678509377051040870443102074363890873853975317864249) (2787089355232426386385242745239049303187157850219779288239112051532938779801825368461650912159414343600275043780515634765625) := rfl
  have hBridge2 : q11EdgeS004G014082P00LogP4 = N3.frac (328250053733313165437170927830549197689129495963707540873269210488653107666213601) (570322773995761319940829211958112219161921217932910083401855385641688674540535029281262656500390625) := rfl
  have hBridge3 : q11EdgeS004G014082P00LogY = N3.frac (11601806043) (2210625061595) := rfl
  have hInt4 : (2210625061595 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2210625061595 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4886863162951897543944025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (11601806043 : Int) * (11601806043 : Int) * (4886863162951897543944025 : Int) = (134601903459391317849 : Int) * 2210625061595 * 2210625061595 := rfl
  have hBridge8 : (q11EdgeS004G014082P00LogY * q11EdgeS004G014082P00LogY) = N3.frac (134601903459391317849) (4886863162951897543944025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G014082P00LogY ^ 2) = (q11EdgeS004G014082P00LogY * q11EdgeS004G014082P00LogY) := pow_two q11EdgeS004G014082P00LogY
  have hBridge10 : (q11EdgeS004G014082P00LogY ^ 2) = N3.frac (134601903459391317849) (4886863162951897543944025) := hBridge9.trans hBridge8
  have hInt11 : (570322773995761319940829211958112219161921217932910083401855385641688674540535029281262656500390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4886863162951897543944025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2787089355232426386385242745239049303187157850219779288239112051532938779801825368461650912159414343600275043780515634765625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (328250053733313165437170927830549197689129495963707540873269210488653107666213601 : Int) * (134601903459391317849 : Int) * (2787089355232426386385242745239049303187157850219779288239112051532938779801825368461650912159414343600275043780515634765625 : Int) = (44183082043151431331348831285471294290426099057984678509377051040870443102074363890873853975317864249 : Int) * 570322773995761319940829211958112219161921217932910083401855385641688674540535029281262656500390625 * 4886863162951897543944025 := rfl
  have hBridge15 : (q11EdgeS004G014082P00LogP4 * (q11EdgeS004G014082P00LogY ^ 2)) = N3.frac (44183082043151431331348831285471294290426099057984678509377051040870443102074363890873853975317864249) (2787089355232426386385242745239049303187157850219779288239112051532938779801825368461650912159414343600275043780515634765625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (2787089355232426386385242745239049303187157850219779288239112051532938779801825368461650912159414343600275043780515634765625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2787089355232426386385242745239049303187157850219779288239112051532938779801825368461650912159414343600275043780515634765625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (44183082043151431331348831285471294290426099057984678509377051040870443102074363890873853975317864249 : Int) * 2787089355232426386385242745239049303187157850219779288239112051532938779801825368461650912159414343600275043780515634765625 = (44183082043151431331348831285471294290426099057984678509377051040870443102074363890873853975317864249 : Int) * 2787089355232426386385242745239049303187157850219779288239112051532938779801825368461650912159414343600275043780515634765625 := rfl
  have hBridge19 : (q11EdgeS004G014082P00LogP4 * (q11EdgeS004G014082P00LogY ^ 2)) = q11EdgeS004G014082P00LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G014082P00LogY ^ 2) 4 q11EdgeS004G014082P00LogP4 q11EdgeS004G014082P00LogP5 q11EdgeS004G014082P00LogP4_exact hBridge19
theorem q11EdgeS004G014082P00LogP6_exact : (q11EdgeS004G014082P00LogY ^ 2) ^ (6 : Nat) = q11EdgeS004G014082P00LogP6 := by
  have hBridge1 : q11EdgeS004G014082P00LogP6 = N3.frac (5947126943710635060807199772229340654323006225209800062197153341102604799695242643960618731448818559749927023020192680401) (13620124301940699967501104011838233463706045651652164152684923136257390853550591616003476579091673213704859904862289782917319228617635090468994140625) := rfl
  have hBridge2 : q11EdgeS004G014082P00LogP5 = N3.frac (44183082043151431331348831285471294290426099057984678509377051040870443102074363890873853975317864249) (2787089355232426386385242745239049303187157850219779288239112051532938779801825368461650912159414343600275043780515634765625) := rfl
  have hBridge3 : q11EdgeS004G014082P00LogY = N3.frac (11601806043) (2210625061595) := rfl
  have hInt4 : (2210625061595 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2210625061595 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4886863162951897543944025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (11601806043 : Int) * (11601806043 : Int) * (4886863162951897543944025 : Int) = (134601903459391317849 : Int) * 2210625061595 * 2210625061595 := rfl
  have hBridge8 : (q11EdgeS004G014082P00LogY * q11EdgeS004G014082P00LogY) = N3.frac (134601903459391317849) (4886863162951897543944025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G014082P00LogY ^ 2) = (q11EdgeS004G014082P00LogY * q11EdgeS004G014082P00LogY) := pow_two q11EdgeS004G014082P00LogY
  have hBridge10 : (q11EdgeS004G014082P00LogY ^ 2) = N3.frac (134601903459391317849) (4886863162951897543944025) := hBridge9.trans hBridge8
  have hInt11 : (2787089355232426386385242745239049303187157850219779288239112051532938779801825368461650912159414343600275043780515634765625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4886863162951897543944025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (13620124301940699967501104011838233463706045651652164152684923136257390853550591616003476579091673213704859904862289782917319228617635090468994140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (44183082043151431331348831285471294290426099057984678509377051040870443102074363890873853975317864249 : Int) * (134601903459391317849 : Int) * (13620124301940699967501104011838233463706045651652164152684923136257390853550591616003476579091673213704859904862289782917319228617635090468994140625 : Int) = (5947126943710635060807199772229340654323006225209800062197153341102604799695242643960618731448818559749927023020192680401 : Int) * 2787089355232426386385242745239049303187157850219779288239112051532938779801825368461650912159414343600275043780515634765625 * 4886863162951897543944025 := rfl
  have hBridge15 : (q11EdgeS004G014082P00LogP5 * (q11EdgeS004G014082P00LogY ^ 2)) = N3.frac (5947126943710635060807199772229340654323006225209800062197153341102604799695242643960618731448818559749927023020192680401) (13620124301940699967501104011838233463706045651652164152684923136257390853550591616003476579091673213704859904862289782917319228617635090468994140625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (13620124301940699967501104011838233463706045651652164152684923136257390853550591616003476579091673213704859904862289782917319228617635090468994140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (13620124301940699967501104011838233463706045651652164152684923136257390853550591616003476579091673213704859904862289782917319228617635090468994140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (5947126943710635060807199772229340654323006225209800062197153341102604799695242643960618731448818559749927023020192680401 : Int) * 13620124301940699967501104011838233463706045651652164152684923136257390853550591616003476579091673213704859904862289782917319228617635090468994140625 = (5947126943710635060807199772229340654323006225209800062197153341102604799695242643960618731448818559749927023020192680401 : Int) * 13620124301940699967501104011838233463706045651652164152684923136257390853550591616003476579091673213704859904862289782917319228617635090468994140625 := rfl
  have hBridge19 : (q11EdgeS004G014082P00LogP5 * (q11EdgeS004G014082P00LogY ^ 2)) = q11EdgeS004G014082P00LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G014082P00LogY ^ 2) 5 q11EdgeS004G014082P00LogP5 q11EdgeS004G014082P00LogP6 q11EdgeS004G014082P00LogP5_exact hBridge19
def q11EdgeS004G014082P00LogPositive : QI := ⟨((767893896479 : Rat) / 549755813888), ((23996684265 : Rat) / 17179869184)⟩
theorem q11EdgeS004G014082P00LogPositive_exact : logPos q11EdgeS004G014082P00LogArgument q11EdgeS004G014082P00LogK = q11EdgeS004G014082P00LogPositive := by
  refine q11LogPos082_exact q11EdgeS004G014082P00LogArgument q11EdgeS004G014082P00LogK q11EdgeS004G014082P00LogDown q11EdgeS004G014082P00LogUp q11EdgeS004G014082P00LogY q11EdgeS004G014082P00LogH0 q11EdgeS004G014082P00LogP6 q11EdgeS004G014082P00LogPositive
    q11EdgeS004G014082P00LogDown_exact q11EdgeS004G014082P00LogUp_exact q11EdgeS004G014082P00LogY_exact q11EdgeS004G014082P00LogH0_exact q11EdgeS004G014082P00LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G014082P00LogDown = N3.frac (1111113433819) (1099511627776) := rfl
  have hBridge5 : q11EdgeS004G014082P00LogUp = N3.frac (277778358455) (274877906944) := rfl
  have hBridge6 : q11EdgeS004G014082P00LogY = N3.frac (11601806043) (2210625061595) := rfl
  have hBridge7 : q11EdgeS004G014082P00LogH0 = N3.frac (214607850726421128842919880631094388172315864473235961449390661833968363752870022041809326220844386645802639863239923934203068) (214605880352896831751663691383406796345411154466923005194411627968036286044740553371547120236274904457221178371099703876953125) := rfl
  have hBridge8 : q11EdgeS004G014082P00LogP6 = N3.frac (5947126943710635060807199772229340654323006225209800062197153341102604799695242643960618731448818559749927023020192680401) (13620124301940699967501104011838233463706045651652164152684923136257390853550591616003476579091673213704859904862289782917319228617635090468994140625) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt11 : (0 : Int) * 1099511627776 < (1111113433819 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1111113433818 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS004G014082P00LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt14 : 0 < (2210625061595 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2210625061594 rfl
  have hInt15 : (0 : Int) * 2210625061595 ≤ (11601806043 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 11601806043 rfl
  have hBridge16 : (0 : Rat) ≤ q11EdgeS004G014082P00LogY := by simpa only [hBridge1, hBridge6] using N3.le hInt13 hInt14 hInt15
  have hInt17 : (2210625061595 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (214605880352896831751663691383406796345411154466923005194411627968036286044740553371547120236274904457221178371099703876953125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (474413137473771759027701899508168719932016154239041727748018710026624439528849624722770737592760081619097307479150764650875762254052734375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11601806043 : Int) * (214607850726421128842919880631094388172315864473235961449390661833968363752870022041809326220844386645802639863239923934203068 : Int) * (474413137473771759027701899508168719932016154239041727748018710026624439528849624722770737592760081619097307479150764650875762254052734375 : Int) = (2489838659433034592372669468870669526400961921750357989308455619133103625258869580318206639602750757549901567750689643058697488711539924 : Int) * 2210625061595 * 214605880352896831751663691383406796345411154466923005194411627968036286044740553371547120236274904457221178371099703876953125 := rfl
  have hBridge21 : (q11EdgeS004G014082P00LogY * q11EdgeS004G014082P00LogH0) = N3.frac (2489838659433034592372669468870669526400961921750357989308455619133103625258869580318206639602750757549901567750689643058697488711539924) (474413137473771759027701899508168719932016154239041727748018710026624439528849624722770737592760081619097307479150764650875762254052734375) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (474413137473771759027701899508168719932016154239041727748018710026624439528849624722770737592760081619097307479150764650875762254052734375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (474413137473771759027701899508168719932016154239041727748018710026624439528849624722770737592760081619097307479150764650875762254052734375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2 : Int) * (2489838659433034592372669468870669526400961921750357989308455619133103625258869580318206639602750757549901567750689643058697488711539924 : Int) * (474413137473771759027701899508168719932016154239041727748018710026624439528849624722770737592760081619097307479150764650875762254052734375 : Int) = (4979677318866069184745338937741339052801923843500715978616911238266207250517739160636413279205501515099803135501379286117394977423079848 : Int) * 1 * 474413137473771759027701899508168719932016154239041727748018710026624439528849624722770737592760081619097307479150764650875762254052734375 := rfl
  have hBridge26 : ((2 : Rat) * (q11EdgeS004G014082P00LogY * q11EdgeS004G014082P00LogH0)) = N3.frac (4979677318866069184745338937741339052801923843500715978616911238266207250517739160636413279205501515099803135501379286117394977423079848) (474413137473771759027701899508168719932016154239041727748018710026624439528849624722770737592760081619097307479150764650875762254052734375) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge21).trans (N3.mul hInt22 hInt23 hInt24 hInt25)
  have hInt27 : (2210625061595 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (13620124301940699967501104011838233463706045651652164152684923136257390853550591616003476579091673213704859904862289782917319228617635090468994140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (30108988123909216243694542554400396459881167365657447293544159192716835233404266215576376000388669987197917525337045191354337998555137458571253569556834716796875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11601806043 : Int) * (5947126943710635060807199772229340654323006225209800062197153341102604799695242643960618731448818559749927023020192680401 : Int) * (30108988123909216243694542554400396459881167365657447293544159192716835233404266215576376000388669987197917525337045191354337998555137458571253569556834716796875 : Int) = (68997413314030166691840642775358587985230227697565677304420709490201840648145070665053603852541897311717259904484671550500689463243 : Int) * 2210625061595 * 13620124301940699967501104011838233463706045651652164152684923136257390853550591616003476579091673213704859904862289782917319228617635090468994140625 := rfl
  have hBridge31 : (q11EdgeS004G014082P00LogY * q11EdgeS004G014082P00LogP6) = N3.frac (68997413314030166691840642775358587985230227697565677304420709490201840648145070665053603852541897311717259904484671550500689463243) (30108988123909216243694542554400396459881167365657447293544159192716835233404266215576376000388669987197917525337045191354337998555137458571253569556834716796875) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge8).trans (N3.mul hInt27 hInt28 hInt29 hInt30)
  have hInt32 : (2210625061595 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2210625061595 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (4886863162951897543944025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (11601806043 : Int) * (11601806043 : Int) * (4886863162951897543944025 : Int) = (134601903459391317849 : Int) * 2210625061595 * 2210625061595 := rfl
  have hBridge36 : (q11EdgeS004G014082P00LogY * q11EdgeS004G014082P00LogY) = N3.frac (134601903459391317849) (4886863162951897543944025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt32 hInt33 hInt34 hInt35)
  have hBridge37 : (q11EdgeS004G014082P00LogY ^ 2) = (q11EdgeS004G014082P00LogY * q11EdgeS004G014082P00LogY) := pow_two q11EdgeS004G014082P00LogY
  have hBridge38 : (q11EdgeS004G014082P00LogY ^ 2) = N3.frac (134601903459391317849) (4886863162951897543944025) := hBridge37.trans hBridge36
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (4886863162951897543944025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (4886863162951897543944025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((1 : Int) * 4886863162951897543944025 - (134601903459391317849 : Int) * 1) * (4886863162951897543944025 : Int) = (4886728561048438152626176 : Int) * 1 * 4886863162951897543944025 := rfl
  have hBridge43 : ((1 : Rat) - (q11EdgeS004G014082P00LogY ^ 2)) = N3.frac (4886728561048438152626176) (4886863162951897543944025) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge38).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (30108988123909216243694542554400396459881167365657447293544159192716835233404266215576376000388669987197917525337045191354337998555137458571253569556834716796875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (4886863162951897543944025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (30108158813372461548009065399589449848033623189057739178891760212847663116307841130199224441603357754906621452109705610322201275930718069891732917452800000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (4886728561048438152626176 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (68997413314030166691840642775358587985230227697565677304420709490201840648145070665053603852541897311717259904484671550500689463243 : Int) * 4886863162951897543944025 * (30108158813372461548009065399589449848033623189057739178891760212847663116307841130199224441603357754906621452109705610322201275930718069891732917452800000000000 : Int) = (68997413314030166691840642775358587985230227697565677304420709490201840648145070665053603852541897311717259904484671550500689463243 : Int) * 30108988123909216243694542554400396459881167365657447293544159192716835233404266215576376000388669987197917525337045191354337998555137458571253569556834716796875 * (4886728561048438152626176 : Int) := rfl
  have hBridge49 : ((q11EdgeS004G014082P00LogY * q11EdgeS004G014082P00LogP6) / ((1 : Rat) - (q11EdgeS004G014082P00LogY ^ 2))) = N3.frac (68997413314030166691840642775358587985230227697565677304420709490201840648145070665053603852541897311717259904484671550500689463243) (30108158813372461548009065399589449848033623189057739178891760212847663116307841130199224441603357754906621452109705610322201275930718069891732917452800000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge31 hBridge43).trans (N3.div hInt44 hInt47 hInt45 hInt46 hInt48)
  have hInt50 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (30108158813372461548009065399589449848033623189057739178891760212847663116307841130199224441603357754906621452109705610322201275930718069891732917452800000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (15054079406686230774004532699794724924016811594528869589445880106423831558153920565099612220801678877453310726054852805161100637965359034945866458726400000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (2 : Int) * (68997413314030166691840642775358587985230227697565677304420709490201840648145070665053603852541897311717259904484671550500689463243 : Int) * (15054079406686230774004532699794724924016811594528869589445880106423831558153920565099612220801678877453310726054852805161100637965359034945866458726400000000000 : Int) = (68997413314030166691840642775358587985230227697565677304420709490201840648145070665053603852541897311717259904484671550500689463243 : Int) * 1 * 30108158813372461548009065399589449848033623189057739178891760212847663116307841130199224441603357754906621452109705610322201275930718069891732917452800000000000 := rfl
  have hBridge54 : ((2 : Rat) * ((q11EdgeS004G014082P00LogY * q11EdgeS004G014082P00LogP6) / ((1 : Rat) - (q11EdgeS004G014082P00LogY ^ 2)))) = N3.frac (68997413314030166691840642775358587985230227697565677304420709490201840648145070665053603852541897311717259904484671550500689463243) (15054079406686230774004532699794724924016811594528869589445880106423831558153920565099612220801678877453310726054852805161100637965359034945866458726400000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge49).trans (N3.mul hInt50 hInt51 hInt52 hInt53)
  have hInt55 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge56 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt55
  have hBridge57 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge58 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge60 : (q11EdgeS004G014082P00LogK : Rat) = (2 : Rat) := by simp only [q11EdgeS004G014082P00LogK, Int.cast_ofNat]
  have hBridge61 : (q11EdgeS004G014082P00LogK : Rat) = N3.frac (2) (1) := hBridge60.trans hBridge59
  have hInt62 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : (0 : Int) * 1 ≤ (2 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hBridge65 : (0 : Rat) ≤ (q11EdgeS004G014082P00LogK : Rat) := by simpa only [hBridge1, hBridge61] using N3.le hInt62 hInt63 hInt64
  have hInt66 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt67 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : ((277778358455 : Int) * 1099511627776 - (1111113433819 : Int) * 274877906944) * (1099511627776 : Int) = (1 : Int) * 274877906944 * 1099511627776 := rfl
  have hBridge70 : (q11EdgeS004G014082P00LogUp - q11EdgeS004G014082P00LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt66 hInt67 hInt68 hInt69)
  have hInt71 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1111113433819 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (1111113433819 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (1 : Int) * 1099511627776 * (1111113433819 : Int) = (1 : Int) * 1099511627776 * (1111113433819 : Int) := rfl
  have hBridge76 : ((q11EdgeS004G014082P00LogUp - q11EdgeS004G014082P00LogDown) / q11EdgeS004G014082P00LogDown) = N3.frac (1) (1111113433819) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge70 hBridge4).trans (N3.div hInt71 hInt74 hInt72 hInt73 hInt75)
  have hInt77 : (474413137473771759027701899508168719932016154239041727748018710026624439528849624722770737592760081619097307479150764650875762254052734375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt78 : (15054079406686230774004532699794724924016811594528869589445880106423831558153920565099612220801678877453310726054852805161100637965359034945866458726400000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (1159164114314839769598349017884193819149294492778722958387332768194635029977851883512670141001729273563904925906223665997404749123332645690831717321932800000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : ((4979677318866069184745338937741339052801923843500715978616911238266207250517739160636413279205501515099803135501379286117394977423079848 : Int) * 15054079406686230774004532699794724924016811594528869589445880106423831558153920565099612220801678877453310726054852805161100637965359034945866458726400000000000 - (68997413314030166691840642775358587985230227697565677304420709490201840648145070665053603852541897311717259904484671550500689463243 : Int) * 474413137473771759027701899508168719932016154239041727748018710026624439528849624722770737592760081619097307479150764650875762254052734375) * (1159164114314839769598349017884193819149294492778722958387332768194635029977851883512670141001729273563904925906223665997404749123332645690831717321932800000000000 : Int) = (12167165689453965394448687419845945637968066761820330172501156116610437525890636731672999683030781511078140554229053447619419691666586996069400468295664582780913 : Int) * 474413137473771759027701899508168719932016154239041727748018710026624439528849624722770737592760081619097307479150764650875762254052734375 * 15054079406686230774004532699794724924016811594528869589445880106423831558153920565099612220801678877453310726054852805161100637965359034945866458726400000000000 := rfl
  have hBridge81 : (((2 : Rat) * (q11EdgeS004G014082P00LogY * q11EdgeS004G014082P00LogH0)) - ((2 : Rat) * ((q11EdgeS004G014082P00LogY * q11EdgeS004G014082P00LogP6) / ((1 : Rat) - (q11EdgeS004G014082P00LogY ^ 2))))) = N3.frac (12167165689453965394448687419845945637968066761820330172501156116610437525890636731672999683030781511078140554229053447619419691666586996069400468295664582780913) (1159164114314839769598349017884193819149294492778722958387332768194635029977851883512670141001729273563904925906223665997404749123332645690831717321932800000000000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge26 hBridge54).trans (N3.sub hInt77 hInt78 hInt79 hInt80)
  have hInt82 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt83 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (2 : Int) * (693147180559945309417 : Int) * (500000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge86 : ((q11EdgeS004G014082P00LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge57).trans (N3.mul hInt82 hInt83 hInt84 hInt85)
  have hInt87 : (1159164114314839769598349017884193819149294492778722958387332768194635029977851883512670141001729273563904925906223665997404749123332645690831717321932800000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (11319962053855857124983877127775330265129829031042216390501296564400732714627459799928419345720012437147509042052965488255905753157545368074528489472000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : ((12167165689453965394448687419845945637968066761820330172501156116610437525890636731672999683030781511078140554229053447619419691666586996069400468295664582780913 : Int) * 500000000000000000000 + (693147180559945309417 : Int) * 1159164114314839769598349017884193819149294492778722958387332768194635029977851883512670141001729273563904925906223665997404749123332645690831717321932800000000000) * (11319962053855857124983877127775330265129829031042216390501296564400732714627459799928419345720012437147509042052965488255905753157545368074528489472000000000000000000000 : Int) = (15811619540787584175806160387786054995454501655803964690818822912154821155105407465247414959327436226423410856932222408564522828168040102098117475311966844468781187431273 : Int) * 1159164114314839769598349017884193819149294492778722958387332768194635029977851883512670141001729273563904925906223665997404749123332645690831717321932800000000000 * 500000000000000000000 := rfl
  have hBridge91 : ((((2 : Rat) * (q11EdgeS004G014082P00LogY * q11EdgeS004G014082P00LogH0)) - ((2 : Rat) * ((q11EdgeS004G014082P00LogY * q11EdgeS004G014082P00LogP6) / ((1 : Rat) - (q11EdgeS004G014082P00LogY ^ 2))))) + ((q11EdgeS004G014082P00LogK : Rat) * L2.lo)) = N3.frac (15811619540787584175806160387786054995454501655803964690818822912154821155105407465247414959327436226423410856932222408564522828168040102098117475311966844468781187431273) (11319962053855857124983877127775330265129829031042216390501296564400732714627459799928419345720012437147509042052965488255905753157545368074528489472000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge81 hBridge86).trans (N3.add hInt87 hInt88 hInt89 hInt90)
  have hInt92 : (474413137473771759027701899508168719932016154239041727748018710026624439528849624722770737592760081619097307479150764650875762254052734375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (15054079406686230774004532699794724924016811594528869589445880106423831558153920565099612220801678877453310726054852805161100637965359034945866458726400000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (231832822862967953919669803576838763829858898555744591677466553638927005995570376702534028200345854712780985181244733199480949824666529138166343464386560000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : ((4979677318866069184745338937741339052801923843500715978616911238266207250517739160636413279205501515099803135501379286117394977423079848 : Int) * 15054079406686230774004532699794724924016811594528869589445880106423831558153920565099612220801678877453310726054852805161100637965359034945866458726400000000000 + (68997413314030166691840642775358587985230227697565677304420709490201840648145070665053603852541897311717259904484671550500689463243 : Int) * 474413137473771759027701899508168719932016154239041727748018710026624439528849624722770737592760081619097307479150764650875762254052734375) * (231832822862967953919669803576838763829858898555744591677466553638927005995570376702534028200345854712780985181244733199480949824666529138166343464386560000000000 : Int) = (2433433137890793078889737486094309457665742486472757831981275733267178518263150207310757788904372994178496287329461688182174375534209004272007977414554152024067 : Int) * 474413137473771759027701899508168719932016154239041727748018710026624439528849624722770737592760081619097307479150764650875762254052734375 * 15054079406686230774004532699794724924016811594528869589445880106423831558153920565099612220801678877453310726054852805161100637965359034945866458726400000000000 := rfl
  have hBridge96 : (((2 : Rat) * (q11EdgeS004G014082P00LogY * q11EdgeS004G014082P00LogH0)) + ((2 : Rat) * ((q11EdgeS004G014082P00LogY * q11EdgeS004G014082P00LogP6) / ((1 : Rat) - (q11EdgeS004G014082P00LogY ^ 2))))) = N3.frac (2433433137890793078889737486094309457665742486472757831981275733267178518263150207310757788904372994178496287329461688182174375534209004272007977414554152024067) (231832822862967953919669803576838763829858898555744591677466553638927005995570376702534028200345854712780985181244733199480949824666529138166343464386560000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge26 hBridge54).trans (N3.add hInt92 hInt93 hInt94 hInt95)
  have hInt97 : (231832822862967953919669803576838763829858898555744591677466553638927005995570376702534028200345854712780985181244733199480949824666529138166343464386560000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1111113433819 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (231832822862967953919669803576838763829858898555744591677466553638927005995570376702534028200345854712780985181244733199480949824666529138166343464386560000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : ((2433433137890793078889737486094309457665742486472757831981275733267178518263150207310757788904372994178496287329461688182174375534209004272007977414554152024067 : Int) * 1111113433819 + (1 : Int) * 231832822862967953919669803576838763829858898555744591677466553638927005995570376702534028200345854712780985181244733199480949824666529138166343464386560000000000) * (231832822862967953919669803576838763829858898555744591677466553638927005995570376702534028200345854712780985181244733199480949824666529138166343464386560000000000 : Int) = (2433433138099442183298579906604248393107627991697276767103234234341823109711261235232753440661037148747886604582921007443830310103568800151967297744794152024067 : Int) * 231832822862967953919669803576838763829858898555744591677466553638927005995570376702534028200345854712780985181244733199480949824666529138166343464386560000000000 * 1111113433819 := rfl
  have hBridge101 : ((((2 : Rat) * (q11EdgeS004G014082P00LogY * q11EdgeS004G014082P00LogH0)) + ((2 : Rat) * ((q11EdgeS004G014082P00LogY * q11EdgeS004G014082P00LogP6) / ((1 : Rat) - (q11EdgeS004G014082P00LogY ^ 2))))) + ((q11EdgeS004G014082P00LogUp - q11EdgeS004G014082P00LogDown) / q11EdgeS004G014082P00LogDown)) = N3.frac (2433433138099442183298579906604248393107627991697276767103234234341823109711261235232753440661037148747886604582921007443830310103568800151967297744794152024067) (231832822862967953919669803576838763829858898555744591677466553638927005995570376702534028200345854712780985181244733199480949824666529138166343464386560000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge96 hBridge76).trans (N3.add hInt97 hInt98 hInt99 hInt100)
  have hInt102 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (2 : Int) * (693147180559945309418 : Int) * (250000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge106 : ((q11EdgeS004G014082P00LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (250000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge58).trans (N3.mul hInt102 hInt103 hInt104 hInt105)
  have hInt107 : (231832822862967953919669803576838763829858898555744591677466553638927005995570376702534028200345854712780985181244733199480949824666529138166343464386560000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (11319962053855857124983877127775330265129829031042216390501296564400732714627459799928419345720012437147509042052965488255905753157545368074528489472000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : ((2433433138099442183298579906604248393107627991697276767103234234341823109711261235232753440661037148747886604582921007443830310103568800151967297744794152024067 : Int) * 250000000000000000000 + (346573590279972654709 : Int) * 231832822862967953919669803576838763829858898555744591677466553638927005995570376702534028200345854712780985181244733199480949824666529138166343464386560000000000) * (11319962053855857124983877127775330265129829031042216390501296564400732714627459799928419345720012437147509042052965488255905753157545368074528489472000000000000000000000 : Int) = (15811619540797772120380013320811494212903395906120707281651963576614353615451504486545071576321870874857850629888169773181002727686240339761059326080277112718010537378967 : Int) * 231832822862967953919669803576838763829858898555744591677466553638927005995570376702534028200345854712780985181244733199480949824666529138166343464386560000000000 * 250000000000000000000 := rfl
  have hBridge111 : (((((2 : Rat) * (q11EdgeS004G014082P00LogY * q11EdgeS004G014082P00LogH0)) + ((2 : Rat) * ((q11EdgeS004G014082P00LogY * q11EdgeS004G014082P00LogP6) / ((1 : Rat) - (q11EdgeS004G014082P00LogY ^ 2))))) + ((q11EdgeS004G014082P00LogUp - q11EdgeS004G014082P00LogDown) / q11EdgeS004G014082P00LogDown)) + ((q11EdgeS004G014082P00LogK : Rat) * L2.hi)) = N3.frac (15811619540797772120380013320811494212903395906120707281651963576614353615451504486545071576321870874857850629888169773181002727686240339761059326080277112718010537378967) (11319962053855857124983877127775330265129829031042216390501296564400732714627459799928419345720012437147509042052965488255905753157545368074528489472000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge101 hBridge106).trans (N3.add hInt107 hInt108 hInt109 hInt110)
  have hInt112 : 0 < (11319962053855857124983877127775330265129829031042216390501296564400732714627459799928419345720012437147509042052965488255905753157545368074528489472000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt113 : (1535787792958 : Int) * 11319962053855857124983877127775330265129829031042216390501296564400732714627459799928419345720012437147509042052965488255905753157545368074528489472000000000000000000000 ≤ (15811619540787584175806160387786054995454501655803964690818822912154821155105407465247414959327436226423410856932222408564522828168040102098117475311966844468781187431273 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6570754350882949623246088522354281603703314263993216565202856300332605659991979161393955232551769117706237598561452972671576217610515242835739835835825407325128357838848 rfl
  have hInt114 : (15811619540787584175806160387786054995454501655803964690818822912154821155105407465247414959327436226423410856932222408564522828168040102098117475311966844468781187431273 : Int) * 1099511627776 < ((1535787792958 : Int)+1) * 11319962053855857124983877127775330265129829031042216390501296564400732714627459799928419345720012437147509042052965488255905753157545368074528489472000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4749207702972907501737788605421048661426514767048999825298440264068127054635480638534464113168243319441271443491512515584329535547030125238788653636174592674871642161151 rfl
  have hBridge115 : (rdn ((((2 : Rat) * (q11EdgeS004G014082P00LogY * q11EdgeS004G014082P00LogH0)) - ((2 : Rat) * ((q11EdgeS004G014082P00LogY * q11EdgeS004G014082P00LogP6) / ((1 : Rat) - (q11EdgeS004G014082P00LogY ^ 2))))) + ((q11EdgeS004G014082P00LogK : Rat) * L2.lo))) = N3.frac (1535787792958) 1099511627776 := root129_rdn_cert (1535787792958 : Int) hInt112 hBridge91 hInt113 hInt114
  have hInt116 : 0 < (11319962053855857124983877127775330265129829031042216390501296564400732714627459799928419345720012437147509042052965488255905753157545368074528489472000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt117 : ((1535787792960 : Int)-1) * 11319962053855857124983877127775330265129829031042216390501296564400732714627459799928419345720012437147509042052965488255905753157545368074528489472000000000000000000000 < (15811619540797772120380013320811494212903395906120707281651963576614353615451504486545071576321870874857850629888169773181002727686240339761059326080277112718010537378967 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6452555819115797537094793789160290595622334865885028160980326490979181160775886127313760919836921461988278566151687758856931915144226245860110626089197625868498755387391 rfl
  have hInt118 : (15811619540797772120380013320811494212903395906120707281651963576614353615451504486545071576321870874857850629888169773181002727686240339761059326080277112718010537378967 : Int) * 1099511627776 ≤ (1535787792960 : Int) * 11319962053855857124983877127775330265129829031042216390501296564400732714627459799928419345720012437147509042052965488255905753157545368074528489472000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4867406234740059587889083338615039669507494165157188229520970073421551553851573672614658425883090975159230475901277729398973838013319122214417863382802374131501244612608 rfl
  have hBridge119 : (rup (((((2 : Rat) * (q11EdgeS004G014082P00LogY * q11EdgeS004G014082P00LogH0)) + ((2 : Rat) * ((q11EdgeS004G014082P00LogY * q11EdgeS004G014082P00LogP6) / ((1 : Rat) - (q11EdgeS004G014082P00LogY ^ 2))))) + ((q11EdgeS004G014082P00LogUp - q11EdgeS004G014082P00LogDown) / q11EdgeS004G014082P00LogDown)) + ((q11EdgeS004G014082P00LogK : Rat) * L2.hi))) = N3.frac (1535787792960) 1099511627776 := root129_rup_cert (1535787792960 : Int) hInt116 hBridge111 hInt117 hInt118
  have hBridge120 : q11EdgeS004G014082P00LogPositive.lo = N3.frac (767893896479) (549755813888) := rfl
  have hBridge121 : q11EdgeS004G014082P00LogPositive.hi = N3.frac (23996684265) (17179869184) := rfl
  have hInt122 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt123 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (1535787792958 : Int) * 549755813888 = (767893896479 : Int) * 1099511627776 := rfl
  have hBridge125 : (rdn ((((2 : Rat) * (q11EdgeS004G014082P00LogY * q11EdgeS004G014082P00LogH0)) - ((2 : Rat) * ((q11EdgeS004G014082P00LogY * q11EdgeS004G014082P00LogP6) / ((1 : Rat) - (q11EdgeS004G014082P00LogY ^ 2))))) + ((q11EdgeS004G014082P00LogK : Rat) * L2.lo))) = q11EdgeS004G014082P00LogPositive.lo := by simpa only [hBridge115, hBridge120] using N3.eq hInt122 hInt123 hInt124
  have hInt126 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt127 : (17179869184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (1535787792960 : Int) * 17179869184 = (23996684265 : Int) * 1099511627776 := rfl
  have hBridge129 : (rup (((((2 : Rat) * (q11EdgeS004G014082P00LogY * q11EdgeS004G014082P00LogH0)) + ((2 : Rat) * ((q11EdgeS004G014082P00LogY * q11EdgeS004G014082P00LogP6) / ((1 : Rat) - (q11EdgeS004G014082P00LogY ^ 2))))) + ((q11EdgeS004G014082P00LogUp - q11EdgeS004G014082P00LogDown) / q11EdgeS004G014082P00LogDown)) + ((q11EdgeS004G014082P00LogK : Rat) * L2.hi))) = q11EdgeS004G014082P00LogPositive.hi := by simpa only [hBridge119, hBridge121] using N3.eq hInt126 hInt127 hInt128
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge65, abs_of_nonneg hBridge16]
  exact ⟨hBridge125, hBridge129⟩
def q11EdgeS004G014082P00LogValue : QI := ⟨((767893896479 : Rat) / 549755813888), ((23996684265 : Rat) / 17179869184)⟩
theorem q11EdgeS004G014082P00LogValue_exact : logI q11EdgeS004G014082P00LogArgument = q11EdgeS004G014082P00LogValue := by
  refine q11LogI082_exact q11EdgeS004G014082P00LogArgument q11EdgeS004G014082P00LogK q11EdgeS004G014082P00LogPositive q11EdgeS004G014082P00LogValue q11EdgeS004G014082P00LogK_exact q11EdgeS004G014082P00LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G014082P00LogArgument = N3.frac (126928138505689704874133742228872207638995681) (31400701299075361992158195195706792025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (31400701299075361992158195195706792025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 31400701299075361992158195195706792024999999 rfl
  have hInt7 : (0 : Int) * 31400701299075361992158195195706792025000000 < (126928138505689704874133742228872207638995681 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 126928138505689704874133742228872207638995680 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS004G014082P00LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS004G014082P00LogPositive.lo = N3.frac (767893896479) (549755813888) := rfl
  have hBridge10 : q11EdgeS004G014082P00LogPositive.hi = N3.frac (23996684265) (17179869184) := rfl
  have hBridge11 : q11EdgeS004G014082P00LogValue.lo = N3.frac (767893896479) (549755813888) := rfl
  have hBridge12 : q11EdgeS004G014082P00LogValue.hi = N3.frac (23996684265) (17179869184) := rfl
  have hInt13 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (767893896479 : Int) * 549755813888 = (767893896479 : Int) * 549755813888 := rfl
  have hBridge16 : q11EdgeS004G014082P00LogPositive.lo = q11EdgeS004G014082P00LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (17179869184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (17179869184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (23996684265 : Int) * 17179869184 = (23996684265 : Int) * 17179869184 := rfl
  have hBridge20 : q11EdgeS004G014082P00LogPositive.hi = q11EdgeS004G014082P00LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS004G014082P00AtanMagnitude : Rat := ((3513475375649889678597 : Rat) / 1326128683550000000000)
def q11EdgeS004G014082P00AtanReduced : Rat := ((1326128683550000000000 : Rat) / 3513475375649889678597)
def q11EdgeS004G014082P00AtanRatio : Rat := ((-861218008549889678597 : Rat) / 8353079434849779357194)
def q11EdgeS004G014082P00AtanDown : Rat := ((-56680845779 : Rat) / 549755813888)
def q11EdgeS004G014082P00AtanUp : Rat := ((-113361691557 : Rat) / 1099511627776)
def q11EdgeS004G014082P00AtanIndex : Nat := 2
theorem q11EdgeS004G014082P00AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS004G014082P00AtanArgument = q11EdgeS004G014082P00AtanMagnitude := by
  have hBridge1 : q11EdgeS004G014082P00AtanArgument = N3.frac (3513475375649889678597) (1326128683550000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (1326128683550000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1326128683549999999999 rfl
  have hInt5 : (0 : Int) * 1326128683550000000000 ≤ (3513475375649889678597 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3513475375649889678597 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS004G014082P00AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS004G014082P00AtanMagnitude = N3.frac (3513475375649889678597) (1326128683550000000000) := rfl
  have hInt8 : (1326128683550000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (1326128683550000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (3513475375649889678597 : Int) * 1326128683550000000000 = (3513475375649889678597 : Int) * 1326128683550000000000 := rfl
  have hBridge11 : q11EdgeS004G014082P00AtanArgument = q11EdgeS004G014082P00AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS004G014082P00AtanReduced_exact : q11AtanPArg082 q11EdgeS004G014082P00AtanMagnitude = q11EdgeS004G014082P00AtanReduced := by
  have hBridge1 : q11EdgeS004G014082P00AtanMagnitude = N3.frac (3513475375649889678597) (1326128683550000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (1326128683550000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1326128683549999999999 rfl
  have hInt5 : (1 : Int) * 1326128683550000000000 < (3513475375649889678597 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2187346692099889678596 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS004G014082P00AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1326128683550000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (3513475375649889678597 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (3513475375649889678597 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 1326128683550000000000 * (3513475375649889678597 : Int) = (1326128683550000000000 : Int) * 1 * (3513475375649889678597 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS004G014082P00AtanMagnitude) = N3.frac (1326128683550000000000) (3513475375649889678597) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS004G014082P00AtanReduced = N3.frac (1326128683550000000000) (3513475375649889678597) := rfl
  have hInt14 : (3513475375649889678597 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3513475375649889678597 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1326128683550000000000 : Int) * 3513475375649889678597 = (1326128683550000000000 : Int) * 3513475375649889678597 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS004G014082P00AtanMagnitude) = q11EdgeS004G014082P00AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS004G014082P00AtanIndex_exact : atIdx q11EdgeS004G014082P00AtanReduced = q11EdgeS004G014082P00AtanIndex := by
  have hBridge1 : q11EdgeS004G014082P00AtanReduced = N3.frac (1326128683550000000000) (3513475375649889678597) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt11 : 0 < (3513475375649889678597 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3513475375649889678596 rfl
  have hInt12 : (1 : Int) * 3513475375649889678597 ≤ (1326128683550000000000 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 7095554092750110321403 rfl
  have hBridge13 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS004G014082P00AtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt10 hInt11 hInt12
  have hBridge14 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge15 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3 : Int) * 1 * (8 : Int) = (3 : Int) * 1 * (8 : Int) := rfl
  have hBridge21 : ((3 : Rat) / (8 : Rat)) = N3.frac (3) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge14 hBridge15).trans (N3.div hInt16 hInt19 hInt17 hInt18 hInt20)
  have hInt22 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt23 : 0 < (3513475375649889678597 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3513475375649889678596 rfl
  have hInt24 : (3 : Int) * 3513475375649889678597 ≤ (1326128683550000000000 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 68603341450330964209 rfl
  have hBridge25 : ((3 : Rat) / (8 : Rat)) ≤ q11EdgeS004G014082P00AtanReduced := by simpa only [hBridge21, hBridge1] using N3.le hInt22 hInt23 hInt24
  have hBridge26 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hBridge27 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt28 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (5 : Int) * 1 * (8 : Int) = (5 : Int) * 1 * (8 : Int) := rfl
  have hBridge33 : ((5 : Rat) / (8 : Rat)) = N3.frac (5) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge26 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hInt34 : 0 < (3513475375649889678597 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3513475375649889678596 rfl
  have hInt35 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt36 : (1326128683550000000000 : Int) * 8 < (5 : Int) * 3513475375649889678597 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6958347409849448392984 rfl
  have hBridge37 : q11EdgeS004G014082P00AtanReduced < ((5 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge33] using N3.lt hInt34 hInt35 hInt36
  simp only [atIdx, if_neg (not_lt_of_ge hBridge13), if_neg (not_lt_of_ge hBridge25), if_pos hBridge37, q11EdgeS004G014082P00AtanIndex]
theorem q11EdgeS004G014082P00AtanRatio_exact : (q11EdgeS004G014082P00AtanReduced - (q11EdgeS004G014082P00AtanIndex : Rat) / 4) / (1 + q11EdgeS004G014082P00AtanReduced * ((q11EdgeS004G014082P00AtanIndex : Rat) / 4)) = q11EdgeS004G014082P00AtanRatio := by
  have hBridge1 : q11EdgeS004G014082P00AtanReduced = N3.frac (1326128683550000000000) (3513475375649889678597) := rfl
  have hBridge2 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge3 : (q11EdgeS004G014082P00AtanIndex : Rat) = (2 : Rat) := by simp only [q11EdgeS004G014082P00AtanIndex, Nat.cast_ofNat]
  have hBridge4 : (q11EdgeS004G014082P00AtanIndex : Rat) = N3.frac (2) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (2 : Int) * 1 * (2 : Int) = (1 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS004G014082P00AtanIndex : Rat) / (4 : Rat)) = N3.frac (1) (2) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (3513475375649889678597 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7026950751299779357194 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((1326128683550000000000 : Int) * 2 - (1 : Int) * 3513475375649889678597) * (7026950751299779357194 : Int) = (-861218008549889678597 : Int) * 3513475375649889678597 * 2 := rfl
  have hBridge16 : (q11EdgeS004G014082P00AtanReduced - ((q11EdgeS004G014082P00AtanIndex : Rat) / (4 : Rat))) = N3.frac (-861218008549889678597) (7026950751299779357194) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (3513475375649889678597 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3513475375649889678597 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1326128683550000000000 : Int) * (1 : Int) * (3513475375649889678597 : Int) = (663064341775000000000 : Int) * 3513475375649889678597 * 2 := rfl
  have hBridge22 : (q11EdgeS004G014082P00AtanReduced * ((q11EdgeS004G014082P00AtanIndex : Rat) / (4 : Rat))) = N3.frac (663064341775000000000) (3513475375649889678597) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (3513475375649889678597 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (3513475375649889678597 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 3513475375649889678597 + (663064341775000000000 : Int) * 1) * (3513475375649889678597 : Int) = (4176539717424889678597 : Int) * 1 * 3513475375649889678597 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS004G014082P00AtanReduced * ((q11EdgeS004G014082P00AtanIndex : Rat) / (4 : Rat)))) = N3.frac (4176539717424889678597) (3513475375649889678597) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (7026950751299779357194 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (3513475375649889678597 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (8353079434849779357194 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (4176539717424889678597 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (-861218008549889678597 : Int) * 3513475375649889678597 * (8353079434849779357194 : Int) = (-861218008549889678597 : Int) * 7026950751299779357194 * (4176539717424889678597 : Int) := rfl
  have hBridge33 : ((q11EdgeS004G014082P00AtanReduced - ((q11EdgeS004G014082P00AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS004G014082P00AtanReduced * ((q11EdgeS004G014082P00AtanIndex : Rat) / (4 : Rat))))) = N3.frac (-861218008549889678597) (8353079434849779357194) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS004G014082P00AtanRatio = N3.frac (-861218008549889678597) (8353079434849779357194) := rfl
  have hInt35 : (8353079434849779357194 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (8353079434849779357194 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (-861218008549889678597 : Int) * 8353079434849779357194 = (-861218008549889678597 : Int) * 8353079434849779357194 := rfl
  have hBridge38 : ((q11EdgeS004G014082P00AtanReduced - ((q11EdgeS004G014082P00AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS004G014082P00AtanReduced * ((q11EdgeS004G014082P00AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS004G014082P00AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS004G014082P00AtanDown_exact : rdn q11EdgeS004G014082P00AtanRatio = q11EdgeS004G014082P00AtanDown := by
  have hBridge1 : q11EdgeS004G014082P00AtanRatio = N3.frac (-861218008549889678597) (8353079434849779357194) := rfl
  have hInt2 : 0 < (8353079434849779357194 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (-113361691558 : Int) * 8353079434849779357194 ≤ (-861218008549889678597 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2219357735172798457980 rfl
  have hInt4 : (-861218008549889678597 : Int) * 1099511627776 < ((-113361691558 : Int)+1) * 8353079434849779357194 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6133721699676980899213 rfl
  have hBridge5 : (rdn q11EdgeS004G014082P00AtanRatio) = N3.frac (-113361691558) 1099511627776 := root129_rdn_cert (-113361691558 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS004G014082P00AtanDown = N3.frac (-56680845779) (549755813888) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (-113361691558 : Int) * 549755813888 = (-56680845779 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS004G014082P00AtanRatio) = q11EdgeS004G014082P00AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS004G014082P00AtanUp_exact : rup q11EdgeS004G014082P00AtanRatio = q11EdgeS004G014082P00AtanUp := by
  have hBridge1 : q11EdgeS004G014082P00AtanRatio = N3.frac (-861218008549889678597) (8353079434849779357194) := rfl
  have hInt2 : 0 < (8353079434849779357194 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((-113361691557 : Int)-1) * 8353079434849779357194 < (-861218008549889678597 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2219357735172798457979 rfl
  have hInt4 : (-861218008549889678597 : Int) * 1099511627776 ≤ (-113361691557 : Int) * 8353079434849779357194 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6133721699676980899214 rfl
  have hBridge5 : (rup q11EdgeS004G014082P00AtanRatio) = N3.frac (-113361691557) 1099511627776 := root129_rup_cert (-113361691557 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS004G014082P00AtanUp = N3.frac (-113361691557) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (-113361691557 : Int) * 1099511627776 = (-113361691557 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS004G014082P00AtanRatio) = q11EdgeS004G014082P00AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS004G014082P00AtanH0 : Rat := ((8707023996875942399452523633506543250205207211071229307122006724035275515542457369815182444856802902318571305693790763757 : Rat) / (3465 * 2 ^ 390))
def q11EdgeS004G014082P00AtanH1 : Rat := ((9575971053869030081288445589820123342934830362498845618526433733241756602773605077010754104950683 : Rat) / (3465 * 2 ^ 312))
def q11EdgeS004G014082P00AtanH2 : Rat := ((18987567713534004424254661264564417789314598841569714194106119031598597917 : Rat) / (3465 * 2 ^ 234))
def q11EdgeS004G014082P00AtanH3 : Rat := ((8968925831189722082576586700161469304968640256559 : Rat) / (693 * 2 ^ 156))
def q11EdgeS004G014082P00AtanH4 : Rat := ((3295631539436225191390415 : Rat) / (99 * 2 ^ 78))
def q11EdgeS004G014082P00AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS004G014082P00AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS004G014082P00AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS004G014082P00AtanP1 : Rat := ((3212718278222782116841 : Rat) / (1 * 2 ^ 78))
def q11EdgeS004G014082P00AtanP2 : Rat := ((10321558735226757641622856511180156975819281 : Rat) / (1 * 2 ^ 156))
def q11EdgeS004G014082P00AtanP3 : Rat := ((33160260408413025454050456399585414491253723447705810271442611321 : Rat) / (1 * 2 ^ 234))
def q11EdgeS004G014082P00AtanP4 : Rat := ((106534574724735784858292207425280708612578722451151535415566915996313530998941171356961 : Rat) / (1 * 2 ^ 312))
def q11EdgeS004G014082P00AtanP5 : Rat := ((342265575480849472808843347695320545022762376936054287924779108031394439828762652853514054717689888020680201 : Rat) / (1 * 2 ^ 390))
def q11EdgeS004G014082P00AtanP6 : Rat := ((1099602870353764389687061735188698481207875104163396096879359459442974709330002842536342605481883123375364579648041260763477365041 : Rat) / (1 * 2 ^ 468))
theorem q11EdgeS004G014082P00AtanH6_exact : hsum (-q11EdgeS004G014082P00AtanDown ^ 2) 6 0 = q11EdgeS004G014082P00AtanH6 := by
  have hBridge1 : q11EdgeS004G014082P00AtanDown = N3.frac (-56680845779) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-56680845779 : Int) * (-56680845779 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (3212718278222782116841 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS004G014082P00AtanDown * q11EdgeS004G014082P00AtanDown) = N3.frac (3212718278222782116841) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G014082P00AtanDown ^ 2) = (q11EdgeS004G014082P00AtanDown * q11EdgeS004G014082P00AtanDown) := pow_two q11EdgeS004G014082P00AtanDown
  have hBridge8 : (q11EdgeS004G014082P00AtanDown ^ 2) = N3.frac (3212718278222782116841) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G014082P00AtanDown ^ 2)) = N3.frac (-3212718278222782116841) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (3212718278222782116841) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G014082P00AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS004G014082P00AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS004G014082P00AtanH5_exact : hsum (-q11EdgeS004G014082P00AtanDown ^ 2) 5 1 = q11EdgeS004G014082P00AtanH5 := by
  have hBridge1 : q11EdgeS004G014082P00AtanDown = N3.frac (-56680845779) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-56680845779 : Int) * (-56680845779 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (3212718278222782116841 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS004G014082P00AtanDown * q11EdgeS004G014082P00AtanDown) = N3.frac (3212718278222782116841) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G014082P00AtanDown ^ 2) = (q11EdgeS004G014082P00AtanDown * q11EdgeS004G014082P00AtanDown) := pow_two q11EdgeS004G014082P00AtanDown
  have hBridge8 : (q11EdgeS004G014082P00AtanDown ^ 2) = N3.frac (3212718278222782116841) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G014082P00AtanDown ^ 2)) = N3.frac (-3212718278222782116841) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (3212718278222782116841) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G014082P00AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G014082P00AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-3212718278222782116841 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS004G014082P00AtanDown ^ 2)) * q11EdgeS004G014082P00AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS004G014082P00AtanDown ^ 2)) * q11EdgeS004G014082P00AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS004G014082P00AtanDown ^ 2)) * q11EdgeS004G014082P00AtanH6)) = q11EdgeS004G014082P00AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G014082P00AtanDown ^ 2) 5 0 q11EdgeS004G014082P00AtanH6 q11EdgeS004G014082P00AtanH5 q11EdgeS004G014082P00AtanH6_exact hBridge33
private theorem root158SharedFracBridge_7fb6e9db1b1e78bc : q11EdgeS004G014082P00AtanH4 = N3.frac (3295631539436225191390415) (((99 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS004G014082P00AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G014082P00AtanH4_exact : hsum (-q11EdgeS004G014082P00AtanDown ^ 2) 4 2 = q11EdgeS004G014082P00AtanH4 := by
  have hBridge1 : q11EdgeS004G014082P00AtanDown = N3.frac (-56680845779) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-56680845779 : Int) * (-56680845779 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (3212718278222782116841 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS004G014082P00AtanDown * q11EdgeS004G014082P00AtanDown) = N3.frac (3212718278222782116841) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G014082P00AtanDown ^ 2) = (q11EdgeS004G014082P00AtanDown * q11EdgeS004G014082P00AtanDown) := pow_two q11EdgeS004G014082P00AtanDown
  have hBridge8 : (q11EdgeS004G014082P00AtanDown ^ 2) = N3.frac (3212718278222782116841) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G014082P00AtanDown ^ 2)) = N3.frac (-3212718278222782116841) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (3212718278222782116841) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G014082P00AtanH4 = N3.frac (3295631539436225191390415) (((99 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_7fb6e9db1b1e78bc
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G014082P00AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-3212718278222782116841 : Int) * (1 : Int) * (((11 * 2 ^ 78 : Nat) : Int) : Int) = (-3212718278222782116841 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS004G014082P00AtanDown ^ 2)) * q11EdgeS004G014082P00AtanH5) = N3.frac (-3212718278222782116841) (((11 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 78 : Nat) : Int) + (-3212718278222782116841 : Int) * 9) * (((99 * 2 ^ 78 : Nat) : Int) : Int) = (3295631539436225191390415 : Int) * 9 * ((11 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS004G014082P00AtanDown ^ 2)) * q11EdgeS004G014082P00AtanH5)) = N3.frac (3295631539436225191390415) (((99 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (3295631539436225191390415 : Int) * ((99 * 2 ^ 78 : Nat) : Int) = (3295631539436225191390415 : Int) * ((99 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS004G014082P00AtanDown ^ 2)) * q11EdgeS004G014082P00AtanH5)) = q11EdgeS004G014082P00AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G014082P00AtanDown ^ 2) 4 1 q11EdgeS004G014082P00AtanH5 q11EdgeS004G014082P00AtanH4 q11EdgeS004G014082P00AtanH5_exact hBridge33
private theorem root158SharedFracBridge_319cf35a17a48af8 : q11EdgeS004G014082P00AtanH3 = N3.frac (8968925831189722082576586700161469304968640256559) (((693 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS004G014082P00AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G014082P00AtanH3_exact : hsum (-q11EdgeS004G014082P00AtanDown ^ 2) 3 3 = q11EdgeS004G014082P00AtanH3 := by
  have hBridge1 : q11EdgeS004G014082P00AtanDown = N3.frac (-56680845779) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-56680845779 : Int) * (-56680845779 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (3212718278222782116841 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS004G014082P00AtanDown * q11EdgeS004G014082P00AtanDown) = N3.frac (3212718278222782116841) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G014082P00AtanDown ^ 2) = (q11EdgeS004G014082P00AtanDown * q11EdgeS004G014082P00AtanDown) := pow_two q11EdgeS004G014082P00AtanDown
  have hBridge8 : (q11EdgeS004G014082P00AtanDown ^ 2) = N3.frac (3212718278222782116841) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G014082P00AtanDown ^ 2)) = N3.frac (-3212718278222782116841) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (3212718278222782116841) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G014082P00AtanH3 = N3.frac (8968925831189722082576586700161469304968640256559) (((693 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_319cf35a17a48af8
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G014082P00AtanH4 = N3.frac (3295631539436225191390415) (((99 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_7fb6e9db1b1e78bc
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-3212718278222782116841 : Int) * (3295631539436225191390415 : Int) * (((99 * 2 ^ 156 : Nat) : Int) : Int) = (-10587935685034246258387600324361697021777479015 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((99 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G014082P00AtanDown ^ 2)) * q11EdgeS004G014082P00AtanH4) = N3.frac (-10587935685034246258387600324361697021777479015) (((99 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 156 : Nat) : Int) + (-10587935685034246258387600324361697021777479015 : Int) * 7) * (((693 * 2 ^ 156 : Nat) : Int) : Int) = (8968925831189722082576586700161469304968640256559 : Int) * 7 * ((99 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS004G014082P00AtanDown ^ 2)) * q11EdgeS004G014082P00AtanH4)) = N3.frac (8968925831189722082576586700161469304968640256559) (((693 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (8968925831189722082576586700161469304968640256559 : Int) * ((693 * 2 ^ 156 : Nat) : Int) = (8968925831189722082576586700161469304968640256559 : Int) * ((693 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS004G014082P00AtanDown ^ 2)) * q11EdgeS004G014082P00AtanH4)) = q11EdgeS004G014082P00AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G014082P00AtanDown ^ 2) 3 2 q11EdgeS004G014082P00AtanH4 q11EdgeS004G014082P00AtanH3 q11EdgeS004G014082P00AtanH4_exact hBridge33
private theorem root158SharedFracBridge_bca0c6738cd1a2e9 : q11EdgeS004G014082P00AtanH2 = N3.frac (18987567713534004424254661264564417789314598841569714194106119031598597917) (((3465 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS004G014082P00AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G014082P00AtanH2_exact : hsum (-q11EdgeS004G014082P00AtanDown ^ 2) 2 4 = q11EdgeS004G014082P00AtanH2 := by
  have hBridge1 : q11EdgeS004G014082P00AtanDown = N3.frac (-56680845779) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-56680845779 : Int) * (-56680845779 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (3212718278222782116841 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS004G014082P00AtanDown * q11EdgeS004G014082P00AtanDown) = N3.frac (3212718278222782116841) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G014082P00AtanDown ^ 2) = (q11EdgeS004G014082P00AtanDown * q11EdgeS004G014082P00AtanDown) := pow_two q11EdgeS004G014082P00AtanDown
  have hBridge8 : (q11EdgeS004G014082P00AtanDown ^ 2) = N3.frac (3212718278222782116841) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G014082P00AtanDown ^ 2)) = N3.frac (-3212718278222782116841) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (3212718278222782116841) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G014082P00AtanH2 = N3.frac (18987567713534004424254661264564417789314598841569714194106119031598597917) (((3465 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_bca0c6738cd1a2e9
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G014082P00AtanH3 = N3.frac (8968925831189722082576586700161469304968640256559) (((693 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_319cf35a17a48af8
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-3212718278222782116841 : Int) * (8968925831189722082576586700161469304968640256559 : Int) * (((693 * 2 ^ 234 : Nat) : Int) : Int) = (-28814631953887678902896397133499352975975045857319467360879623354610119 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((693 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G014082P00AtanDown ^ 2)) * q11EdgeS004G014082P00AtanH3) = N3.frac (-28814631953887678902896397133499352975975045857319467360879623354610119) (((693 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 234 : Nat) : Int) + (-28814631953887678902896397133499352975975045857319467360879623354610119 : Int) * 5) * (((3465 * 2 ^ 234 : Nat) : Int) : Int) = (18987567713534004424254661264564417789314598841569714194106119031598597917 : Int) * 5 * ((693 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS004G014082P00AtanDown ^ 2)) * q11EdgeS004G014082P00AtanH3)) = N3.frac (18987567713534004424254661264564417789314598841569714194106119031598597917) (((3465 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (18987567713534004424254661264564417789314598841569714194106119031598597917 : Int) * ((3465 * 2 ^ 234 : Nat) : Int) = (18987567713534004424254661264564417789314598841569714194106119031598597917 : Int) * ((3465 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS004G014082P00AtanDown ^ 2)) * q11EdgeS004G014082P00AtanH3)) = q11EdgeS004G014082P00AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G014082P00AtanDown ^ 2) 2 3 q11EdgeS004G014082P00AtanH3 q11EdgeS004G014082P00AtanH2 q11EdgeS004G014082P00AtanH3_exact hBridge33
private theorem root158SharedFracBridge_e3d00ae4dd7d294a : q11EdgeS004G014082P00AtanH1 = N3.frac (9575971053869030081288445589820123342934830362498845618526433733241756602773605077010754104950683) (((3465 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS004G014082P00AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G014082P00AtanH1_exact : hsum (-q11EdgeS004G014082P00AtanDown ^ 2) 1 5 = q11EdgeS004G014082P00AtanH1 := by
  have hBridge1 : q11EdgeS004G014082P00AtanDown = N3.frac (-56680845779) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-56680845779 : Int) * (-56680845779 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (3212718278222782116841 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS004G014082P00AtanDown * q11EdgeS004G014082P00AtanDown) = N3.frac (3212718278222782116841) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G014082P00AtanDown ^ 2) = (q11EdgeS004G014082P00AtanDown * q11EdgeS004G014082P00AtanDown) := pow_two q11EdgeS004G014082P00AtanDown
  have hBridge8 : (q11EdgeS004G014082P00AtanDown ^ 2) = N3.frac (3212718278222782116841) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G014082P00AtanDown ^ 2)) = N3.frac (-3212718278222782116841) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (3212718278222782116841) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G014082P00AtanH1 = N3.frac (9575971053869030081288445589820123342934830362498845618526433733241756602773605077010754104950683) (((3465 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_e3d00ae4dd7d294a
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G014082P00AtanH2 = N3.frac (18987567713534004424254661264564417789314598841569714194106119031598597917) (((3465 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_bca0c6738cd1a2e9
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-3212718278222782116841 : Int) * (18987567713534004424254661264564417789314598841569714194106119031598597917 : Int) * (((3465 * 2 ^ 312 : Nat) : Int) : Int) = (-61001705852263454517218748562035611620340431727458870883070395799898800650769279538156873220197 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((3465 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G014082P00AtanDown ^ 2)) * q11EdgeS004G014082P00AtanH2) = N3.frac (-61001705852263454517218748562035611620340431727458870883070395799898800650769279538156873220197) (((3465 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 312 : Nat) : Int) + (-61001705852263454517218748562035611620340431727458870883070395799898800650769279538156873220197 : Int) * 3) * (((3465 * 2 ^ 312 : Nat) : Int) : Int) = (9575971053869030081288445589820123342934830362498845618526433733241756602773605077010754104950683 : Int) * 3 * ((3465 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS004G014082P00AtanDown ^ 2)) * q11EdgeS004G014082P00AtanH2)) = N3.frac (9575971053869030081288445589820123342934830362498845618526433733241756602773605077010754104950683) (((3465 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (9575971053869030081288445589820123342934830362498845618526433733241756602773605077010754104950683 : Int) * ((3465 * 2 ^ 312 : Nat) : Int) = (9575971053869030081288445589820123342934830362498845618526433733241756602773605077010754104950683 : Int) * ((3465 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS004G014082P00AtanDown ^ 2)) * q11EdgeS004G014082P00AtanH2)) = q11EdgeS004G014082P00AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G014082P00AtanDown ^ 2) 1 4 q11EdgeS004G014082P00AtanH2 q11EdgeS004G014082P00AtanH1 q11EdgeS004G014082P00AtanH2_exact hBridge33
private theorem root158SharedFracBridge_dde696671569890d : q11EdgeS004G014082P00AtanH0 = N3.frac (8707023996875942399452523633506543250205207211071229307122006724035275515542457369815182444856802902318571305693790763757) (((3465 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS004G014082P00AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G014082P00AtanH0_exact : hsum (-q11EdgeS004G014082P00AtanDown ^ 2) 0 6 = q11EdgeS004G014082P00AtanH0 := by
  have hBridge1 : q11EdgeS004G014082P00AtanDown = N3.frac (-56680845779) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-56680845779 : Int) * (-56680845779 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (3212718278222782116841 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS004G014082P00AtanDown * q11EdgeS004G014082P00AtanDown) = N3.frac (3212718278222782116841) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G014082P00AtanDown ^ 2) = (q11EdgeS004G014082P00AtanDown * q11EdgeS004G014082P00AtanDown) := pow_two q11EdgeS004G014082P00AtanDown
  have hBridge8 : (q11EdgeS004G014082P00AtanDown ^ 2) = N3.frac (3212718278222782116841) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G014082P00AtanDown ^ 2)) = N3.frac (-3212718278222782116841) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (3212718278222782116841) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G014082P00AtanH0 = N3.frac (8707023996875942399452523633506543250205207211071229307122006724035275515542457369815182444856802902318571305693790763757) (((3465 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_dde696671569890d
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G014082P00AtanH1 = N3.frac (9575971053869030081288445589820123342934830362498845618526433733241756602773605077010754104950683) (((3465 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_e3d00ae4dd7d294a
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-3212718278222782116841 : Int) * (9575971053869030081288445589820123342934830362498845618526433733241756602773605077010754104950683 : Int) * (((3465 * 2 ^ 390 : Nat) : Int) : Int) = (-30764897236497310662476299101304547209275769547188145962206821290255744504764055372045239826475990186706517436648752403 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((3465 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G014082P00AtanDown ^ 2)) * q11EdgeS004G014082P00AtanH1) = N3.frac (-30764897236497310662476299101304547209275769547188145962206821290255744504764055372045239826475990186706517436648752403) (((3465 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 390 : Nat) : Int) + (-30764897236497310662476299101304547209275769547188145962206821290255744504764055372045239826475990186706517436648752403 : Int) * 1) * (((3465 * 2 ^ 390 : Nat) : Int) : Int) = (8707023996875942399452523633506543250205207211071229307122006724035275515542457369815182444856802902318571305693790763757 : Int) * 1 * ((3465 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS004G014082P00AtanDown ^ 2)) * q11EdgeS004G014082P00AtanH1)) = N3.frac (8707023996875942399452523633506543250205207211071229307122006724035275515542457369815182444856802902318571305693790763757) (((3465 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (8707023996875942399452523633506543250205207211071229307122006724035275515542457369815182444856802902318571305693790763757 : Int) * ((3465 * 2 ^ 390 : Nat) : Int) = (8707023996875942399452523633506543250205207211071229307122006724035275515542457369815182444856802902318571305693790763757 : Int) * ((3465 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS004G014082P00AtanDown ^ 2)) * q11EdgeS004G014082P00AtanH1)) = q11EdgeS004G014082P00AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G014082P00AtanDown ^ 2) 0 5 q11EdgeS004G014082P00AtanH1 q11EdgeS004G014082P00AtanH0 q11EdgeS004G014082P00AtanH1_exact hBridge33
theorem q11EdgeS004G014082P00AtanP0_exact : (q11EdgeS004G014082P00AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS004G014082P00AtanP0 := by
  have hBridge1 : q11EdgeS004G014082P00AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS004G014082P00AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_319fc8e82094dc3a : q11EdgeS004G014082P00AtanP1 = N3.frac (3212718278222782116841) (((1 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS004G014082P00AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G014082P00AtanP1_exact : (q11EdgeS004G014082P00AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS004G014082P00AtanP1 := by
  have hBridge1 : q11EdgeS004G014082P00AtanP1 = N3.frac (3212718278222782116841) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_319fc8e82094dc3a
  have hBridge2 : q11EdgeS004G014082P00AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS004G014082P00AtanDown = N3.frac (-56680845779) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-56680845779 : Int) * (-56680845779 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (3212718278222782116841 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS004G014082P00AtanDown * q11EdgeS004G014082P00AtanDown) = N3.frac (3212718278222782116841) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G014082P00AtanDown ^ 2) = (q11EdgeS004G014082P00AtanDown * q11EdgeS004G014082P00AtanDown) := pow_two q11EdgeS004G014082P00AtanDown
  have hBridge10 : (q11EdgeS004G014082P00AtanDown ^ 2) = N3.frac (3212718278222782116841) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (3212718278222782116841 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (3212718278222782116841 : Int) * 1 * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G014082P00AtanP0 * (q11EdgeS004G014082P00AtanDown ^ 2)) = N3.frac (3212718278222782116841) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (3212718278222782116841 : Int) * ((1 * 2 ^ 78 : Nat) : Int) = (3212718278222782116841 : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G014082P00AtanP0 * (q11EdgeS004G014082P00AtanDown ^ 2)) = q11EdgeS004G014082P00AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G014082P00AtanDown ^ 2) 0 q11EdgeS004G014082P00AtanP0 q11EdgeS004G014082P00AtanP1 q11EdgeS004G014082P00AtanP0_exact hBridge19
private theorem root158SharedFracBridge_fbff86c079d4cf3c : q11EdgeS004G014082P00AtanP2 = N3.frac (10321558735226757641622856511180156975819281) (((1 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS004G014082P00AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G014082P00AtanP2_exact : (q11EdgeS004G014082P00AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS004G014082P00AtanP2 := by
  have hBridge1 : q11EdgeS004G014082P00AtanP2 = N3.frac (10321558735226757641622856511180156975819281) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_fbff86c079d4cf3c
  have hBridge2 : q11EdgeS004G014082P00AtanP1 = N3.frac (3212718278222782116841) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_319fc8e82094dc3a
  have hBridge3 : q11EdgeS004G014082P00AtanDown = N3.frac (-56680845779) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-56680845779 : Int) * (-56680845779 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (3212718278222782116841 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS004G014082P00AtanDown * q11EdgeS004G014082P00AtanDown) = N3.frac (3212718278222782116841) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G014082P00AtanDown ^ 2) = (q11EdgeS004G014082P00AtanDown * q11EdgeS004G014082P00AtanDown) := pow_two q11EdgeS004G014082P00AtanDown
  have hBridge10 : (q11EdgeS004G014082P00AtanDown ^ 2) = N3.frac (3212718278222782116841) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (3212718278222782116841 : Int) * (3212718278222782116841 : Int) * (((1 * 2 ^ 156 : Nat) : Int) : Int) = (10321558735226757641622856511180156975819281 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G014082P00AtanP1 * (q11EdgeS004G014082P00AtanDown ^ 2)) = N3.frac (10321558735226757641622856511180156975819281) (((1 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (10321558735226757641622856511180156975819281 : Int) * ((1 * 2 ^ 156 : Nat) : Int) = (10321558735226757641622856511180156975819281 : Int) * ((1 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G014082P00AtanP1 * (q11EdgeS004G014082P00AtanDown ^ 2)) = q11EdgeS004G014082P00AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G014082P00AtanDown ^ 2) 1 q11EdgeS004G014082P00AtanP1 q11EdgeS004G014082P00AtanP2 q11EdgeS004G014082P00AtanP1_exact hBridge19
private theorem root158SharedFracBridge_65f070c321c67781 : q11EdgeS004G014082P00AtanP3 = N3.frac (33160260408413025454050456399585414491253723447705810271442611321) (((1 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS004G014082P00AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G014082P00AtanP3_exact : (q11EdgeS004G014082P00AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS004G014082P00AtanP3 := by
  have hBridge1 : q11EdgeS004G014082P00AtanP3 = N3.frac (33160260408413025454050456399585414491253723447705810271442611321) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_65f070c321c67781
  have hBridge2 : q11EdgeS004G014082P00AtanP2 = N3.frac (10321558735226757641622856511180156975819281) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_fbff86c079d4cf3c
  have hBridge3 : q11EdgeS004G014082P00AtanDown = N3.frac (-56680845779) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-56680845779 : Int) * (-56680845779 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (3212718278222782116841 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS004G014082P00AtanDown * q11EdgeS004G014082P00AtanDown) = N3.frac (3212718278222782116841) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G014082P00AtanDown ^ 2) = (q11EdgeS004G014082P00AtanDown * q11EdgeS004G014082P00AtanDown) := pow_two q11EdgeS004G014082P00AtanDown
  have hBridge10 : (q11EdgeS004G014082P00AtanDown ^ 2) = N3.frac (3212718278222782116841) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (10321558735226757641622856511180156975819281 : Int) * (3212718278222782116841 : Int) * (((1 * 2 ^ 234 : Nat) : Int) : Int) = (33160260408413025454050456399585414491253723447705810271442611321 : Int) * ((1 * 2 ^ 156 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G014082P00AtanP2 * (q11EdgeS004G014082P00AtanDown ^ 2)) = N3.frac (33160260408413025454050456399585414491253723447705810271442611321) (((1 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (33160260408413025454050456399585414491253723447705810271442611321 : Int) * ((1 * 2 ^ 234 : Nat) : Int) = (33160260408413025454050456399585414491253723447705810271442611321 : Int) * ((1 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G014082P00AtanP2 * (q11EdgeS004G014082P00AtanDown ^ 2)) = q11EdgeS004G014082P00AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G014082P00AtanDown ^ 2) 2 q11EdgeS004G014082P00AtanP2 q11EdgeS004G014082P00AtanP3 q11EdgeS004G014082P00AtanP2_exact hBridge19
private theorem root158SharedFracBridge_f2e93b17decd03f6 : q11EdgeS004G014082P00AtanP4 = N3.frac (106534574724735784858292207425280708612578722451151535415566915996313530998941171356961) (((1 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS004G014082P00AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G014082P00AtanP4_exact : (q11EdgeS004G014082P00AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS004G014082P00AtanP4 := by
  have hBridge1 : q11EdgeS004G014082P00AtanP4 = N3.frac (106534574724735784858292207425280708612578722451151535415566915996313530998941171356961) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_f2e93b17decd03f6
  have hBridge2 : q11EdgeS004G014082P00AtanP3 = N3.frac (33160260408413025454050456399585414491253723447705810271442611321) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_65f070c321c67781
  have hBridge3 : q11EdgeS004G014082P00AtanDown = N3.frac (-56680845779) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-56680845779 : Int) * (-56680845779 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (3212718278222782116841 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS004G014082P00AtanDown * q11EdgeS004G014082P00AtanDown) = N3.frac (3212718278222782116841) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G014082P00AtanDown ^ 2) = (q11EdgeS004G014082P00AtanDown * q11EdgeS004G014082P00AtanDown) := pow_two q11EdgeS004G014082P00AtanDown
  have hBridge10 : (q11EdgeS004G014082P00AtanDown ^ 2) = N3.frac (3212718278222782116841) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (33160260408413025454050456399585414491253723447705810271442611321 : Int) * (3212718278222782116841 : Int) * (((1 * 2 ^ 312 : Nat) : Int) : Int) = (106534574724735784858292207425280708612578722451151535415566915996313530998941171356961 : Int) * ((1 * 2 ^ 234 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G014082P00AtanP3 * (q11EdgeS004G014082P00AtanDown ^ 2)) = N3.frac (106534574724735784858292207425280708612578722451151535415566915996313530998941171356961) (((1 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (106534574724735784858292207425280708612578722451151535415566915996313530998941171356961 : Int) * ((1 * 2 ^ 312 : Nat) : Int) = (106534574724735784858292207425280708612578722451151535415566915996313530998941171356961 : Int) * ((1 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G014082P00AtanP3 * (q11EdgeS004G014082P00AtanDown ^ 2)) = q11EdgeS004G014082P00AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G014082P00AtanDown ^ 2) 3 q11EdgeS004G014082P00AtanP3 q11EdgeS004G014082P00AtanP4 q11EdgeS004G014082P00AtanP3_exact hBridge19
private theorem root158SharedFracBridge_e30f6658884ebddd : q11EdgeS004G014082P00AtanP5 = N3.frac (342265575480849472808843347695320545022762376936054287924779108031394439828762652853514054717689888020680201) (((1 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS004G014082P00AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G014082P00AtanP5_exact : (q11EdgeS004G014082P00AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS004G014082P00AtanP5 := by
  have hBridge1 : q11EdgeS004G014082P00AtanP5 = N3.frac (342265575480849472808843347695320545022762376936054287924779108031394439828762652853514054717689888020680201) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_e30f6658884ebddd
  have hBridge2 : q11EdgeS004G014082P00AtanP4 = N3.frac (106534574724735784858292207425280708612578722451151535415566915996313530998941171356961) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_f2e93b17decd03f6
  have hBridge3 : q11EdgeS004G014082P00AtanDown = N3.frac (-56680845779) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-56680845779 : Int) * (-56680845779 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (3212718278222782116841 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS004G014082P00AtanDown * q11EdgeS004G014082P00AtanDown) = N3.frac (3212718278222782116841) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G014082P00AtanDown ^ 2) = (q11EdgeS004G014082P00AtanDown * q11EdgeS004G014082P00AtanDown) := pow_two q11EdgeS004G014082P00AtanDown
  have hBridge10 : (q11EdgeS004G014082P00AtanDown ^ 2) = N3.frac (3212718278222782116841) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (106534574724735784858292207425280708612578722451151535415566915996313530998941171356961 : Int) * (3212718278222782116841 : Int) * (((1 * 2 ^ 390 : Nat) : Int) : Int) = (342265575480849472808843347695320545022762376936054287924779108031394439828762652853514054717689888020680201 : Int) * ((1 * 2 ^ 312 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G014082P00AtanP4 * (q11EdgeS004G014082P00AtanDown ^ 2)) = N3.frac (342265575480849472808843347695320545022762376936054287924779108031394439828762652853514054717689888020680201) (((1 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (342265575480849472808843347695320545022762376936054287924779108031394439828762652853514054717689888020680201 : Int) * ((1 * 2 ^ 390 : Nat) : Int) = (342265575480849472808843347695320545022762376936054287924779108031394439828762652853514054717689888020680201 : Int) * ((1 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G014082P00AtanP4 * (q11EdgeS004G014082P00AtanDown ^ 2)) = q11EdgeS004G014082P00AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G014082P00AtanDown ^ 2) 4 q11EdgeS004G014082P00AtanP4 q11EdgeS004G014082P00AtanP5 q11EdgeS004G014082P00AtanP4_exact hBridge19
private theorem root158SharedFracBridge_ed3e3f0c82dd4c52 : q11EdgeS004G014082P00AtanP6 = N3.frac (1099602870353764389687061735188698481207875104163396096879359459442974709330002842536342605481883123375364579648041260763477365041) (((1 * 2 ^ 468 : Nat) : Int)) := by simp only [q11EdgeS004G014082P00AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G014082P00AtanP6_exact : (q11EdgeS004G014082P00AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS004G014082P00AtanP6 := by
  have hBridge1 : q11EdgeS004G014082P00AtanP6 = N3.frac (1099602870353764389687061735188698481207875104163396096879359459442974709330002842536342605481883123375364579648041260763477365041) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_ed3e3f0c82dd4c52
  have hBridge2 : q11EdgeS004G014082P00AtanP5 = N3.frac (342265575480849472808843347695320545022762376936054287924779108031394439828762652853514054717689888020680201) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_e30f6658884ebddd
  have hBridge3 : q11EdgeS004G014082P00AtanDown = N3.frac (-56680845779) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-56680845779 : Int) * (-56680845779 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (3212718278222782116841 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS004G014082P00AtanDown * q11EdgeS004G014082P00AtanDown) = N3.frac (3212718278222782116841) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G014082P00AtanDown ^ 2) = (q11EdgeS004G014082P00AtanDown * q11EdgeS004G014082P00AtanDown) := pow_two q11EdgeS004G014082P00AtanDown
  have hBridge10 : (q11EdgeS004G014082P00AtanDown ^ 2) = N3.frac (3212718278222782116841) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (342265575480849472808843347695320545022762376936054287924779108031394439828762652853514054717689888020680201 : Int) * (3212718278222782116841 : Int) * (((1 * 2 ^ 468 : Nat) : Int) : Int) = (1099602870353764389687061735188698481207875104163396096879359459442974709330002842536342605481883123375364579648041260763477365041 : Int) * ((1 * 2 ^ 390 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G014082P00AtanP5 * (q11EdgeS004G014082P00AtanDown ^ 2)) = N3.frac (1099602870353764389687061735188698481207875104163396096879359459442974709330002842536342605481883123375364579648041260763477365041) (((1 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1099602870353764389687061735188698481207875104163396096879359459442974709330002842536342605481883123375364579648041260763477365041 : Int) * ((1 * 2 ^ 468 : Nat) : Int) = (1099602870353764389687061735188698481207875104163396096879359459442974709330002842536342605481883123375364579648041260763477365041 : Int) * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G014082P00AtanP5 * (q11EdgeS004G014082P00AtanDown ^ 2)) = q11EdgeS004G014082P00AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G014082P00AtanDown ^ 2) 5 q11EdgeS004G014082P00AtanP5 q11EdgeS004G014082P00AtanP6 q11EdgeS004G014082P00AtanP5_exact hBridge19
def q11EdgeS004G014082P00AtanSeries : QI := ⟨((-1939050311180415974004508689806390587568128767881078557520773632853446465630665779300783240552684272845346144844243428993863497124684104259852631817904736251 : Rat) / (45045 * 2 ^ 507)), ((-1939050311162818626683263865548121954345265535547181516525208827308604300883340548007016878493196704530068003992208073647574144229270710727135083328455817221 : Rat) / (45045 * 2 ^ 507))⟩
def q11EdgeS004G014082P00AtanShifted : QI := ⟨((649608810084800024286133924172406990229784457575094209424579676955384585352395763188319016699552902278849946282736675113113426661176750543103123667396754892953373036537589 : Rat) / (4295825958251953125 * 2 ^ 507)), ((129921762017295647621129800140756801873076918693979217462526894092939927972653843138538901119326584344412145937981286600751951104163922082187436351875173946002691656929743 : Rat) / (859165191650390625 * 2 ^ 507))⟩
def q11EdgeS004G014082P00AtanPositive : QI := ⟨((435541445464650078208288379250488277641801812114905708267155291616840764268183599552100892525690196697743050009231923711997785601395943528337558081196479963750358141218353 : Rat) / (859165191650390625 * 2 ^ 507)), ((2177707227324928604869956599244553375028614575491156542503347770207044867883180296680644743203939728842858461511729056184452498729813858234534677558087821267755673776789771 : Rat) / (4295825958251953125 * 2 ^ 507))⟩
def q11EdgeS004G014082P00AtanValue : QI := ⟨((1330285445057 : Rat) / 1099511627776), ((1330285445059 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_5c03c59d1d95ea96 : q11EdgeS004G014082P00AtanSeries.lo = N3.frac (-1939050311180415974004508689806390587568128767881078557520773632853446465630665779300783240552684272845346144844243428993863497124684104259852631817904736251) (((45045 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS004G014082P00AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_2d929a743c001a30 : q11EdgeS004G014082P00AtanSeries.hi = N3.frac (-1939050311162818626683263865548121954345265535547181516525208827308604300883340548007016878493196704530068003992208073647574144229270710727135083328455817221) (((45045 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS004G014082P00AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G014082P00AtanSeries_exact : atser q11EdgeS004G014082P00AtanRatio = q11EdgeS004G014082P00AtanSeries := by
  refine q11Atser082_exact q11EdgeS004G014082P00AtanRatio q11EdgeS004G014082P00AtanDown q11EdgeS004G014082P00AtanUp q11EdgeS004G014082P00AtanH0 q11EdgeS004G014082P00AtanP6 q11EdgeS004G014082P00AtanSeries
    q11EdgeS004G014082P00AtanDown_exact q11EdgeS004G014082P00AtanUp_exact q11EdgeS004G014082P00AtanH0_exact q11EdgeS004G014082P00AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G014082P00AtanDown = N3.frac (-56680845779) (549755813888) := rfl
  have hBridge5 : q11EdgeS004G014082P00AtanUp = N3.frac (-113361691557) (1099511627776) := rfl
  have hBridge6 : q11EdgeS004G014082P00AtanH0 = N3.frac (8707023996875942399452523633506543250205207211071229307122006724035275515542457369815182444856802902318571305693790763757) (((3465 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_dde696671569890d
  have hBridge7 : q11EdgeS004G014082P00AtanP6 = N3.frac (1099602870353764389687061735188698481207875104163396096879359459442974709330002842536342605481883123375364579648041260763477365041) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_ed3e3f0c82dd4c52
  have hInt8 : 0 < (549755813888 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 549755813887 rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : (-56680845779 : Int) * 1 < (0 : Int) * 549755813888 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 56680845778 rfl
  have hBridge11 : q11EdgeS004G014082P00AtanDown < (0 : Rat) := by simpa only [hBridge4, hBridge1] using N3.lt hInt8 hInt9 hInt10
  have hInt12 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt14 : (((3465 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt15 : (-56680845779 : Int) * (8707023996875942399452523633506543250205207211071229307122006724035275515542457369815182444856802902318571305693790763757 : Int) * (((3465 * 2 ^ 429 : Nat) : Int) : Int) = (-493521484360977468938655706103137094952274760033467049740927489462044464052236743705176325889676617045318541705644418878405139631703 : Int) * 549755813888 * ((3465 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS004G014082P00AtanDown * q11EdgeS004G014082P00AtanH0) = N3.frac (-493521484360977468938655706103137094952274760033467049740927489462044464052236743705176325889676617045318541705644418878405139631703) (((3465 * 2 ^ 429 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (-q11EdgeS004G014082P00AtanDown) = N3.frac (56680845779) (549755813888) := (congrArg (fun a : Rat => -a) hBridge4).trans (N3.neg (-56680845779) (549755813888))
  have hInt18 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (56680845779 : Int) * (1099602870353764389687061735188698481207875104163396096879359459442974709330002842536342605481883123375364579648041260763477365041 : Int) * (((1 * 2 ^ 507 : Nat) : Int) : Int) = (62326420712667450543954404283882756077075098419379014984109516688992054744531243535434056424025657294541869666929788800763384323646207011939 : Int) * 549755813888 * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge22 : ((-q11EdgeS004G014082P00AtanDown) * q11EdgeS004G014082P00AtanP6) = N3.frac (62326420712667450543954404283882756077075098419379014984109516688992054744531243535434056424025657294541869666929788800763384323646207011939) (((1 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hBridge23 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt24 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt27 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (62326420712667450543954404283882756077075098419379014984109516688992054744531243535434056424025657294541869666929788800763384323646207011939 : Int) * 1 * (((13 * 2 ^ 507 : Nat) : Int) : Int) = (62326420712667450543954404283882756077075098419379014984109516688992054744531243535434056424025657294541869666929788800763384323646207011939 : Int) * ((1 * 2 ^ 507 : Nat) : Int) * (13 : Int) := rfl
  have hBridge29 : (((-q11EdgeS004G014082P00AtanDown) * q11EdgeS004G014082P00AtanP6) / (13 : Rat)) = N3.frac (62326420712667450543954404283882756077075098419379014984109516688992054744531243535434056424025657294541869666929788800763384323646207011939) (((13 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge22 hBridge23).trans (N3.div hInt24 hInt27 hInt25 hInt26 hInt28)
  have hInt30 : (((3465 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt32 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt33 : ((-493521484360977468938655706103137094952274760033467049740927489462044464052236743705176325889676617045318541705644418878405139631703 : Int) * ((13 * 2 ^ 507 : Nat) : Int) - (62326420712667450543954404283882756077075098419379014984109516688992054744531243535434056424025657294541869666929788800763384323646207011939 : Int) * ((3465 * 2 ^ 429 : Nat) : Int)) * (((45045 * 2 ^ 507 : Nat) : Int) : Int) = (-1939050311180415974004508689806390587568128767881078557520773632853446465630665779300783240552684272845346144844243428993863497124684104259852631817904736251 : Int) * ((3465 * 2 ^ 429 : Nat) : Int) * ((13 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge34 : ((q11EdgeS004G014082P00AtanDown * q11EdgeS004G014082P00AtanH0) - (((-q11EdgeS004G014082P00AtanDown) * q11EdgeS004G014082P00AtanP6) / (13 : Rat))) = N3.frac (-1939050311180415974004508689806390587568128767881078557520773632853446465630665779300783240552684272845346144844243428993863497124684104259852631817904736251) (((45045 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge29).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (((3465 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt36 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt37 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt38 : ((-493521484360977468938655706103137094952274760033467049740927489462044464052236743705176325889676617045318541705644418878405139631703 : Int) * ((13 * 2 ^ 507 : Nat) : Int) + (62326420712667450543954404283882756077075098419379014984109516688992054744531243535434056424025657294541869666929788800763384323646207011939 : Int) * ((3465 * 2 ^ 429 : Nat) : Int)) * (((45045 * 2 ^ 507 : Nat) : Int) : Int) = (-1939050311179984051908969904374120983546441460381464427088727336279606586680011064361403639034983714834327647039192253837071673688294814006489763603311998981 : Int) * ((3465 * 2 ^ 429 : Nat) : Int) * ((13 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge39 : ((q11EdgeS004G014082P00AtanDown * q11EdgeS004G014082P00AtanH0) + (((-q11EdgeS004G014082P00AtanDown) * q11EdgeS004G014082P00AtanP6) / (13 : Rat))) = N3.frac (-1939050311179984051908969904374120983546441460381464427088727336279606586680011064361403639034983714834327647039192253837071673688294814006489763603311998981) (((45045 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge29).trans (N3.add hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((-113361691557 : Int) * 549755813888 - (-56680845779 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := rfl
  have hBridge44 : (q11EdgeS004G014082P00AtanUp - q11EdgeS004G014082P00AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt46 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt48 : ((-1939050311179984051908969904374120983546441460381464427088727336279606586680011064361403639034983714834327647039192253837071673688294814006489763603311998981 : Int) * 1099511627776 + (1 : Int) * ((45045 * 2 ^ 507 : Nat) : Int)) * (((45045 * 2 ^ 507 : Nat) : Int) : Int) = (-1939050311162818626683263865548121954345265535547181516525208827308604300883340548007016878493196704530068003992208073647574144229270710727135083328455817221 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) * 1099511627776 := rfl
  have hBridge49 : (((q11EdgeS004G014082P00AtanDown * q11EdgeS004G014082P00AtanH0) + (((-q11EdgeS004G014082P00AtanDown) * q11EdgeS004G014082P00AtanP6) / (13 : Rat))) + (q11EdgeS004G014082P00AtanUp - q11EdgeS004G014082P00AtanDown)) = N3.frac (-1939050311162818626683263865548121954345265535547181516525208827308604300883340548007016878493196704530068003992208073647574144229270710727135083328455817221) (((45045 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge39 hBridge44).trans (N3.add hInt45 hInt46 hInt47 hInt48)
  have hInt50 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge51 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt50
  have hBridge52 : q11EdgeS004G014082P00AtanSeries.lo = N3.frac (-1939050311180415974004508689806390587568128767881078557520773632853446465630665779300783240552684272845346144844243428993863497124684104259852631817904736251) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_5c03c59d1d95ea96
  have hBridge53 : q11EdgeS004G014082P00AtanSeries.hi = N3.frac (-1939050311162818626683263865548121954345265535547181516525208827308604300883340548007016878493196704530068003992208073647574144229270710727135083328455817221) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_2d929a743c001a30
  have hInt54 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt55 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt56 : (-1939050311180415974004508689806390587568128767881078557520773632853446465630665779300783240552684272845346144844243428993863497124684104259852631817904736251 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) = (-1939050311180415974004508689806390587568128767881078557520773632853446465630665779300783240552684272845346144844243428993863497124684104259852631817904736251 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge57 : ((q11EdgeS004G014082P00AtanDown * q11EdgeS004G014082P00AtanH0) - (((-q11EdgeS004G014082P00AtanDown) * q11EdgeS004G014082P00AtanP6) / (13 : Rat))) = q11EdgeS004G014082P00AtanSeries.lo := by simpa only [hBridge34, hBridge52] using N3.eq hInt54 hInt55 hInt56
  have hInt58 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt59 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt60 : (-1939050311162818626683263865548121954345265535547181516525208827308604300883340548007016878493196704530068003992208073647574144229270710727135083328455817221 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) = (-1939050311162818626683263865548121954345265535547181516525208827308604300883340548007016878493196704530068003992208073647574144229270710727135083328455817221 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge61 : (((q11EdgeS004G014082P00AtanDown * q11EdgeS004G014082P00AtanH0) + (((-q11EdgeS004G014082P00AtanDown) * q11EdgeS004G014082P00AtanP6) / (13 : Rat))) + (q11EdgeS004G014082P00AtanUp - q11EdgeS004G014082P00AtanDown)) = q11EdgeS004G014082P00AtanSeries.hi := by simpa only [hBridge49, hBridge53] using N3.eq hInt58 hInt59 hInt60
  simp only [q11QIFields082, q11AtserFinish082, abs_of_neg hBridge11, nAtan, hBridge51]
  exact ⟨hBridge57, hBridge61⟩
private theorem root158SharedFracBridge_bbfe12eaca0e25e2 : q11EdgeS004G014082P00AtanShifted.lo = N3.frac (649608810084800024286133924172406990229784457575094209424579676955384585352395763188319016699552902278849946282736675113113426661176750543103123667396754892953373036537589) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS004G014082P00AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_013f25243061ae5d : q11EdgeS004G014082P00AtanShifted.hi = N3.frac (129921762017295647621129800140756801873076918693979217462526894092939927972653843138538901119326584344412145937981286600751951104163922082187436351875173946002691656929743) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS004G014082P00AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G014082P00AtanShifted_exact : atanS q11EdgeS004G014082P00AtanReduced = q11EdgeS004G014082P00AtanShifted := by
  refine q11AtanS082_exact q11EdgeS004G014082P00AtanReduced q11EdgeS004G014082P00AtanRatio q11EdgeS004G014082P00AtanIndex q11EdgeS004G014082P00AtanSeries q11EdgeS004G014082P00AtanShifted
    q11EdgeS004G014082P00AtanIndex_exact q11EdgeS004G014082P00AtanRatio_exact q11EdgeS004G014082P00AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt4 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge5 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt4
  have hBridge6 : (atTab 2).lo = N3.frac (463647609000806116214) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : (atTab 2).hi = N3.frac (463647609000806116215) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS004G014082P00AtanSeries.lo = N3.frac (-1939050311180415974004508689806390587568128767881078557520773632853446465630665779300783240552684272845346144844243428993863497124684104259852631817904736251) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_5c03c59d1d95ea96
  have hBridge9 : q11EdgeS004G014082P00AtanSeries.hi = N3.frac (-1939050311162818626683263865548121954345265535547181516525208827308604300883340548007016878493196704530068003992208073647574144229270710727135083328455817221) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_2d929a743c001a30
  have hInt10 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt12 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt13 : ((463647609000806116214 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) + (-1939050311180415974004508689806390587568128767881078557520773632853446465630665779300783240552684272845346144844243428993863497124684104259852631817904736251 : Int) * 1000000000000000000000) * (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) = (649608810084800024286133924172406990229784457575094209424579676955384585352395763188319016699552902278849946282736675113113426661176750543103123667396754892953373036537589 : Int) * 1000000000000000000000 * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge14 : ((atTab 2).lo + q11EdgeS004G014082P00AtanSeries.lo) = N3.frac (649608810084800024286133924172406990229784457575094209424579676955384585352395763188319016699552902278849946282736675113113426661176750543103123667396754892953373036537589) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge6 hBridge8).trans (N3.add hInt10 hInt11 hInt12 hInt13)
  have hInt15 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt17 : (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt18 : ((463647609000806116215 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) + (-1939050311162818626683263865548121954345265535547181516525208827308604300883340548007016878493196704530068003992208073647574144229270710727135083328455817221 : Int) * 1000000000000000000000) * (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) = (129921762017295647621129800140756801873076918693979217462526894092939927972653843138538901119326584344412145937981286600751951104163922082187436351875173946002691656929743 : Int) * 1000000000000000000000 * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge19 : ((atTab 2).hi + q11EdgeS004G014082P00AtanSeries.hi) = N3.frac (129921762017295647621129800140756801873076918693979217462526894092939927972653843138538901119326584344412145937981286600751951104163922082187436351875173946002691656929743) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge7 hBridge9).trans (N3.add hInt15 hInt16 hInt17 hInt18)
  have hBridge20 : q11EdgeS004G014082P00AtanShifted.lo = N3.frac (649608810084800024286133924172406990229784457575094209424579676955384585352395763188319016699552902278849946282736675113113426661176750543103123667396754892953373036537589) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_bbfe12eaca0e25e2
  have hBridge21 : q11EdgeS004G014082P00AtanShifted.hi = N3.frac (129921762017295647621129800140756801873076918693979217462526894092939927972653843138538901119326584344412145937981286600751951104163922082187436351875173946002691656929743) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_013f25243061ae5d
  have hInt22 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt23 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt24 : (649608810084800024286133924172406990229784457575094209424579676955384585352395763188319016699552902278849946282736675113113426661176750543103123667396754892953373036537589 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) = (649608810084800024286133924172406990229784457575094209424579676955384585352395763188319016699552902278849946282736675113113426661176750543103123667396754892953373036537589 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge25 : ((atTab 2).lo + q11EdgeS004G014082P00AtanSeries.lo) = q11EdgeS004G014082P00AtanShifted.lo := by simpa only [hBridge14, hBridge20] using N3.eq hInt22 hInt23 hInt24
  have hInt26 : (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt27 : (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt28 : (129921762017295647621129800140756801873076918693979217462526894092939927972653843138538901119326584344412145937981286600751951104163922082187436351875173946002691656929743 : Int) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) = (129921762017295647621129800140756801873076918693979217462526894092939927972653843138538901119326584344412145937981286600751951104163922082187436351875173946002691656929743 : Int) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge29 : ((atTab 2).hi + q11EdgeS004G014082P00AtanSeries.hi) = q11EdgeS004G014082P00AtanShifted.hi := by simpa only [hBridge19, hBridge21] using N3.eq hInt26 hInt27 hInt28
  simp only [q11QIFields082, q11EdgeS004G014082P00AtanIndex, add]
  exact ⟨hBridge25, hBridge29⟩
private theorem root158SharedFracBridge_16a829a8490556f9 : q11EdgeS004G014082P00AtanPositive.lo = N3.frac (435541445464650078208288379250488277641801812114905708267155291616840764268183599552100892525690196697743050009231923711997785601395943528337558081196479963750358141218353) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS004G014082P00AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_0044adc4fe8d80b1 : q11EdgeS004G014082P00AtanPositive.hi = N3.frac (2177707227324928604869956599244553375028614575491156542503347770207044867883180296680644743203939728842858461511729056184452498729813858234534677558087821267755673776789771) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS004G014082P00AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G014082P00AtanPositive_exact : atanP q11EdgeS004G014082P00AtanMagnitude = q11EdgeS004G014082P00AtanPositive := by
  refine q11AtanP082_exact q11EdgeS004G014082P00AtanMagnitude q11EdgeS004G014082P00AtanReduced q11EdgeS004G014082P00AtanShifted q11EdgeS004G014082P00AtanPositive
    q11EdgeS004G014082P00AtanReduced_exact q11EdgeS004G014082P00AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G014082P00AtanMagnitude = N3.frac (3513475375649889678597) (1326128683550000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (1326128683550000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1326128683549999999999 rfl
  have hInt7 : (1 : Int) * 1326128683550000000000 < (3513475375649889678597 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2187346692099889678596 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS004G014082P00AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS004G014082P00AtanShifted.lo = N3.frac (649608810084800024286133924172406990229784457575094209424579676955384585352395763188319016699552902278849946282736675113113426661176750543103123667396754892953373036537589) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_bbfe12eaca0e25e2
  have hBridge24 : q11EdgeS004G014082P00AtanShifted.hi = N3.frac (129921762017295647621129800140756801873076918693979217462526894092939927972653843138538901119326584344412145937981286600751951104163922082187436351875173946002691656929743) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_013f25243061ae5d
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt32 : (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt33 : ((157079632679489661923 : Int) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) - (129921762017295647621129800140756801873076918693979217462526894092939927972653843138538901119326584344412145937981286600751951104163922082187436351875173946002691656929743 : Int) * 100000000000000000000) * (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) = (435541445464650078208288379250488277641801812114905708267155291616840764268183599552100892525690196697743050009231923711997785601395943528337558081196479963750358141218353 : Int) * 100000000000000000000 * ((859165191650390625 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS004G014082P00AtanShifted.hi) = N3.frac (435541445464650078208288379250488277641801812114905708267155291616840764268183599552100892525690196697743050009231923711997785601395943528337558081196479963750358141218353) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt42 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt43 : ((314159265358979323847 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) - (649608810084800024286133924172406990229784457575094209424579676955384585352395763188319016699552902278849946282736675113113426661176750543103123667396754892953373036537589 : Int) * 200000000000000000000) * (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) = (2177707227324928604869956599244553375028614575491156542503347770207044867883180296680644743203939728842858461511729056184452498729813858234534677558087821267755673776789771 : Int) * 200000000000000000000 * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS004G014082P00AtanShifted.lo) = N3.frac (2177707227324928604869956599244553375028614575491156542503347770207044867883180296680644743203939728842858461511729056184452498729813858234534677558087821267755673776789771) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS004G014082P00AtanPositive.lo = N3.frac (435541445464650078208288379250488277641801812114905708267155291616840764268183599552100892525690196697743050009231923711997785601395943528337558081196479963750358141218353) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_16a829a8490556f9
  have hBridge46 : q11EdgeS004G014082P00AtanPositive.hi = N3.frac (2177707227324928604869956599244553375028614575491156542503347770207044867883180296680644743203939728842858461511729056184452498729813858234534677558087821267755673776789771) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_0044adc4fe8d80b1
  have hInt47 : (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt48 : (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt49 : (435541445464650078208288379250488277641801812114905708267155291616840764268183599552100892525690196697743050009231923711997785601395943528337558081196479963750358141218353 : Int) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) = (435541445464650078208288379250488277641801812114905708267155291616840764268183599552100892525690196697743050009231923711997785601395943528337558081196479963750358141218353 : Int) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS004G014082P00AtanShifted.hi) = q11EdgeS004G014082P00AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt52 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt53 : (2177707227324928604869956599244553375028614575491156542503347770207044867883180296680644743203939728842858461511729056184452498729813858234534677558087821267755673776789771 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) = (2177707227324928604869956599244553375028614575491156542503347770207044867883180296680644743203939728842858461511729056184452498729813858234534677558087821267755673776789771 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS004G014082P00AtanShifted.lo) = q11EdgeS004G014082P00AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS004G014082P00AtanValue_exact : atanI q11EdgeS004G014082P00AtanArgument = q11EdgeS004G014082P00AtanValue := by
  refine q11AtanI082_exact q11EdgeS004G014082P00AtanArgument q11EdgeS004G014082P00AtanMagnitude q11EdgeS004G014082P00AtanPositive q11EdgeS004G014082P00AtanValue
    q11EdgeS004G014082P00AtanMagnitude_exact q11EdgeS004G014082P00AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G014082P00AtanArgument = N3.frac (3513475375649889678597) (1326128683550000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (1326128683550000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1326128683549999999999 rfl
  have hInt7 : (0 : Int) * 1326128683550000000000 ≤ (3513475375649889678597 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3513475375649889678597 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS004G014082P00AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS004G014082P00AtanPositive.lo = N3.frac (435541445464650078208288379250488277641801812114905708267155291616840764268183599552100892525690196697743050009231923711997785601395943528337558081196479963750358141218353) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_16a829a8490556f9
  have hBridge10 : q11EdgeS004G014082P00AtanPositive.hi = N3.frac (2177707227324928604869956599244553375028614575491156542503347770207044867883180296680644743203939728842858461511729056184452498729813858234534677558087821267755673776789771) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_0044adc4fe8d80b1
  have hInt11 : 0 < ((859165191650390625 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt12 : (1330285445057 : Int) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) ≤ (435541445464650078208288379250488277641801812114905708267155291616840764268183599552100892525690196697743050009231923711997785601395943528337558081196479963750358141218353 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 126531323456534547251760042320922076940536869032212241745149257388768311274484800629966393527765362016572844261859936106836810593926137420677348662439353553964986875772928 rfl
  have hInt13 : (435541445464650078208288379250488277641801812114905708267155291616840764268183599552100892525690196697743050009231923711997785601395943528337558081196479963750358141218353 : Int) * 1099511627776 < ((1330285445057 : Int)+1) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 233453734972864160108455118552122854240123875508827439510404599241823355861864235807330728808221827336116830265791292893676351811126127057074564241035846446035013124227071 rfl
  have hBridge14 : (rdn q11EdgeS004G014082P00AtanPositive.lo) = N3.frac (1330285445057) 1099511627776 := root129_rdn_cert (1330285445057 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((4295825958251953125 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt16 : ((1330285445059 : Int)-1) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) < (2177707227324928604869956599244553375028614575491156542503347770207044867883180296680644743203939728842858461511729056184452498729813858234534677558087821267755673776789771 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 677946943482073210663952723345302704967683115273424739193098157181079883930005746784330807060850887647854789901882779808281096251487919260640021743584816577758799956279295 rfl
  have hInt17 : (2177707227324928604869956599244553375028614575491156542503347770207044867883180296680644743203939728842858461511729056184452498729813858234534677558087821267755673776789771 : Int) * 1099511627776 ≤ (1330285445059 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 1121978348664920326137123081019921950935620607431773667084671125971878451751739435402154804619085059115593582736373365194284715773773403128119542773791183422241200043720704 rfl
  have hBridge18 : (rup q11EdgeS004G014082P00AtanPositive.hi) = N3.frac (1330285445059) 1099511627776 := root129_rup_cert (1330285445059 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS004G014082P00AtanValue.lo = N3.frac (1330285445057) (1099511627776) := rfl
  have hBridge20 : q11EdgeS004G014082P00AtanValue.hi = N3.frac (1330285445059) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1330285445057 : Int) * 1099511627776 = (1330285445057 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS004G014082P00AtanPositive.lo) = q11EdgeS004G014082P00AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1330285445059 : Int) * 1099511627776 = (1330285445059 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS004G014082P00AtanPositive.hi) = q11EdgeS004G014082P00AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS004G014082P00 : EV := ⟨⟨((40085532497 : Rat) / 137438953472), ((80171064995 : Rat) / 274877906944)⟩, ⟨((767893896479 : Rat) / 1099511627776), ((23996684265 : Rat) / 34359738368)⟩, ⟨((1330285445057 : Rat) / 1099511627776), ((1330285445059 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS004G014082P00AtU_exact : edge q11EdgeS004G014082P00U q11EdgeS004G014082Y = q11EdgeS004G014082P00 := by
  refine q11Edge082_exact q11EdgeS004G014082P00U q11EdgeS004G014082Y q11EdgeS004G014082P00LogArgument q11EdgeS004G014082P00AtanArgument q11EdgeS004G014082P00LogValue q11EdgeS004G014082P00AtanValue q11EdgeS004G014082P00
    q11EdgeS004G014082P00LogArgument_exact q11EdgeS004G014082P00AtanArgument_exact q11EdgeS004G014082P00LogValue_exact q11EdgeS004G014082P00AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G014082P00U = N3.frac (10540426126949669035791) (5603632866192731045000) := rfl
  have hBridge5 : q11EdgeS004G014082Y = N3.frac (795677210130000000) (1120726573238546209) := rfl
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
  have hInt17 : 0 < (5603632866192731045000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5603632866192731044999 rfl
  have hInt18 : (0 : Int) * 5603632866192731045000 ≤ (10540426126949669035791 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 10540426126949669035791 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS004G014082P00U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (1120726573238546209 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1120726573238546208 rfl
  have hInt22 : (0 : Int) * 1120726573238546209 ≤ (795677210130000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 795677210130000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS004G014082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS004G014082P00LogValue.lo = N3.frac (767893896479) (549755813888) := rfl
  have hBridge25 : q11EdgeS004G014082P00LogValue.hi = N3.frac (23996684265) (17179869184) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (767893896479 : Int) * (1099511627776 : Int) = (767893896479 : Int) * 2 * 549755813888 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G014082P00LogValue.lo) = N3.frac (767893896479) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (17179869184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (23996684265 : Int) * (34359738368 : Int) = (23996684265 : Int) * 2 * 17179869184 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G014082P00LogValue.hi) = N3.frac (23996684265) (34359738368) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS004G014082P00AtanValue.lo = N3.frac (1330285445057) (1099511627776) := rfl
  have hBridge37 : q11EdgeS004G014082P00AtanValue.hi = N3.frac (1330285445059) (1099511627776) := rfl
  have hInt38 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((767893896479 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-331617731297 : Int) * 1099511627776 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G014082P00LogValue.lo) - (1 : Rat)) = N3.frac (-331617731297) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (5603632866192731045000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (6161259494166662111026919505920000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (10540426126949669035791 : Int) * (-331617731297 : Int) * (6161259494166662111026919505920000 : Int) = (-3495392199122673756554020913850927 : Int) * 5603632866192731045000 * 1099511627776 := rfl
  have hBridge47 : (q11EdgeS004G014082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G014082P00LogValue.lo) - (1 : Rat))) = N3.frac (-3495392199122673756554020913850927) (6161259494166662111026919505920000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (1120726573238546209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (9626967959635409548479561728 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (795677210130000000 : Int) * (1330285445057 : Int) * (9626967959635409548479561728 : Int) = (8269357903121087178339140625 : Int) * 1120726573238546209 * 1099511627776 := rfl
  have hBridge52 : (q11EdgeS004G014082Y * q11EdgeS004G014082P00AtanValue.lo) = N3.frac (8269357903121087178339140625) (9626967959635409548479561728) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (6161259494166662111026919505920000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (9626967959635409548479561728 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (6161259494166662111026919505920000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-3495392199122673756554020913850927 : Int) * 9626967959635409548479561728 + (8269357903121087178339140625 : Int) * 6161259494166662111026919505920000) * (6161259494166662111026919505920000 : Int) = (1796996858874822037583029086149073 : Int) * 6161259494166662111026919505920000 * 9626967959635409548479561728 := rfl
  have hBridge57 : ((q11EdgeS004G014082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G014082P00LogValue.lo) - (1 : Rat))) + (q11EdgeS004G014082Y * q11EdgeS004G014082P00AtanValue.lo)) = N3.frac (1796996858874822037583029086149073) (6161259494166662111026919505920000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((23996684265 : Int) * 1 - (1 : Int) * 34359738368) * (34359738368 : Int) = (-10363054103 : Int) * 34359738368 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G014082P00LogValue.hi) - (1 : Rat)) = N3.frac (-10363054103) (34359738368) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (5603632866192731045000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (192539359192708190969591234560000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (10540426126949669035791 : Int) * (-10363054103 : Int) * (192539359192708190969591234560000 : Int) = (-109231006222254166575845976400473 : Int) * 5603632866192731045000 * 34359738368 := rfl
  have hBridge67 : (q11EdgeS004G014082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G014082P00LogValue.hi) - (1 : Rat))) = N3.frac (-109231006222254166575845976400473) (192539359192708190969591234560000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (1120726573238546209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (9626967959635409548479561728 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (795677210130000000 : Int) * (1330285445059 : Int) * (9626967959635409548479561728 : Int) = (8269357903133519634747421875 : Int) * 1120726573238546209 * 1099511627776 := rfl
  have hBridge72 : (q11EdgeS004G014082Y * q11EdgeS004G014082P00AtanValue.hi) = N3.frac (8269357903133519634747421875) (9626967959635409548479561728) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (192539359192708190969591234560000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (9626967959635409548479561728 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (192539359192708190969591234560000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-109231006222254166575845976400473 : Int) * 9626967959635409548479561728 + (8269357903133519634747421875 : Int) * 192539359192708190969591234560000) * (192539359192708190969591234560000 : Int) = (56156151840416226119102461099527 : Int) * 192539359192708190969591234560000 * 9626967959635409548479561728 := rfl
  have hBridge77 : ((q11EdgeS004G014082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G014082P00LogValue.hi) - (1 : Rat))) + (q11EdgeS004G014082Y * q11EdgeS004G014082P00AtanValue.hi)) = N3.frac (56156151840416226119102461099527) (192539359192708190969591234560000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (6161259494166662111026919505920000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (320684259976 : Int) * 6161259494166662111026919505920000 ≤ (1796996858874822037583029086149073 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2874402480527728093646238565531648 rfl
  have hInt80 : (1796996858874822037583029086149073 : Int) * 1099511627776 < ((320684259976 : Int)+1) * 6161259494166662111026919505920000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3286857013638934017380680940388351 rfl
  have hBridge81 : (rdn ((q11EdgeS004G014082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G014082P00LogValue.lo) - (1 : Rat))) + (q11EdgeS004G014082Y * q11EdgeS004G014082P00AtanValue.lo))) = N3.frac (320684259976) 1099511627776 := root129_rdn_cert (320684259976 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (192539359192708190969591234560000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((320684259980 : Int)-1) * 192539359192708190969591234560000 < (56156151840416226119102461099527 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 147765891602058704670040839421951 rfl
  have hInt84 : (56156151840416226119102461099527 : Int) * 1099511627776 ≤ (320684259980 : Int) * 192539359192708190969591234560000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 44773467590649486299550395138048 rfl
  have hBridge85 : (rup ((q11EdgeS004G014082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G014082P00LogValue.hi) - (1 : Rat))) + (q11EdgeS004G014082Y * q11EdgeS004G014082P00AtanValue.hi))) = N3.frac (320684259980) 1099511627776 := root129_rup_cert (320684259980 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS004G014082P00.g.lo = N3.frac (40085532497) (137438953472) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (320684259976 : Int) * 137438953472 = (40085532497 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS004G014082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G014082P00LogValue.lo) - (1 : Rat))) + (q11EdgeS004G014082Y * q11EdgeS004G014082P00AtanValue.lo))) = q11EdgeS004G014082P00.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS004G014082P00.g.hi = N3.frac (80171064995) (274877906944) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (320684259980 : Int) * 274877906944 = (80171064995 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS004G014082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G014082P00LogValue.hi) - (1 : Rat))) + (q11EdgeS004G014082Y * q11EdgeS004G014082P00AtanValue.hi))) = q11EdgeS004G014082P00.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS004G014082P00.l.lo = N3.frac (767893896479) (1099511627776) := rfl
  have hInt97 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (767893896479 : Int) * 1099511627776 = (767893896479 : Int) * 1099511627776 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G014082P00LogValue.lo) = q11EdgeS004G014082P00.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS004G014082P00.l.hi = N3.frac (23996684265) (34359738368) := rfl
  have hInt102 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (23996684265 : Int) * 34359738368 = (23996684265 : Int) * 34359738368 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G014082P00LogValue.hi) = q11EdgeS004G014082P00.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS004G014082P00.a.lo = N3.frac (1330285445057) (1099511627776) := rfl
  have hInt107 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (1330285445057 : Int) * 1099511627776 = (1330285445057 : Int) * 1099511627776 := rfl
  have hBridge110 : q11EdgeS004G014082P00AtanValue.lo = q11EdgeS004G014082P00.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS004G014082P00.a.hi = N3.frac (1330285445059) (1099511627776) := rfl
  have hInt112 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (1330285445059 : Int) * 1099511627776 = (1330285445059 : Int) * 1099511627776 := rfl
  have hBridge115 : q11EdgeS004G014082P00AtanValue.hi = q11EdgeS004G014082P00.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS004G014082P00_exact : edge (q11EdgeS004G014082X - pinnedEdge 0) q11EdgeS004G014082Y = q11EdgeS004G014082P00 := by
  rw [q11EdgeS004G014082P00U_exact]
  exact q11EdgeS004G014082P00AtU_exact

end Li2Lean.P0.Q11Data
end
