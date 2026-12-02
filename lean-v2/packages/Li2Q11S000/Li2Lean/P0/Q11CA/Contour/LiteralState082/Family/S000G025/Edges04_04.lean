/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S000G025.Coordinates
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
def q11EdgeS000G025082P04U : Rat := ((8280277814320614054499 : Rat) / 5001913114507205005000)
def q11EdgeS000G025082P04LogArgument : Rat := ((68613163501266334314354606542314287742141001 : Rat) / 25019134805079167728249128057097050025000000)
def q11EdgeS000G025082P04AtanArgument : Rat := ((8280277814320614054499 : Rat) / 223970576050000000000)
theorem q11EdgeS000G025082P04U_exact : q11EdgeS000G025082X - pinnedEdge 4 = q11EdgeS000G025082P04U := by
  have hBridge1 : q11EdgeS000G025082X = N3.frac (12031712650201017808249) (5001913114507205005000) := rfl
  have hBridge2 : pinnedEdge 4 = N3.frac (24) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (5001913114507205005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (5001913114507205005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((12031712650201017808249 : Int) * 32 - (24 : Int) * 5001913114507205005000) * (5001913114507205005000 : Int) = (8280277814320614054499 : Int) * 5001913114507205005000 * 32 := rfl
  have hBridge7 : (q11EdgeS000G025082X - pinnedEdge 4) = N3.frac (8280277814320614054499) (5001913114507205005000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS000G025082P04U = N3.frac (8280277814320614054499) (5001913114507205005000) := rfl
  have hInt9 : (5001913114507205005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (5001913114507205005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (8280277814320614054499 : Int) * 5001913114507205005000 = (8280277814320614054499 : Int) * 5001913114507205005000 := rfl
  have hBridge12 : (q11EdgeS000G025082X - pinnedEdge 4) = q11EdgeS000G025082P04U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS000G025082P04LogArgument_exact : q11EdgeS000G025082P04U ^ 2 + q11EdgeS000G025082Y ^ 2 = q11EdgeS000G025082P04LogArgument := by
  have hBridge1 : q11EdgeS000G025082P04U = N3.frac (8280277814320614054499) (5001913114507205005000) := rfl
  have hInt2 : (5001913114507205005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (5001913114507205005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (25019134805079167728249128057097050025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (8280277814320614054499 : Int) * (8280277814320614054499 : Int) * (25019134805079167728249128057097050025000000 : Int) = (68563000682330165480752106542314287742141001 : Int) * 5001913114507205005000 * 5001913114507205005000 := rfl
  have hBridge6 : (q11EdgeS000G025082P04U * q11EdgeS000G025082P04U) = N3.frac (68563000682330165480752106542314287742141001) (25019134805079167728249128057097050025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G025082P04U ^ 2) = (q11EdgeS000G025082P04U * q11EdgeS000G025082P04U) := pow_two q11EdgeS000G025082P04U
  have hBridge8 : (q11EdgeS000G025082P04U ^ 2) = N3.frac (68563000682330165480752106542314287742141001) (25019134805079167728249128057097050025000000) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G025082Y = N3.frac (44794115210000000) (1000382622901441001) := rfl
  have hInt10 : (1000382622901441001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1000382622901441001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1000765392203166709129965122283882001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (44794115210000000 : Int) * (44794115210000000 : Int) * (1000765392203166709129965122283882001 : Int) = (2006512757446753344100000000000000 : Int) * 1000382622901441001 * 1000382622901441001 := rfl
  have hBridge14 : (q11EdgeS000G025082Y * q11EdgeS000G025082Y) = N3.frac (2006512757446753344100000000000000) (1000765392203166709129965122283882001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS000G025082Y ^ 2) = (q11EdgeS000G025082Y * q11EdgeS000G025082Y) := pow_two q11EdgeS000G025082Y
  have hBridge16 : (q11EdgeS000G025082Y ^ 2) = N3.frac (2006512757446753344100000000000000) (1000765392203166709129965122283882001) := hBridge15.trans hBridge14
  have hInt17 : (25019134805079167728249128057097050025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1000765392203166709129965122283882001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (25019134805079167728249128057097050025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((68563000682330165480752106542314287742141001 : Int) * 1000765392203166709129965122283882001 + (2006512757446753344100000000000000 : Int) * 25019134805079167728249128057097050025000000) * (25019134805079167728249128057097050025000000 : Int) = (68613163501266334314354606542314287742141001 : Int) * 25019134805079167728249128057097050025000000 * 1000765392203166709129965122283882001 := rfl
  have hBridge21 : ((q11EdgeS000G025082P04U ^ 2) + (q11EdgeS000G025082Y ^ 2)) = N3.frac (68613163501266334314354606542314287742141001) (25019134805079167728249128057097050025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS000G025082P04LogArgument = N3.frac (68613163501266334314354606542314287742141001) (25019134805079167728249128057097050025000000) := rfl
  have hInt23 : (25019134805079167728249128057097050025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (25019134805079167728249128057097050025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (68613163501266334314354606542314287742141001 : Int) * 25019134805079167728249128057097050025000000 = (68613163501266334314354606542314287742141001 : Int) * 25019134805079167728249128057097050025000000 := rfl
  have hBridge26 : ((q11EdgeS000G025082P04U ^ 2) + (q11EdgeS000G025082Y ^ 2)) = q11EdgeS000G025082P04LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS000G025082P04AtanArgument_exact : q11EdgeS000G025082P04U / q11EdgeS000G025082Y = q11EdgeS000G025082P04AtanArgument := by
  have hBridge1 : q11EdgeS000G025082P04U = N3.frac (8280277814320614054499) (5001913114507205005000) := rfl
  have hBridge2 : q11EdgeS000G025082Y = N3.frac (44794115210000000) (1000382622901441001) := rfl
  have hInt3 : (5001913114507205005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1000382622901441001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (223970576050000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (44794115210000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8280277814320614054499 : Int) * 1000382622901441001 * (223970576050000000000 : Int) = (8280277814320614054499 : Int) * 5001913114507205005000 * (44794115210000000 : Int) := rfl
  have hBridge8 : (q11EdgeS000G025082P04U / q11EdgeS000G025082Y) = N3.frac (8280277814320614054499) (223970576050000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS000G025082P04AtanArgument = N3.frac (8280277814320614054499) (223970576050000000000) := rfl
  have hInt10 : (223970576050000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (223970576050000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (8280277814320614054499 : Int) * 223970576050000000000 = (8280277814320614054499 : Int) * 223970576050000000000 := rfl
  have hBridge13 : (q11EdgeS000G025082P04U / q11EdgeS000G025082Y) = q11EdgeS000G025082P04AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS000G025082P04LogK : Int := 2
def q11EdgeS000G025082P04LogDown : Rat := ((1472329557 : Rat) / 2147483648)
def q11EdgeS000G025082P04LogUp : Rat := ((753832733185 : Rat) / 1099511627776)
def q11EdgeS000G025082P04LogY : Rat := ((-675154091 : Rat) / 3619813205)
theorem q11EdgeS000G025082P04LogK_exact : logRed q11EdgeS000G025082P04LogArgument = q11EdgeS000G025082P04LogK := by
  have hBridge1 : q11EdgeS000G025082P04LogArgument = N3.frac (68613163501266334314354606542314287742141001) (25019134805079167728249128057097050025000000) := rfl
  have hInt2 : (25019134805079167728249128057097050025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (-617528886456849476705954324110442486140999 : Int) * 68613163501266334314354606542314287742141001 + (1693528204844918660185347181737981137602905 : Int) * 25019134805079167728249128057097050025000000 = 1 := rfl
  have hBridge4 : q11EdgeS000G025082P04LogArgument.num = (68613163501266334314354606542314287742141001 : Int) ∧ q11EdgeS000G025082P04LogArgument.den = (25019134805079167728249128057097050025000000 : Nat) := N3.canonical hInt2 (-617528886456849476705954324110442486140999) (1693528204844918660185347181737981137602905) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 145 ≤ 68613163501266334314354606542314287742141001 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (68613163501266334314354606542314287742141001 : Nat) < 2 ^ (145 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 68613163501266334314354606542314287742141001 = 145 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 144 ≤ 25019134805079167728249128057097050025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (25019134805079167728249128057097050025000000 : Nat) < 2 ^ (144 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 25019134805079167728249128057097050025000000 = 144 := N3.log2 hInt8 hInt9
  have hBridge11 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt12 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt13 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge14 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (1 : Int) = (2 : Rat) := hBridge14
  have hBridge16 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge15.trans hBridge11
  have hInt17 : (25019134805079167728249128057097050025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (50038269610158335456498256114194100050000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (68613163501266334314354606542314287742141001 : Int) * 1 * (50038269610158335456498256114194100050000000 : Int) = (68613163501266334314354606542314287742141001 : Int) * 25019134805079167728249128057097050025000000 * (2 : Int) := rfl
  have hBridge22 : (q11EdgeS000G025082P04LogArgument / pow2z (1 : Int)) = N3.frac (68613163501266334314354606542314287742141001) (50038269610158335456498256114194100050000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt40 : 0 < (50038269610158335456498256114194100050000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 50038269610158335456498256114194100049999999 rfl
  have hInt41 : (4 : Int) * 50038269610158335456498256114194100050000000 < (68613163501266334314354606542314287742141001 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5686412063165661117070795170166463026423002 rfl
  have hBridge42 : ((4 : Rat) / (3 : Rat)) < (q11EdgeS000G025082P04LogArgument / pow2z (1 : Int)) := by simpa only [hBridge30, hBridge22] using N3.lt hInt39 hInt40 hInt41
  have hInt43 : (145 : Int) - 144 = 1 := rfl
  have he : (Nat.log2 q11EdgeS000G025082P04LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS000G025082P04LogArgument.den : Int) = 1 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 68613163501266334314354606542314287742141001 : Int) - (Nat.log2 25019134805079167728249128057097050025000000 : Int)) = 1
    rw [hBridge7, hBridge10]
    exact hInt43
  exact root129_logRed_upper q11EdgeS000G025082P04LogArgument (1) he hBridge42
theorem q11EdgeS000G025082P04LogDown_exact : rdn (q11EdgeS000G025082P04LogArgument / pow2z q11EdgeS000G025082P04LogK) = q11EdgeS000G025082P04LogDown := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS000G025082P04LogK = pow2z (2 : Int) := by simp only [q11EdgeS000G025082P04LogK]
  have hBridge8 : pow2z q11EdgeS000G025082P04LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G025082P04LogArgument = N3.frac (68613163501266334314354606542314287742141001) (25019134805079167728249128057097050025000000) := rfl
  have hInt10 : (25019134805079167728249128057097050025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (100076539220316670912996512228388200100000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (68613163501266334314354606542314287742141001 : Int) * 1 * (100076539220316670912996512228388200100000000 : Int) = (68613163501266334314354606542314287742141001 : Int) * 25019134805079167728249128057097050025000000 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS000G025082P04LogArgument / pow2z q11EdgeS000G025082P04LogK) = N3.frac (68613163501266334314354606542314287742141001) (100076539220316670912996512228388200100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (100076539220316670912996512228388200100000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (753832733184 : Int) * 100076539220316670912996512228388200100000000 ≤ (68613163501266334314354606542314287742141001 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 91090302940604841638846221186193642420043776 rfl
  have hInt18 : (68613163501266334314354606542314287742141001 : Int) * 1099511627776 < ((753832733184 : Int)+1) * 100076539220316670912996512228388200100000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 8986236279711829274150291042194557679956223 rfl
  have hBridge19 : (rdn (q11EdgeS000G025082P04LogArgument / pow2z q11EdgeS000G025082P04LogK)) = N3.frac (753832733184) 1099511627776 := root129_rdn_cert (753832733184 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS000G025082P04LogDown = N3.frac (1472329557) (2147483648) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (2147483648 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (753832733184 : Int) * 2147483648 = (1472329557 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS000G025082P04LogArgument / pow2z q11EdgeS000G025082P04LogK)) = q11EdgeS000G025082P04LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS000G025082P04LogUp_exact : rup (q11EdgeS000G025082P04LogArgument / pow2z q11EdgeS000G025082P04LogK) = q11EdgeS000G025082P04LogUp := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS000G025082P04LogK = pow2z (2 : Int) := by simp only [q11EdgeS000G025082P04LogK]
  have hBridge8 : pow2z q11EdgeS000G025082P04LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G025082P04LogArgument = N3.frac (68613163501266334314354606542314287742141001) (25019134805079167728249128057097050025000000) := rfl
  have hInt10 : (25019134805079167728249128057097050025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (100076539220316670912996512228388200100000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (68613163501266334314354606542314287742141001 : Int) * 1 * (100076539220316670912996512228388200100000000 : Int) = (68613163501266334314354606542314287742141001 : Int) * 25019134805079167728249128057097050025000000 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS000G025082P04LogArgument / pow2z q11EdgeS000G025082P04LogK) = N3.frac (68613163501266334314354606542314287742141001) (100076539220316670912996512228388200100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (100076539220316670912996512228388200100000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((753832733185 : Int)-1) * 100076539220316670912996512228388200100000000 < (68613163501266334314354606542314287742141001 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 91090302940604841638846221186193642420043775 rfl
  have hInt18 : (68613163501266334314354606542314287742141001 : Int) * 1099511627776 ≤ (753832733185 : Int) * 100076539220316670912996512228388200100000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 8986236279711829274150291042194557679956224 rfl
  have hBridge19 : (rup (q11EdgeS000G025082P04LogArgument / pow2z q11EdgeS000G025082P04LogK)) = N3.frac (753832733185) 1099511627776 := root129_rup_cert (753832733185 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS000G025082P04LogUp = N3.frac (753832733185) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (753832733185 : Int) * 1099511627776 = (753832733185 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS000G025082P04LogArgument / pow2z q11EdgeS000G025082P04LogK)) = q11EdgeS000G025082P04LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS000G025082P04LogY_exact : logCoordinate q11EdgeS000G025082P04LogDown = q11EdgeS000G025082P04LogY := by
  have hBridge1 : q11EdgeS000G025082P04LogDown = N3.frac (1472329557) (2147483648) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (2147483648 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2147483648 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((1472329557 : Int) * 1 - (1 : Int) * 2147483648) * (2147483648 : Int) = (-675154091 : Int) * 2147483648 * 1 := rfl
  have hBridge7 : (q11EdgeS000G025082P04LogDown - (1 : Rat)) = N3.frac (-675154091) (2147483648) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (2147483648 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (2147483648 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((1472329557 : Int) * 1 + (1 : Int) * 2147483648) * (2147483648 : Int) = (3619813205 : Int) * 2147483648 * 1 := rfl
  have hBridge13 : (q11EdgeS000G025082P04LogDown + (1 : Rat)) = N3.frac (3619813205) (2147483648) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (2147483648 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (2147483648 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3619813205 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (3619813205 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-675154091 : Int) * 2147483648 * (3619813205 : Int) = (-675154091 : Int) * 2147483648 * (3619813205 : Int) := rfl
  have hBridge19 : ((q11EdgeS000G025082P04LogDown - (1 : Rat)) / (q11EdgeS000G025082P04LogDown + (1 : Rat))) = N3.frac (-675154091) (3619813205) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS000G025082P04LogDown = ((q11EdgeS000G025082P04LogDown - (1 : Rat)) / (q11EdgeS000G025082P04LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS000G025082P04LogDown = N3.frac (-675154091) (3619813205) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS000G025082P04LogY = N3.frac (-675154091) (3619813205) := rfl
  have hInt23 : (3619813205 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (3619813205 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-675154091 : Int) * 3619813205 = (-675154091 : Int) * 3619813205 := rfl
  have hBridge26 : logCoordinate q11EdgeS000G025082P04LogDown = q11EdgeS000G025082P04LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS000G025082P04LogH0 : Rat := ((270837339585896883300263188643034783150516551132851228286798988440306270365258935361374283115772188 : Rat) / 267667001979011644317547758050128405786371488832746914818371728773769480465584475812678827080078125)
def q11EdgeS000G025082P04LogH1 : Rat := ((6955041172582498966853411810232017141278864390123144521240291479687239792011623 : Rat) / 20427843151576340161335978301355924328050073867003679692099531883428182520703125)
def q11EdgeS000G025082P04LogH2 : Rat := ((319766465257763178051484150430809033555260833387552607927008 : Rat) / 1559014644091711893199549145595875082232413995576623278328125)
def q11EdgeS000G025082P04LogH3 : Rat := ((17470292026705786723602446070059705857343 : Rat) / 118981071200600659795561969064914802233125)
def q11EdgeS000G025082P04LogH4 : Rat := ((148236021449362418804 : Rat) / 1297201716270144830475)
def q11EdgeS000G025082P04LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS000G025082P04LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS000G025082P04LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS000G025082P04LogP1 : Rat := ((455833046594036281 : Rat) / 13103047639092372025)
def q11EdgeS000G025082P04LogP2 : Rat := ((207783766367200851158362955144310961 : Rat) / 171689857432324184409180330541002600625)
def q11EdgeS000G025082P04LogP3 : Rat := ((94714707255944614302254088219141106845913507579976041 : Rat) / 2249660381084721346608296025390873134534507930124997515625)
def q11EdgeS000G025082P04LogP4 : Rat := ((43174093565739507599016699520974234720128702937694667466525163464743521 : Rat) / 29477407145131803984611801300657899463275719865806175601875226383013250390625)
def q11EdgeS000G025082P04LogP5 : Rat := ((19680178604007018968737854856403545740329240062084839023685183273128252883708281833685401 : Rat) / 386243870099583902334123748990084279634013692399346197429107833728383088694927093524789072265625)
def q11EdgeS000G025082P04LogP6 : Rat := ((8970875770579287369239656400785811422830353887163934764623170116571918647011544462740874972943782134033681 : Rat) / 5060971830222253674786482295054357691964284686117385541011753987543671082156446089965624664179347191412422119140625)
theorem q11EdgeS000G025082P04LogH6_exact : hsum (q11EdgeS000G025082P04LogY ^ 2) 6 0 = q11EdgeS000G025082P04LogH6 := by
  have hBridge1 : q11EdgeS000G025082P04LogY = N3.frac (-675154091) (3619813205) := rfl
  have hInt2 : (3619813205 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (3619813205 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (13103047639092372025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-675154091 : Int) * (-675154091 : Int) * (13103047639092372025 : Int) = (455833046594036281 : Int) * 3619813205 * 3619813205 := rfl
  have hBridge6 : (q11EdgeS000G025082P04LogY * q11EdgeS000G025082P04LogY) = N3.frac (455833046594036281) (13103047639092372025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G025082P04LogY ^ 2) = (q11EdgeS000G025082P04LogY * q11EdgeS000G025082P04LogY) := pow_two q11EdgeS000G025082P04LogY
  have hBridge8 : (q11EdgeS000G025082P04LogY ^ 2) = N3.frac (455833046594036281) (13103047639092372025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G025082P04LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS000G025082P04LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS000G025082P04LogH5_exact : hsum (q11EdgeS000G025082P04LogY ^ 2) 5 1 = q11EdgeS000G025082P04LogH5 := by
  have hBridge1 : q11EdgeS000G025082P04LogY = N3.frac (-675154091) (3619813205) := rfl
  have hInt2 : (3619813205 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (3619813205 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (13103047639092372025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-675154091 : Int) * (-675154091 : Int) * (13103047639092372025 : Int) = (455833046594036281 : Int) * 3619813205 * 3619813205 := rfl
  have hBridge6 : (q11EdgeS000G025082P04LogY * q11EdgeS000G025082P04LogY) = N3.frac (455833046594036281) (13103047639092372025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G025082P04LogY ^ 2) = (q11EdgeS000G025082P04LogY * q11EdgeS000G025082P04LogY) := pow_two q11EdgeS000G025082P04LogY
  have hBridge8 : (q11EdgeS000G025082P04LogY ^ 2) = N3.frac (455833046594036281) (13103047639092372025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G025082P04LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G025082P04LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (13103047639092372025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (455833046594036281 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 13103047639092372025 * 1 := rfl
  have hBridge23 : ((q11EdgeS000G025082P04LogY ^ 2) * q11EdgeS000G025082P04LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS000G025082P04LogY ^ 2) * q11EdgeS000G025082P04LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS000G025082P04LogY ^ 2) * q11EdgeS000G025082P04LogH6)) = q11EdgeS000G025082P04LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G025082P04LogY ^ 2) 5 0 q11EdgeS000G025082P04LogH6 q11EdgeS000G025082P04LogH5 q11EdgeS000G025082P04LogH6_exact hBridge32
theorem q11EdgeS000G025082P04LogH4_exact : hsum (q11EdgeS000G025082P04LogY ^ 2) 4 2 = q11EdgeS000G025082P04LogH4 := by
  have hBridge1 : q11EdgeS000G025082P04LogY = N3.frac (-675154091) (3619813205) := rfl
  have hInt2 : (3619813205 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (3619813205 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (13103047639092372025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-675154091 : Int) * (-675154091 : Int) * (13103047639092372025 : Int) = (455833046594036281 : Int) * 3619813205 * 3619813205 := rfl
  have hBridge6 : (q11EdgeS000G025082P04LogY * q11EdgeS000G025082P04LogY) = N3.frac (455833046594036281) (13103047639092372025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G025082P04LogY ^ 2) = (q11EdgeS000G025082P04LogY * q11EdgeS000G025082P04LogY) := pow_two q11EdgeS000G025082P04LogY
  have hBridge8 : (q11EdgeS000G025082P04LogY ^ 2) = N3.frac (455833046594036281) (13103047639092372025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G025082P04LogH4 = N3.frac (148236021449362418804) (1297201716270144830475) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G025082P04LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (13103047639092372025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (144133524030016092275 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (455833046594036281 : Int) * (1 : Int) * (144133524030016092275 : Int) = (455833046594036281 : Int) * 13103047639092372025 * 11 := rfl
  have hBridge23 : ((q11EdgeS000G025082P04LogY ^ 2) * q11EdgeS000G025082P04LogH5) = N3.frac (455833046594036281) (144133524030016092275) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (144133524030016092275 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1297201716270144830475 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 144133524030016092275 + (455833046594036281 : Int) * 9) * (1297201716270144830475 : Int) = (148236021449362418804 : Int) * 9 * 144133524030016092275 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS000G025082P04LogY ^ 2) * q11EdgeS000G025082P04LogH5)) = N3.frac (148236021449362418804) (1297201716270144830475) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1297201716270144830475 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1297201716270144830475 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (148236021449362418804 : Int) * 1297201716270144830475 = (148236021449362418804 : Int) * 1297201716270144830475 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS000G025082P04LogY ^ 2) * q11EdgeS000G025082P04LogH5)) = q11EdgeS000G025082P04LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G025082P04LogY ^ 2) 4 1 q11EdgeS000G025082P04LogH5 q11EdgeS000G025082P04LogH4 q11EdgeS000G025082P04LogH5_exact hBridge32
theorem q11EdgeS000G025082P04LogH3_exact : hsum (q11EdgeS000G025082P04LogY ^ 2) 3 3 = q11EdgeS000G025082P04LogH3 := by
  have hBridge1 : q11EdgeS000G025082P04LogY = N3.frac (-675154091) (3619813205) := rfl
  have hInt2 : (3619813205 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (3619813205 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (13103047639092372025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-675154091 : Int) * (-675154091 : Int) * (13103047639092372025 : Int) = (455833046594036281 : Int) * 3619813205 * 3619813205 := rfl
  have hBridge6 : (q11EdgeS000G025082P04LogY * q11EdgeS000G025082P04LogY) = N3.frac (455833046594036281) (13103047639092372025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G025082P04LogY ^ 2) = (q11EdgeS000G025082P04LogY * q11EdgeS000G025082P04LogY) := pow_two q11EdgeS000G025082P04LogY
  have hBridge8 : (q11EdgeS000G025082P04LogY ^ 2) = N3.frac (455833046594036281) (13103047639092372025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G025082P04LogH3 = N3.frac (17470292026705786723602446070059705857343) (118981071200600659795561969064914802233125) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G025082P04LogH4 = N3.frac (148236021449362418804) (1297201716270144830475) := rfl
  have hInt19 : (13103047639092372025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1297201716270144830475 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (16997295885800094256508852723559257461875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (455833046594036281 : Int) * (148236021449362418804 : Int) * (16997295885800094256508852723559257461875 : Int) = (67570877272241781013370478071492627924 : Int) * 13103047639092372025 * 1297201716270144830475 := rfl
  have hBridge23 : ((q11EdgeS000G025082P04LogY ^ 2) * q11EdgeS000G025082P04LogH4) = N3.frac (67570877272241781013370478071492627924) (16997295885800094256508852723559257461875) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (16997295885800094256508852723559257461875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (118981071200600659795561969064914802233125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 16997295885800094256508852723559257461875 + (67570877272241781013370478071492627924 : Int) * 7) * (118981071200600659795561969064914802233125 : Int) = (17470292026705786723602446070059705857343 : Int) * 7 * 16997295885800094256508852723559257461875 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS000G025082P04LogY ^ 2) * q11EdgeS000G025082P04LogH4)) = N3.frac (17470292026705786723602446070059705857343) (118981071200600659795561969064914802233125) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (118981071200600659795561969064914802233125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (118981071200600659795561969064914802233125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (17470292026705786723602446070059705857343 : Int) * 118981071200600659795561969064914802233125 = (17470292026705786723602446070059705857343 : Int) * 118981071200600659795561969064914802233125 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS000G025082P04LogY ^ 2) * q11EdgeS000G025082P04LogH4)) = q11EdgeS000G025082P04LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G025082P04LogY ^ 2) 3 2 q11EdgeS000G025082P04LogH4 q11EdgeS000G025082P04LogH3 q11EdgeS000G025082P04LogH4_exact hBridge32
theorem q11EdgeS000G025082P04LogH2_exact : hsum (q11EdgeS000G025082P04LogY ^ 2) 2 4 = q11EdgeS000G025082P04LogH2 := by
  have hBridge1 : q11EdgeS000G025082P04LogY = N3.frac (-675154091) (3619813205) := rfl
  have hInt2 : (3619813205 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (3619813205 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (13103047639092372025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-675154091 : Int) * (-675154091 : Int) * (13103047639092372025 : Int) = (455833046594036281 : Int) * 3619813205 * 3619813205 := rfl
  have hBridge6 : (q11EdgeS000G025082P04LogY * q11EdgeS000G025082P04LogY) = N3.frac (455833046594036281) (13103047639092372025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G025082P04LogY ^ 2) = (q11EdgeS000G025082P04LogY * q11EdgeS000G025082P04LogY) := pow_two q11EdgeS000G025082P04LogY
  have hBridge8 : (q11EdgeS000G025082P04LogY ^ 2) = N3.frac (455833046594036281) (13103047639092372025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G025082P04LogH2 = N3.frac (319766465257763178051484150430809033555260833387552607927008) (1559014644091711893199549145595875082232413995576623278328125) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G025082P04LogH3 = N3.frac (17470292026705786723602446070059705857343) (118981071200600659795561969064914802233125) := rfl
  have hInt19 : (13103047639092372025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (118981071200600659795561969064914802233125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1559014644091711893199549145595875082232413995576623278328125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (455833046594036281 : Int) * (17470292026705786723602446070059705857343 : Int) * (1559014644091711893199549145595875082232413995576623278328125 : Int) = (7963536439420799411574321311634017108778034272227952261383 : Int) * 13103047639092372025 * 118981071200600659795561969064914802233125 := rfl
  have hBridge23 : ((q11EdgeS000G025082P04LogY ^ 2) * q11EdgeS000G025082P04LogH3) = N3.frac (7963536439420799411574321311634017108778034272227952261383) (1559014644091711893199549145595875082232413995576623278328125) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1559014644091711893199549145595875082232413995576623278328125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1559014644091711893199549145595875082232413995576623278328125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1559014644091711893199549145595875082232413995576623278328125 + (7963536439420799411574321311634017108778034272227952261383 : Int) * 5) * (1559014644091711893199549145595875082232413995576623278328125 : Int) = (319766465257763178051484150430809033555260833387552607927008 : Int) * 5 * 1559014644091711893199549145595875082232413995576623278328125 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS000G025082P04LogY ^ 2) * q11EdgeS000G025082P04LogH3)) = N3.frac (319766465257763178051484150430809033555260833387552607927008) (1559014644091711893199549145595875082232413995576623278328125) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1559014644091711893199549145595875082232413995576623278328125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1559014644091711893199549145595875082232413995576623278328125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (319766465257763178051484150430809033555260833387552607927008 : Int) * 1559014644091711893199549145595875082232413995576623278328125 = (319766465257763178051484150430809033555260833387552607927008 : Int) * 1559014644091711893199549145595875082232413995576623278328125 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS000G025082P04LogY ^ 2) * q11EdgeS000G025082P04LogH3)) = q11EdgeS000G025082P04LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G025082P04LogY ^ 2) 2 3 q11EdgeS000G025082P04LogH3 q11EdgeS000G025082P04LogH2 q11EdgeS000G025082P04LogH3_exact hBridge32
theorem q11EdgeS000G025082P04LogH1_exact : hsum (q11EdgeS000G025082P04LogY ^ 2) 1 5 = q11EdgeS000G025082P04LogH1 := by
  have hBridge1 : q11EdgeS000G025082P04LogY = N3.frac (-675154091) (3619813205) := rfl
  have hInt2 : (3619813205 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (3619813205 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (13103047639092372025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-675154091 : Int) * (-675154091 : Int) * (13103047639092372025 : Int) = (455833046594036281 : Int) * 3619813205 * 3619813205 := rfl
  have hBridge6 : (q11EdgeS000G025082P04LogY * q11EdgeS000G025082P04LogY) = N3.frac (455833046594036281) (13103047639092372025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G025082P04LogY ^ 2) = (q11EdgeS000G025082P04LogY * q11EdgeS000G025082P04LogY) := pow_two q11EdgeS000G025082P04LogY
  have hBridge8 : (q11EdgeS000G025082P04LogY ^ 2) = N3.frac (455833046594036281) (13103047639092372025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G025082P04LogH1 = N3.frac (6955041172582498966853411810232017141278864390123144521240291479687239792011623) (20427843151576340161335978301355924328050073867003679692099531883428182520703125) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G025082P04LogH2 = N3.frac (319766465257763178051484150430809033555260833387552607927008) (1559014644091711893199549145595875082232413995576623278328125) := rfl
  have hInt19 : (13103047639092372025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1559014644091711893199549145595875082232413995576623278328125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (20427843151576340161335978301355924328050073867003679692099531883428182520703125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (455833046594036281 : Int) * (319766465257763178051484150430809033555260833387552607927008 : Int) * (20427843151576340161335978301355924328050073867003679692099531883428182520703125 : Int) = (145760122057052246408085709780042365262173101121917957207114185211178951777248 : Int) * 13103047639092372025 * 1559014644091711893199549145595875082232413995576623278328125 := rfl
  have hBridge23 : ((q11EdgeS000G025082P04LogY ^ 2) * q11EdgeS000G025082P04LogH2) = N3.frac (145760122057052246408085709780042365262173101121917957207114185211178951777248) (20427843151576340161335978301355924328050073867003679692099531883428182520703125) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (20427843151576340161335978301355924328050073867003679692099531883428182520703125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (20427843151576340161335978301355924328050073867003679692099531883428182520703125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 20427843151576340161335978301355924328050073867003679692099531883428182520703125 + (145760122057052246408085709780042365262173101121917957207114185211178951777248 : Int) * 3) * (20427843151576340161335978301355924328050073867003679692099531883428182520703125 : Int) = (6955041172582498966853411810232017141278864390123144521240291479687239792011623 : Int) * 3 * 20427843151576340161335978301355924328050073867003679692099531883428182520703125 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS000G025082P04LogY ^ 2) * q11EdgeS000G025082P04LogH2)) = N3.frac (6955041172582498966853411810232017141278864390123144521240291479687239792011623) (20427843151576340161335978301355924328050073867003679692099531883428182520703125) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (20427843151576340161335978301355924328050073867003679692099531883428182520703125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (20427843151576340161335978301355924328050073867003679692099531883428182520703125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (6955041172582498966853411810232017141278864390123144521240291479687239792011623 : Int) * 20427843151576340161335978301355924328050073867003679692099531883428182520703125 = (6955041172582498966853411810232017141278864390123144521240291479687239792011623 : Int) * 20427843151576340161335978301355924328050073867003679692099531883428182520703125 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS000G025082P04LogY ^ 2) * q11EdgeS000G025082P04LogH2)) = q11EdgeS000G025082P04LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G025082P04LogY ^ 2) 1 4 q11EdgeS000G025082P04LogH2 q11EdgeS000G025082P04LogH1 q11EdgeS000G025082P04LogH2_exact hBridge32
theorem q11EdgeS000G025082P04LogH0_exact : hsum (q11EdgeS000G025082P04LogY ^ 2) 0 6 = q11EdgeS000G025082P04LogH0 := by
  have hBridge1 : q11EdgeS000G025082P04LogY = N3.frac (-675154091) (3619813205) := rfl
  have hInt2 : (3619813205 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (3619813205 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (13103047639092372025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-675154091 : Int) * (-675154091 : Int) * (13103047639092372025 : Int) = (455833046594036281 : Int) * 3619813205 * 3619813205 := rfl
  have hBridge6 : (q11EdgeS000G025082P04LogY * q11EdgeS000G025082P04LogY) = N3.frac (455833046594036281) (13103047639092372025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G025082P04LogY ^ 2) = (q11EdgeS000G025082P04LogY * q11EdgeS000G025082P04LogY) := pow_two q11EdgeS000G025082P04LogY
  have hBridge8 : (q11EdgeS000G025082P04LogY ^ 2) = N3.frac (455833046594036281) (13103047639092372025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G025082P04LogH0 = N3.frac (270837339585896883300263188643034783150516551132851228286798988440306270365258935361374283115772188) (267667001979011644317547758050128405786371488832746914818371728773769480465584475812678827080078125) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G025082P04LogH1 = N3.frac (6955041172582498966853411810232017141278864390123144521240291479687239792011623) (20427843151576340161335978301355924328050073867003679692099531883428182520703125) := rfl
  have hInt19 : (13103047639092372025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (20427843151576340161335978301355924328050073867003679692099531883428182520703125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (267667001979011644317547758050128405786371488832746914818371728773769480465584475812678827080078125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (455833046594036281 : Int) * (6955041172582498966853411810232017141278864390123144521240291479687239792011623 : Int) * (267667001979011644317547758050128405786371488832746914818371728773769480465584475812678827080078125 : Int) = (3170337606885238982715430592906377364145062300104313468427259666536789899674459548695456035694063 : Int) * 13103047639092372025 * 20427843151576340161335978301355924328050073867003679692099531883428182520703125 := rfl
  have hBridge23 : ((q11EdgeS000G025082P04LogY ^ 2) * q11EdgeS000G025082P04LogH1) = N3.frac (3170337606885238982715430592906377364145062300104313468427259666536789899674459548695456035694063) (267667001979011644317547758050128405786371488832746914818371728773769480465584475812678827080078125) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (267667001979011644317547758050128405786371488832746914818371728773769480465584475812678827080078125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (267667001979011644317547758050128405786371488832746914818371728773769480465584475812678827080078125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 267667001979011644317547758050128405786371488832746914818371728773769480465584475812678827080078125 + (3170337606885238982715430592906377364145062300104313468427259666536789899674459548695456035694063 : Int) * 1) * (267667001979011644317547758050128405786371488832746914818371728773769480465584475812678827080078125 : Int) = (270837339585896883300263188643034783150516551132851228286798988440306270365258935361374283115772188 : Int) * 1 * 267667001979011644317547758050128405786371488832746914818371728773769480465584475812678827080078125 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS000G025082P04LogY ^ 2) * q11EdgeS000G025082P04LogH1)) = N3.frac (270837339585896883300263188643034783150516551132851228286798988440306270365258935361374283115772188) (267667001979011644317547758050128405786371488832746914818371728773769480465584475812678827080078125) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (267667001979011644317547758050128405786371488832746914818371728773769480465584475812678827080078125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (267667001979011644317547758050128405786371488832746914818371728773769480465584475812678827080078125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (270837339585896883300263188643034783150516551132851228286798988440306270365258935361374283115772188 : Int) * 267667001979011644317547758050128405786371488832746914818371728773769480465584475812678827080078125 = (270837339585896883300263188643034783150516551132851228286798988440306270365258935361374283115772188 : Int) * 267667001979011644317547758050128405786371488832746914818371728773769480465584475812678827080078125 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS000G025082P04LogY ^ 2) * q11EdgeS000G025082P04LogH1)) = q11EdgeS000G025082P04LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G025082P04LogY ^ 2) 0 5 q11EdgeS000G025082P04LogH1 q11EdgeS000G025082P04LogH0 q11EdgeS000G025082P04LogH1_exact hBridge32
theorem q11EdgeS000G025082P04LogP0_exact : (q11EdgeS000G025082P04LogY ^ 2) ^ (0 : Nat) = q11EdgeS000G025082P04LogP0 := by
  have hBridge1 : q11EdgeS000G025082P04LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS000G025082P04LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS000G025082P04LogP1_exact : (q11EdgeS000G025082P04LogY ^ 2) ^ (1 : Nat) = q11EdgeS000G025082P04LogP1 := by
  have hBridge1 : q11EdgeS000G025082P04LogP1 = N3.frac (455833046594036281) (13103047639092372025) := rfl
  have hBridge2 : q11EdgeS000G025082P04LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS000G025082P04LogY = N3.frac (-675154091) (3619813205) := rfl
  have hInt4 : (3619813205 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (3619813205 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (13103047639092372025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-675154091 : Int) * (-675154091 : Int) * (13103047639092372025 : Int) = (455833046594036281 : Int) * 3619813205 * 3619813205 := rfl
  have hBridge8 : (q11EdgeS000G025082P04LogY * q11EdgeS000G025082P04LogY) = N3.frac (455833046594036281) (13103047639092372025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G025082P04LogY ^ 2) = (q11EdgeS000G025082P04LogY * q11EdgeS000G025082P04LogY) := pow_two q11EdgeS000G025082P04LogY
  have hBridge10 : (q11EdgeS000G025082P04LogY ^ 2) = N3.frac (455833046594036281) (13103047639092372025) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (13103047639092372025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (13103047639092372025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (455833046594036281 : Int) * (13103047639092372025 : Int) = (455833046594036281 : Int) * 1 * 13103047639092372025 := rfl
  have hBridge15 : (q11EdgeS000G025082P04LogP0 * (q11EdgeS000G025082P04LogY ^ 2)) = N3.frac (455833046594036281) (13103047639092372025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (13103047639092372025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (13103047639092372025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (455833046594036281 : Int) * 13103047639092372025 = (455833046594036281 : Int) * 13103047639092372025 := rfl
  have hBridge19 : (q11EdgeS000G025082P04LogP0 * (q11EdgeS000G025082P04LogY ^ 2)) = q11EdgeS000G025082P04LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G025082P04LogY ^ 2) 0 q11EdgeS000G025082P04LogP0 q11EdgeS000G025082P04LogP1 q11EdgeS000G025082P04LogP0_exact hBridge19
theorem q11EdgeS000G025082P04LogP2_exact : (q11EdgeS000G025082P04LogY ^ 2) ^ (2 : Nat) = q11EdgeS000G025082P04LogP2 := by
  have hBridge1 : q11EdgeS000G025082P04LogP2 = N3.frac (207783766367200851158362955144310961) (171689857432324184409180330541002600625) := rfl
  have hBridge2 : q11EdgeS000G025082P04LogP1 = N3.frac (455833046594036281) (13103047639092372025) := rfl
  have hBridge3 : q11EdgeS000G025082P04LogY = N3.frac (-675154091) (3619813205) := rfl
  have hInt4 : (3619813205 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (3619813205 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (13103047639092372025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-675154091 : Int) * (-675154091 : Int) * (13103047639092372025 : Int) = (455833046594036281 : Int) * 3619813205 * 3619813205 := rfl
  have hBridge8 : (q11EdgeS000G025082P04LogY * q11EdgeS000G025082P04LogY) = N3.frac (455833046594036281) (13103047639092372025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G025082P04LogY ^ 2) = (q11EdgeS000G025082P04LogY * q11EdgeS000G025082P04LogY) := pow_two q11EdgeS000G025082P04LogY
  have hBridge10 : (q11EdgeS000G025082P04LogY ^ 2) = N3.frac (455833046594036281) (13103047639092372025) := hBridge9.trans hBridge8
  have hInt11 : (13103047639092372025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (13103047639092372025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (171689857432324184409180330541002600625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (455833046594036281 : Int) * (455833046594036281 : Int) * (171689857432324184409180330541002600625 : Int) = (207783766367200851158362955144310961 : Int) * 13103047639092372025 * 13103047639092372025 := rfl
  have hBridge15 : (q11EdgeS000G025082P04LogP1 * (q11EdgeS000G025082P04LogY ^ 2)) = N3.frac (207783766367200851158362955144310961) (171689857432324184409180330541002600625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (171689857432324184409180330541002600625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (171689857432324184409180330541002600625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (207783766367200851158362955144310961 : Int) * 171689857432324184409180330541002600625 = (207783766367200851158362955144310961 : Int) * 171689857432324184409180330541002600625 := rfl
  have hBridge19 : (q11EdgeS000G025082P04LogP1 * (q11EdgeS000G025082P04LogY ^ 2)) = q11EdgeS000G025082P04LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G025082P04LogY ^ 2) 1 q11EdgeS000G025082P04LogP1 q11EdgeS000G025082P04LogP2 q11EdgeS000G025082P04LogP1_exact hBridge19
theorem q11EdgeS000G025082P04LogP3_exact : (q11EdgeS000G025082P04LogY ^ 2) ^ (3 : Nat) = q11EdgeS000G025082P04LogP3 := by
  have hBridge1 : q11EdgeS000G025082P04LogP3 = N3.frac (94714707255944614302254088219141106845913507579976041) (2249660381084721346608296025390873134534507930124997515625) := rfl
  have hBridge2 : q11EdgeS000G025082P04LogP2 = N3.frac (207783766367200851158362955144310961) (171689857432324184409180330541002600625) := rfl
  have hBridge3 : q11EdgeS000G025082P04LogY = N3.frac (-675154091) (3619813205) := rfl
  have hInt4 : (3619813205 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (3619813205 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (13103047639092372025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-675154091 : Int) * (-675154091 : Int) * (13103047639092372025 : Int) = (455833046594036281 : Int) * 3619813205 * 3619813205 := rfl
  have hBridge8 : (q11EdgeS000G025082P04LogY * q11EdgeS000G025082P04LogY) = N3.frac (455833046594036281) (13103047639092372025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G025082P04LogY ^ 2) = (q11EdgeS000G025082P04LogY * q11EdgeS000G025082P04LogY) := pow_two q11EdgeS000G025082P04LogY
  have hBridge10 : (q11EdgeS000G025082P04LogY ^ 2) = N3.frac (455833046594036281) (13103047639092372025) := hBridge9.trans hBridge8
  have hInt11 : (171689857432324184409180330541002600625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (13103047639092372025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2249660381084721346608296025390873134534507930124997515625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (207783766367200851158362955144310961 : Int) * (455833046594036281 : Int) * (2249660381084721346608296025390873134534507930124997515625 : Int) = (94714707255944614302254088219141106845913507579976041 : Int) * 171689857432324184409180330541002600625 * 13103047639092372025 := rfl
  have hBridge15 : (q11EdgeS000G025082P04LogP2 * (q11EdgeS000G025082P04LogY ^ 2)) = N3.frac (94714707255944614302254088219141106845913507579976041) (2249660381084721346608296025390873134534507930124997515625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (2249660381084721346608296025390873134534507930124997515625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2249660381084721346608296025390873134534507930124997515625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (94714707255944614302254088219141106845913507579976041 : Int) * 2249660381084721346608296025390873134534507930124997515625 = (94714707255944614302254088219141106845913507579976041 : Int) * 2249660381084721346608296025390873134534507930124997515625 := rfl
  have hBridge19 : (q11EdgeS000G025082P04LogP2 * (q11EdgeS000G025082P04LogY ^ 2)) = q11EdgeS000G025082P04LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G025082P04LogY ^ 2) 2 q11EdgeS000G025082P04LogP2 q11EdgeS000G025082P04LogP3 q11EdgeS000G025082P04LogP2_exact hBridge19
theorem q11EdgeS000G025082P04LogP4_exact : (q11EdgeS000G025082P04LogY ^ 2) ^ (4 : Nat) = q11EdgeS000G025082P04LogP4 := by
  have hBridge1 : q11EdgeS000G025082P04LogP4 = N3.frac (43174093565739507599016699520974234720128702937694667466525163464743521) (29477407145131803984611801300657899463275719865806175601875226383013250390625) := rfl
  have hBridge2 : q11EdgeS000G025082P04LogP3 = N3.frac (94714707255944614302254088219141106845913507579976041) (2249660381084721346608296025390873134534507930124997515625) := rfl
  have hBridge3 : q11EdgeS000G025082P04LogY = N3.frac (-675154091) (3619813205) := rfl
  have hInt4 : (3619813205 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (3619813205 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (13103047639092372025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-675154091 : Int) * (-675154091 : Int) * (13103047639092372025 : Int) = (455833046594036281 : Int) * 3619813205 * 3619813205 := rfl
  have hBridge8 : (q11EdgeS000G025082P04LogY * q11EdgeS000G025082P04LogY) = N3.frac (455833046594036281) (13103047639092372025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G025082P04LogY ^ 2) = (q11EdgeS000G025082P04LogY * q11EdgeS000G025082P04LogY) := pow_two q11EdgeS000G025082P04LogY
  have hBridge10 : (q11EdgeS000G025082P04LogY ^ 2) = N3.frac (455833046594036281) (13103047639092372025) := hBridge9.trans hBridge8
  have hInt11 : (2249660381084721346608296025390873134534507930124997515625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (13103047639092372025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (29477407145131803984611801300657899463275719865806175601875226383013250390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (94714707255944614302254088219141106845913507579976041 : Int) * (455833046594036281 : Int) * (29477407145131803984611801300657899463275719865806175601875226383013250390625 : Int) = (43174093565739507599016699520974234720128702937694667466525163464743521 : Int) * 2249660381084721346608296025390873134534507930124997515625 * 13103047639092372025 := rfl
  have hBridge15 : (q11EdgeS000G025082P04LogP3 * (q11EdgeS000G025082P04LogY ^ 2)) = N3.frac (43174093565739507599016699520974234720128702937694667466525163464743521) (29477407145131803984611801300657899463275719865806175601875226383013250390625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (29477407145131803984611801300657899463275719865806175601875226383013250390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (29477407145131803984611801300657899463275719865806175601875226383013250390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (43174093565739507599016699520974234720128702937694667466525163464743521 : Int) * 29477407145131803984611801300657899463275719865806175601875226383013250390625 = (43174093565739507599016699520974234720128702937694667466525163464743521 : Int) * 29477407145131803984611801300657899463275719865806175601875226383013250390625 := rfl
  have hBridge19 : (q11EdgeS000G025082P04LogP3 * (q11EdgeS000G025082P04LogY ^ 2)) = q11EdgeS000G025082P04LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G025082P04LogY ^ 2) 3 q11EdgeS000G025082P04LogP3 q11EdgeS000G025082P04LogP4 q11EdgeS000G025082P04LogP3_exact hBridge19
theorem q11EdgeS000G025082P04LogP5_exact : (q11EdgeS000G025082P04LogY ^ 2) ^ (5 : Nat) = q11EdgeS000G025082P04LogP5 := by
  have hBridge1 : q11EdgeS000G025082P04LogP5 = N3.frac (19680178604007018968737854856403545740329240062084839023685183273128252883708281833685401) (386243870099583902334123748990084279634013692399346197429107833728383088694927093524789072265625) := rfl
  have hBridge2 : q11EdgeS000G025082P04LogP4 = N3.frac (43174093565739507599016699520974234720128702937694667466525163464743521) (29477407145131803984611801300657899463275719865806175601875226383013250390625) := rfl
  have hBridge3 : q11EdgeS000G025082P04LogY = N3.frac (-675154091) (3619813205) := rfl
  have hInt4 : (3619813205 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (3619813205 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (13103047639092372025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-675154091 : Int) * (-675154091 : Int) * (13103047639092372025 : Int) = (455833046594036281 : Int) * 3619813205 * 3619813205 := rfl
  have hBridge8 : (q11EdgeS000G025082P04LogY * q11EdgeS000G025082P04LogY) = N3.frac (455833046594036281) (13103047639092372025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G025082P04LogY ^ 2) = (q11EdgeS000G025082P04LogY * q11EdgeS000G025082P04LogY) := pow_two q11EdgeS000G025082P04LogY
  have hBridge10 : (q11EdgeS000G025082P04LogY ^ 2) = N3.frac (455833046594036281) (13103047639092372025) := hBridge9.trans hBridge8
  have hInt11 : (29477407145131803984611801300657899463275719865806175601875226383013250390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (13103047639092372025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (386243870099583902334123748990084279634013692399346197429107833728383088694927093524789072265625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (43174093565739507599016699520974234720128702937694667466525163464743521 : Int) * (455833046594036281 : Int) * (386243870099583902334123748990084279634013692399346197429107833728383088694927093524789072265625 : Int) = (19680178604007018968737854856403545740329240062084839023685183273128252883708281833685401 : Int) * 29477407145131803984611801300657899463275719865806175601875226383013250390625 * 13103047639092372025 := rfl
  have hBridge15 : (q11EdgeS000G025082P04LogP4 * (q11EdgeS000G025082P04LogY ^ 2)) = N3.frac (19680178604007018968737854856403545740329240062084839023685183273128252883708281833685401) (386243870099583902334123748990084279634013692399346197429107833728383088694927093524789072265625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (386243870099583902334123748990084279634013692399346197429107833728383088694927093524789072265625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (386243870099583902334123748990084279634013692399346197429107833728383088694927093524789072265625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (19680178604007018968737854856403545740329240062084839023685183273128252883708281833685401 : Int) * 386243870099583902334123748990084279634013692399346197429107833728383088694927093524789072265625 = (19680178604007018968737854856403545740329240062084839023685183273128252883708281833685401 : Int) * 386243870099583902334123748990084279634013692399346197429107833728383088694927093524789072265625 := rfl
  have hBridge19 : (q11EdgeS000G025082P04LogP4 * (q11EdgeS000G025082P04LogY ^ 2)) = q11EdgeS000G025082P04LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G025082P04LogY ^ 2) 4 q11EdgeS000G025082P04LogP4 q11EdgeS000G025082P04LogP5 q11EdgeS000G025082P04LogP4_exact hBridge19
theorem q11EdgeS000G025082P04LogP6_exact : (q11EdgeS000G025082P04LogY ^ 2) ^ (6 : Nat) = q11EdgeS000G025082P04LogP6 := by
  have hBridge1 : q11EdgeS000G025082P04LogP6 = N3.frac (8970875770579287369239656400785811422830353887163934764623170116571918647011544462740874972943782134033681) (5060971830222253674786482295054357691964284686117385541011753987543671082156446089965624664179347191412422119140625) := rfl
  have hBridge2 : q11EdgeS000G025082P04LogP5 = N3.frac (19680178604007018968737854856403545740329240062084839023685183273128252883708281833685401) (386243870099583902334123748990084279634013692399346197429107833728383088694927093524789072265625) := rfl
  have hBridge3 : q11EdgeS000G025082P04LogY = N3.frac (-675154091) (3619813205) := rfl
  have hInt4 : (3619813205 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (3619813205 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (13103047639092372025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-675154091 : Int) * (-675154091 : Int) * (13103047639092372025 : Int) = (455833046594036281 : Int) * 3619813205 * 3619813205 := rfl
  have hBridge8 : (q11EdgeS000G025082P04LogY * q11EdgeS000G025082P04LogY) = N3.frac (455833046594036281) (13103047639092372025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G025082P04LogY ^ 2) = (q11EdgeS000G025082P04LogY * q11EdgeS000G025082P04LogY) := pow_two q11EdgeS000G025082P04LogY
  have hBridge10 : (q11EdgeS000G025082P04LogY ^ 2) = N3.frac (455833046594036281) (13103047639092372025) := hBridge9.trans hBridge8
  have hInt11 : (386243870099583902334123748990084279634013692399346197429107833728383088694927093524789072265625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (13103047639092372025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (5060971830222253674786482295054357691964284686117385541011753987543671082156446089965624664179347191412422119140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (19680178604007018968737854856403545740329240062084839023685183273128252883708281833685401 : Int) * (455833046594036281 : Int) * (5060971830222253674786482295054357691964284686117385541011753987543671082156446089965624664179347191412422119140625 : Int) = (8970875770579287369239656400785811422830353887163934764623170116571918647011544462740874972943782134033681 : Int) * 386243870099583902334123748990084279634013692399346197429107833728383088694927093524789072265625 * 13103047639092372025 := rfl
  have hBridge15 : (q11EdgeS000G025082P04LogP5 * (q11EdgeS000G025082P04LogY ^ 2)) = N3.frac (8970875770579287369239656400785811422830353887163934764623170116571918647011544462740874972943782134033681) (5060971830222253674786482295054357691964284686117385541011753987543671082156446089965624664179347191412422119140625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (5060971830222253674786482295054357691964284686117385541011753987543671082156446089965624664179347191412422119140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (5060971830222253674786482295054357691964284686117385541011753987543671082156446089965624664179347191412422119140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (8970875770579287369239656400785811422830353887163934764623170116571918647011544462740874972943782134033681 : Int) * 5060971830222253674786482295054357691964284686117385541011753987543671082156446089965624664179347191412422119140625 = (8970875770579287369239656400785811422830353887163934764623170116571918647011544462740874972943782134033681 : Int) * 5060971830222253674786482295054357691964284686117385541011753987543671082156446089965624664179347191412422119140625 := rfl
  have hBridge19 : (q11EdgeS000G025082P04LogP5 * (q11EdgeS000G025082P04LogY ^ 2)) = q11EdgeS000G025082P04LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G025082P04LogY ^ 2) 5 q11EdgeS000G025082P04LogP5 q11EdgeS000G025082P04LogP6 q11EdgeS000G025082P04LogP5_exact hBridge19
def q11EdgeS000G025082P04LogPositive : QI := ⟨((1109235135937 : Rat) / 1099511627776), ((554617568723 : Rat) / 549755813888)⟩
theorem q11EdgeS000G025082P04LogPositive_exact : logPos q11EdgeS000G025082P04LogArgument q11EdgeS000G025082P04LogK = q11EdgeS000G025082P04LogPositive := by
  refine q11LogPos082_exact q11EdgeS000G025082P04LogArgument q11EdgeS000G025082P04LogK q11EdgeS000G025082P04LogDown q11EdgeS000G025082P04LogUp q11EdgeS000G025082P04LogY q11EdgeS000G025082P04LogH0 q11EdgeS000G025082P04LogP6 q11EdgeS000G025082P04LogPositive
    q11EdgeS000G025082P04LogDown_exact q11EdgeS000G025082P04LogUp_exact q11EdgeS000G025082P04LogY_exact q11EdgeS000G025082P04LogH0_exact q11EdgeS000G025082P04LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G025082P04LogDown = N3.frac (1472329557) (2147483648) := rfl
  have hBridge5 : q11EdgeS000G025082P04LogUp = N3.frac (753832733185) (1099511627776) := rfl
  have hBridge6 : q11EdgeS000G025082P04LogY = N3.frac (-675154091) (3619813205) := rfl
  have hBridge7 : q11EdgeS000G025082P04LogH0 = N3.frac (270837339585896883300263188643034783150516551132851228286798988440306270365258935361374283115772188) (267667001979011644317547758050128405786371488832746914818371728773769480465584475812678827080078125) := rfl
  have hBridge8 : q11EdgeS000G025082P04LogP6 = N3.frac (8970875770579287369239656400785811422830353887163934764623170116571918647011544462740874972943782134033681) (5060971830222253674786482295054357691964284686117385541011753987543671082156446089965624664179347191412422119140625) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (2147483648 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2147483647 rfl
  have hInt11 : (0 : Int) * 2147483648 < (1472329557 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1472329556 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS000G025082P04LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (3619813205 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3619813204 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-675154091 : Int) * 1 < (0 : Int) * 3619813205 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 675154090 rfl
  have hBridge16 : q11EdgeS000G025082P04LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS000G025082P04LogY) = N3.frac (675154091) (3619813205) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-675154091) (3619813205))
  have hInt18 : (3619813205 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (267667001979011644317547758050128405786371488832746914818371728773769480465584475812678827080078125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (968904548306387482949422587807999855211105924312287318682552160413969223015312233589737924688378389306640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-675154091 : Int) * (270837339585896883300263188643034783150516551132851228286798988440306270365258935361374283115772188 : Int) * (968904548306387482949422587807999855211105924312287318682552160413969223015312233589737924688378389306640625 : Int) = (-182856937816974526664322273189049672499369118260555191272207258340134487730056634483536410627805819352221108 : Int) * 3619813205 * 267667001979011644317547758050128405786371488832746914818371728773769480465584475812678827080078125 := rfl
  have hBridge22 : (q11EdgeS000G025082P04LogY * q11EdgeS000G025082P04LogH0) = N3.frac (-182856937816974526664322273189049672499369118260555191272207258340134487730056634483536410627805819352221108) (968904548306387482949422587807999855211105924312287318682552160413969223015312233589737924688378389306640625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (968904548306387482949422587807999855211105924312287318682552160413969223015312233589737924688378389306640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (968904548306387482949422587807999855211105924312287318682552160413969223015312233589737924688378389306640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-182856937816974526664322273189049672499369118260555191272207258340134487730056634483536410627805819352221108 : Int) * (968904548306387482949422587807999855211105924312287318682552160413969223015312233589737924688378389306640625 : Int) = (-365713875633949053328644546378099344998738236521110382544414516680268975460113268967072821255611638704442216 : Int) * 1 * 968904548306387482949422587807999855211105924312287318682552160413969223015312233589737924688378389306640625 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS000G025082P04LogY * q11EdgeS000G025082P04LogH0)) = N3.frac (-365713875633949053328644546378099344998738236521110382544414516680268975460113268967072821255611638704442216) (968904548306387482949422587807999855211105924312287318682552160413969223015312233589737924688378389306640625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (3619813205 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (5060971830222253674786482295054357691964284686117385541011753987543671082156446089965624664179347191412422119140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (18319772661171531936851884167136470166165640095186992361430416144321986097366543432328186155470091451754348187899317626953125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (675154091 : Int) * (8970875770579287369239656400785811422830353887163934764623170116571918647011544462740874972943782134033681 : Int) * (18319772661171531936851884167136470166165640095186992361430416144321986097366543432328186155470091451754348187899317626953125 : Int) = (6056723476359383307206781578424876196878444225896482943992455377592477770249029168247898810902508820805550058938971 : Int) * 3619813205 * 5060971830222253674786482295054357691964284686117385541011753987543671082156446089965624664179347191412422119140625 := rfl
  have hBridge32 : ((-q11EdgeS000G025082P04LogY) * q11EdgeS000G025082P04LogP6) = N3.frac (6056723476359383307206781578424876196878444225896482943992455377592477770249029168247898810902508820805550058938971) (18319772661171531936851884167136470166165640095186992361430416144321986097366543432328186155470091451754348187899317626953125) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (3619813205 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (3619813205 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (13103047639092372025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-675154091 : Int) * (-675154091 : Int) * (13103047639092372025 : Int) = (455833046594036281 : Int) * 3619813205 * 3619813205 := rfl
  have hBridge37 : (q11EdgeS000G025082P04LogY * q11EdgeS000G025082P04LogY) = N3.frac (455833046594036281) (13103047639092372025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS000G025082P04LogY ^ 2) = (q11EdgeS000G025082P04LogY * q11EdgeS000G025082P04LogY) := pow_two q11EdgeS000G025082P04LogY
  have hBridge39 : (q11EdgeS000G025082P04LogY ^ 2) = N3.frac (455833046594036281) (13103047639092372025) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (13103047639092372025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (13103047639092372025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 13103047639092372025 - (455833046594036281 : Int) * 1) * (13103047639092372025 : Int) = (12647214592498335744 : Int) * 1 * 13103047639092372025 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS000G025082P04LogY ^ 2)) = N3.frac (12647214592498335744) (13103047639092372025) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (18319772661171531936851884167136470166165640095186992361430416144321986097366543432328186155470091451754348187899317626953125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (13103047639092372025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (17682458502277853434501206488842171548088731635524569249052668525665383908566900174367508755978210761213565783244800000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (12647214592498335744 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (6056723476359383307206781578424876196878444225896482943992455377592477770249029168247898810902508820805550058938971 : Int) * 13103047639092372025 * (17682458502277853434501206488842171548088731635524569249052668525665383908566900174367508755978210761213565783244800000000000 : Int) = (6056723476359383307206781578424876196878444225896482943992455377592477770249029168247898810902508820805550058938971 : Int) * 18319772661171531936851884167136470166165640095186992361430416144321986097366543432328186155470091451754348187899317626953125 * (12647214592498335744 : Int) := rfl
  have hBridge50 : (((-q11EdgeS000G025082P04LogY) * q11EdgeS000G025082P04LogP6) / ((1 : Rat) - (q11EdgeS000G025082P04LogY ^ 2))) = N3.frac (6056723476359383307206781578424876196878444225896482943992455377592477770249029168247898810902508820805550058938971) (17682458502277853434501206488842171548088731635524569249052668525665383908566900174367508755978210761213565783244800000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (17682458502277853434501206488842171548088731635524569249052668525665383908566900174367508755978210761213565783244800000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (8841229251138926717250603244421085774044365817762284624526334262832691954283450087183754377989105380606782891622400000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (6056723476359383307206781578424876196878444225896482943992455377592477770249029168247898810902508820805550058938971 : Int) * (8841229251138926717250603244421085774044365817762284624526334262832691954283450087183754377989105380606782891622400000000000 : Int) = (6056723476359383307206781578424876196878444225896482943992455377592477770249029168247898810902508820805550058938971 : Int) * 1 * 17682458502277853434501206488842171548088731635524569249052668525665383908566900174367508755978210761213565783244800000000000 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS000G025082P04LogY) * q11EdgeS000G025082P04LogP6) / ((1 : Rat) - (q11EdgeS000G025082P04LogY ^ 2)))) = N3.frac (6056723476359383307206781578424876196878444225896482943992455377592477770249029168247898810902508820805550058938971) (8841229251138926717250603244421085774044365817762284624526334262832691954283450087183754377989105380606782891622400000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge61 : (q11EdgeS000G025082P04LogK : Rat) = (2 : Rat) := by simp only [q11EdgeS000G025082P04LogK, Int.cast_ofNat]
  have hBridge62 : (q11EdgeS000G025082P04LogK : Rat) = N3.frac (2) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (2 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS000G025082P04LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (2147483648 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((753832733185 : Int) * 2147483648 - (1472329557 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 2147483648 := rfl
  have hBridge71 : (q11EdgeS000G025082P04LogUp - q11EdgeS000G025082P04LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (2147483648 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (753832733184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (1472329557 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 2147483648 * (753832733184 : Int) = (1 : Int) * 1099511627776 * (1472329557 : Int) := rfl
  have hBridge77 : ((q11EdgeS000G025082P04LogUp - q11EdgeS000G025082P04LogDown) / q11EdgeS000G025082P04LogDown) = N3.frac (1) (753832733184) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (968904548306387482949422587807999855211105924312287318682552160413969223015312233589737924688378389306640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (8841229251138926717250603244421085774044365817762284624526334262832691954283450087183754377989105380606782891622400000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (15128325607504385716184365551564968991142581510393242579745060849735939566218347926958868602336913651260495170109440000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-365713875633949053328644546378099344998738236521110382544414516680268975460113268967072821255611638704442216 : Int) * 8841229251138926717250603244421085774044365817762284624526334262832691954283450087183754377989105380606782891622400000000000 - (6056723476359383307206781578424876196878444225896482943992455377592477770249029168247898810902508820805550058938971 : Int) * 968904548306387482949422587807999855211105924312287318682552160413969223015312233589737924688378389306640625) * (15128325607504385716184365551564968991142581510393242579745060849735939566218347926958868602336913651260495170109440000000000 : Int) = (-5710199843199284879483817549964868900643747528132737211615978071629955258619099862746138108539685650248549426174500816672571 : Int) * 968904548306387482949422587807999855211105924312287318682552160413969223015312233589737924688378389306640625 * 8841229251138926717250603244421085774044365817762284624526334262832691954283450087183754377989105380606782891622400000000000 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS000G025082P04LogY * q11EdgeS000G025082P04LogH0)) - ((2 : Rat) * (((-q11EdgeS000G025082P04LogY) * q11EdgeS000G025082P04LogP6) / ((1 : Rat) - (q11EdgeS000G025082P04LogY ^ 2))))) = N3.frac (-5710199843199284879483817549964868900643747528132737211615978071629955258619099862746138108539685650248549426174500816672571) (15128325607504385716184365551564968991142581510393242579745060849735939566218347926958868602336913651260495170109440000000000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (2 : Int) * (693147180559945309417 : Int) * (500000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS000G025082P04LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (15128325607504385716184365551564968991142581510393242579745060849735939566218347926958868602336913651260495170109440000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (738687773803925083798064724197508251520633862812170047839114299303512674131755269871038505973482111877953865728000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-5710199843199284879483817549964868900643747528132737211615978071629955258619099862746138108539685650248549426174500816672571 : Int) * 500000000000000000000 + (693147180559945309417 : Int) * 15128325607504385716184365551564968991142581510393242579745060849735939566218347926958868602336913651260495170109440000000000) * (738687773803925083798064724197508251520633862812170047839114299303512674131755269871038505973482111877953865728000000000000000000000 : Int) = (745220343733871515656126203535872861920403712705682745664014885621990236342578595860220926169343210695139687813827872962742083061777 : Int) * 15128325607504385716184365551564968991142581510393242579745060849735939566218347926958868602336913651260495170109440000000000 * 500000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS000G025082P04LogY * q11EdgeS000G025082P04LogH0)) - ((2 : Rat) * (((-q11EdgeS000G025082P04LogY) * q11EdgeS000G025082P04LogP6) / ((1 : Rat) - (q11EdgeS000G025082P04LogY ^ 2))))) + ((q11EdgeS000G025082P04LogK : Rat) * L2.lo)) = N3.frac (745220343733871515656126203535872861920403712705682745664014885621990236342578595860220926169343210695139687813827872962742083061777) (738687773803925083798064724197508251520633862812170047839114299303512674131755269871038505973482111877953865728000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (968904548306387482949422587807999855211105924312287318682552160413969223015312233589737924688378389306640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (8841229251138926717250603244421085774044365817762284624526334262832691954283450087183754377989105380606782891622400000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (680774652337697357228296449820423604601416167967695916088527738238117280479825656713149087105161114306722282654924800000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-365713875633949053328644546378099344998738236521110382544414516680268975460113268967072821255611638704442216 : Int) * 8841229251138926717250603244421085774044365817762284624526334262832691954283450087183754377989105380606782891622400000000000 + (6056723476359383307206781578424876196878444225896482943992455377592477770249029168247898810902508820805550058938971 : Int) * 968904548306387482949422587807999855211105924312287318682552160413969223015312233589737924688378389306640625) * (680774652337697357228296449820423604601416167967695916088527738238117280479825656713149087105161114306722282654924800000000000 : Int) = (-256958992011232404217426760438574737451537704446692763734660639848509858488617917205225722974109437382198365773797827673664161 : Int) * 968904548306387482949422587807999855211105924312287318682552160413969223015312233589737924688378389306640625 * 8841229251138926717250603244421085774044365817762284624526334262832691954283450087183754377989105380606782891622400000000000 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS000G025082P04LogY * q11EdgeS000G025082P04LogH0)) + ((2 : Rat) * (((-q11EdgeS000G025082P04LogY) * q11EdgeS000G025082P04LogP6) / ((1 : Rat) - (q11EdgeS000G025082P04LogY ^ 2))))) = N3.frac (-256958992011232404217426760438574737451537704446692763734660639848509858488617917205225722974109437382198365773797827673664161) (680774652337697357228296449820423604601416167967695916088527738238117280479825656713149087105161114306722282654924800000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (680774652337697357228296449820423604601416167967695916088527738238117280479825656713149087105161114306722282654924800000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (753832733184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (680774652337697357228296449820423604601416167967695916088527738238117280479825656713149087105161114306722282654924800000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-256958992011232404217426760438574737451537704446692763734660639848509858488617917205225722974109437382198365773797827673664161 : Int) * 753832733184 + (1 : Int) * 680774652337697357228296449820423604601416167967695916088527738238117280479825656713149087105161114306722282654924800000000000) * (680774652337697357228296449820423604601416167967695916088527738238117280479825656713149087105161114306722282654924800000000000 : Int) = (-256958992010329319723520166161844805238708049996756905418490256748532191098255038812343497160199576907426773722290627673664161 : Int) * 680774652337697357228296449820423604601416167967695916088527738238117280479825656713149087105161114306722282654924800000000000 * 753832733184 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS000G025082P04LogY * q11EdgeS000G025082P04LogH0)) + ((2 : Rat) * (((-q11EdgeS000G025082P04LogY) * q11EdgeS000G025082P04LogP6) / ((1 : Rat) - (q11EdgeS000G025082P04LogY ^ 2))))) + ((q11EdgeS000G025082P04LogUp - q11EdgeS000G025082P04LogDown) / q11EdgeS000G025082P04LogDown)) = N3.frac (-256958992010329319723520166161844805238708049996756905418490256748532191098255038812343497160199576907426773722290627673664161) (680774652337697357228296449820423604601416167967695916088527738238117280479825656713149087105161114306722282654924800000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (2 : Int) * (693147180559945309418 : Int) * (250000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS000G025082P04LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (250000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (680774652337697357228296449820423604601416167967695916088527738238117280479825656713149087105161114306722282654924800000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (6648189964235325754182582517777574263685704765309530430552028693731614067185797428839346553761339006901584791552000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-256958992010329319723520166161844805238708049996756905418490256748532191098255038812343497160199576907426773722290627673664161 : Int) * 250000000000000000000 + (346573590279972654709 : Int) * 680774652337697357228296449820423604601416167967695916088527738238117280479825656713149087105161114306722282654924800000000000) * (6648189964235325754182582517777574263685704765309530430552028693731614067185797428839346553761339006901584791552000000000000000000000 : Int) = (6706983102722407116047842598338966011235949641586077487474489330077904191260761176098521072682740543396728368349570303004668772607847 : Int) * 680774652337697357228296449820423604601416167967695916088527738238117280479825656713149087105161114306722282654924800000000000 * 250000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS000G025082P04LogY * q11EdgeS000G025082P04LogH0)) + ((2 : Rat) * (((-q11EdgeS000G025082P04LogY) * q11EdgeS000G025082P04LogP6) / ((1 : Rat) - (q11EdgeS000G025082P04LogY ^ 2))))) + ((q11EdgeS000G025082P04LogUp - q11EdgeS000G025082P04LogDown) / q11EdgeS000G025082P04LogDown)) + ((q11EdgeS000G025082P04LogK : Rat) * L2.hi)) = N3.frac (6706983102722407116047842598338966011235949641586077487474489330077904191260761176098521072682740543396728368349570303004668772607847) (6648189964235325754182582517777574263685704765309530430552028693731614067185797428839346553761339006901584791552000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (738687773803925083798064724197508251520633862812170047839114299303512674131755269871038505973482111877953865728000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (1109235135937 : Int) * 738687773803925083798064724197508251520633862812170047839114299303512674131755269871038505973482111877953865728000000000000000000000 ≤ (745220343733871515656126203535872861920403712705682745664014885621990236342578595860220926169343210695139687813827872962742083061777 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 222564014597150113467178606917281727236236777698269984116557469667604487670447866576052934047172035669629975608287547711427237117952 rfl
  have hInt115 : (745220343733871515656126203535872861920403712705682745664014885621990236342578595860220926169343210695139687813827872962742083061777 : Int) * 1099511627776 < ((1109235135937 : Int)+1) * 738687773803925083798064724197508251520633862812170047839114299303512674131755269871038505973482111877953865728000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 516123759206774970330886117280226524284397085113900063722556829635908186461307403294985571926310076208323890119712452288572762882047 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS000G025082P04LogY * q11EdgeS000G025082P04LogH0)) - ((2 : Rat) * (((-q11EdgeS000G025082P04LogY) * q11EdgeS000G025082P04LogP6) / ((1 : Rat) - (q11EdgeS000G025082P04LogY ^ 2))))) + ((q11EdgeS000G025082P04LogK : Rat) * L2.lo))) = N3.frac (1109235135937) 1099511627776 := root129_rdn_cert (1109235135937 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (6648189964235325754182582517777574263685704765309530430552028693731614067185797428839346553761339006901584791552000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((1109235137446 : Int)-1) * 6648189964235325754182582517777574263685704765309530430552028693731614067185797428839346553761339006901584791552000000000000000000000 < (6706983102722407116047842598338966011235949641586077487474489330077904191260761176098521072682740543396728368349570303004668772607847 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1399667969663944460648128504669498399663385570154439273329454467158879078328908186191707043088366591448167582172905897769855480758271 rfl
  have hInt119 : (6706983102722407116047842598338966011235949641586077487474489330077904191260761176098521072682740543396728368349570303004668772607847 : Int) * 1099511627776 ≤ (1109235137446 : Int) * 6648189964235325754182582517777574263685704765309530430552028693731614067185797428839346553761339006901584791552000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5248521994571381293534454013108075864022319195155091157222574226572734988856889242647639510672972415453417209379094102230144519241728 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS000G025082P04LogY * q11EdgeS000G025082P04LogH0)) + ((2 : Rat) * (((-q11EdgeS000G025082P04LogY) * q11EdgeS000G025082P04LogP6) / ((1 : Rat) - (q11EdgeS000G025082P04LogY ^ 2))))) + ((q11EdgeS000G025082P04LogUp - q11EdgeS000G025082P04LogDown) / q11EdgeS000G025082P04LogDown)) + ((q11EdgeS000G025082P04LogK : Rat) * L2.hi))) = N3.frac (1109235137446) 1099511627776 := root129_rup_cert (1109235137446 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS000G025082P04LogPositive.lo = N3.frac (1109235135937) (1099511627776) := rfl
  have hBridge122 : q11EdgeS000G025082P04LogPositive.hi = N3.frac (554617568723) (549755813888) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (1109235135937 : Int) * 1099511627776 = (1109235135937 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS000G025082P04LogY * q11EdgeS000G025082P04LogH0)) - ((2 : Rat) * (((-q11EdgeS000G025082P04LogY) * q11EdgeS000G025082P04LogP6) / ((1 : Rat) - (q11EdgeS000G025082P04LogY ^ 2))))) + ((q11EdgeS000G025082P04LogK : Rat) * L2.lo))) = q11EdgeS000G025082P04LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (1109235137446 : Int) * 549755813888 = (554617568723 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS000G025082P04LogY * q11EdgeS000G025082P04LogH0)) + ((2 : Rat) * (((-q11EdgeS000G025082P04LogY) * q11EdgeS000G025082P04LogP6) / ((1 : Rat) - (q11EdgeS000G025082P04LogY ^ 2))))) + ((q11EdgeS000G025082P04LogUp - q11EdgeS000G025082P04LogDown) / q11EdgeS000G025082P04LogDown)) + ((q11EdgeS000G025082P04LogK : Rat) * L2.hi))) = q11EdgeS000G025082P04LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS000G025082P04LogValue : QI := ⟨((1109235135937 : Rat) / 1099511627776), ((554617568723 : Rat) / 549755813888)⟩
theorem q11EdgeS000G025082P04LogValue_exact : logI q11EdgeS000G025082P04LogArgument = q11EdgeS000G025082P04LogValue := by
  refine q11LogI082_exact q11EdgeS000G025082P04LogArgument q11EdgeS000G025082P04LogK q11EdgeS000G025082P04LogPositive q11EdgeS000G025082P04LogValue q11EdgeS000G025082P04LogK_exact q11EdgeS000G025082P04LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G025082P04LogArgument = N3.frac (68613163501266334314354606542314287742141001) (25019134805079167728249128057097050025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (25019134805079167728249128057097050025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 25019134805079167728249128057097050024999999 rfl
  have hInt7 : (0 : Int) * 25019134805079167728249128057097050025000000 < (68613163501266334314354606542314287742141001 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 68613163501266334314354606542314287742141000 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS000G025082P04LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS000G025082P04LogPositive.lo = N3.frac (1109235135937) (1099511627776) := rfl
  have hBridge10 : q11EdgeS000G025082P04LogPositive.hi = N3.frac (554617568723) (549755813888) := rfl
  have hBridge11 : q11EdgeS000G025082P04LogValue.lo = N3.frac (1109235135937) (1099511627776) := rfl
  have hBridge12 : q11EdgeS000G025082P04LogValue.hi = N3.frac (554617568723) (549755813888) := rfl
  have hInt13 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1109235135937 : Int) * 1099511627776 = (1109235135937 : Int) * 1099511627776 := rfl
  have hBridge16 : q11EdgeS000G025082P04LogPositive.lo = q11EdgeS000G025082P04LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (554617568723 : Int) * 549755813888 = (554617568723 : Int) * 549755813888 := rfl
  have hBridge20 : q11EdgeS000G025082P04LogPositive.hi = q11EdgeS000G025082P04LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS000G025082P04AtanMagnitude : Rat := ((8280277814320614054499 : Rat) / 223970576050000000000)
def q11EdgeS000G025082P04AtanReduced : Rat := ((223970576050000000000 : Rat) / 8280277814320614054499)
def q11EdgeS000G025082P04AtanRatio : Rat := ((223970576050000000000 : Rat) / 8280277814320614054499)
def q11EdgeS000G025082P04AtanDown : Rat := ((29740336999 : Rat) / 1099511627776)
def q11EdgeS000G025082P04AtanUp : Rat := ((3717542125 : Rat) / 137438953472)
def q11EdgeS000G025082P04AtanIndex : Nat := 0
theorem q11EdgeS000G025082P04AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS000G025082P04AtanArgument = q11EdgeS000G025082P04AtanMagnitude := by
  have hBridge1 : q11EdgeS000G025082P04AtanArgument = N3.frac (8280277814320614054499) (223970576050000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (223970576050000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 223970576049999999999 rfl
  have hInt5 : (0 : Int) * 223970576050000000000 ≤ (8280277814320614054499 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 8280277814320614054499 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS000G025082P04AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS000G025082P04AtanMagnitude = N3.frac (8280277814320614054499) (223970576050000000000) := rfl
  have hInt8 : (223970576050000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (223970576050000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (8280277814320614054499 : Int) * 223970576050000000000 = (8280277814320614054499 : Int) * 223970576050000000000 := rfl
  have hBridge11 : q11EdgeS000G025082P04AtanArgument = q11EdgeS000G025082P04AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS000G025082P04AtanReduced_exact : q11AtanPArg082 q11EdgeS000G025082P04AtanMagnitude = q11EdgeS000G025082P04AtanReduced := by
  have hBridge1 : q11EdgeS000G025082P04AtanMagnitude = N3.frac (8280277814320614054499) (223970576050000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (223970576050000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 223970576049999999999 rfl
  have hInt5 : (1 : Int) * 223970576050000000000 < (8280277814320614054499 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 8056307238270614054498 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS000G025082P04AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (223970576050000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (8280277814320614054499 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (8280277814320614054499 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 223970576050000000000 * (8280277814320614054499 : Int) = (223970576050000000000 : Int) * 1 * (8280277814320614054499 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS000G025082P04AtanMagnitude) = N3.frac (223970576050000000000) (8280277814320614054499) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS000G025082P04AtanReduced = N3.frac (223970576050000000000) (8280277814320614054499) := rfl
  have hInt14 : (8280277814320614054499 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (8280277814320614054499 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (223970576050000000000 : Int) * 8280277814320614054499 = (223970576050000000000 : Int) * 8280277814320614054499 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS000G025082P04AtanMagnitude) = q11EdgeS000G025082P04AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS000G025082P04AtanIndex_exact : atIdx q11EdgeS000G025082P04AtanReduced = q11EdgeS000G025082P04AtanIndex := by
  have hBridge1 : q11EdgeS000G025082P04AtanReduced = N3.frac (223970576050000000000) (8280277814320614054499) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (8280277814320614054499 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 8280277814320614054498 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (223970576050000000000 : Int) * 8 < (1 : Int) * 8280277814320614054499 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6488513205920614054498 rfl
  have hBridge13 : q11EdgeS000G025082P04AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS000G025082P04AtanIndex]
theorem q11EdgeS000G025082P04AtanRatio_exact : (q11EdgeS000G025082P04AtanReduced - (q11EdgeS000G025082P04AtanIndex : Rat) / 4) / (1 + q11EdgeS000G025082P04AtanReduced * ((q11EdgeS000G025082P04AtanIndex : Rat) / 4)) = q11EdgeS000G025082P04AtanRatio := by
  have hBridge1 : q11EdgeS000G025082P04AtanReduced = N3.frac (223970576050000000000) (8280277814320614054499) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS000G025082P04AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS000G025082P04AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS000G025082P04AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS000G025082P04AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (8280277814320614054499 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (8280277814320614054499 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((223970576050000000000 : Int) * 1 - (0 : Int) * 8280277814320614054499) * (8280277814320614054499 : Int) = (223970576050000000000 : Int) * 8280277814320614054499 * 1 := rfl
  have hBridge16 : (q11EdgeS000G025082P04AtanReduced - ((q11EdgeS000G025082P04AtanIndex : Rat) / (4 : Rat))) = N3.frac (223970576050000000000) (8280277814320614054499) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (8280277814320614054499 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (223970576050000000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 8280277814320614054499 * 1 := rfl
  have hBridge22 : (q11EdgeS000G025082P04AtanReduced * ((q11EdgeS000G025082P04AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS000G025082P04AtanReduced * ((q11EdgeS000G025082P04AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (8280277814320614054499 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (8280277814320614054499 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (223970576050000000000 : Int) * 1 * (8280277814320614054499 : Int) = (223970576050000000000 : Int) * 8280277814320614054499 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS000G025082P04AtanReduced - ((q11EdgeS000G025082P04AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS000G025082P04AtanReduced * ((q11EdgeS000G025082P04AtanIndex : Rat) / (4 : Rat))))) = N3.frac (223970576050000000000) (8280277814320614054499) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS000G025082P04AtanRatio = N3.frac (223970576050000000000) (8280277814320614054499) := rfl
  have hInt35 : (8280277814320614054499 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (8280277814320614054499 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (223970576050000000000 : Int) * 8280277814320614054499 = (223970576050000000000 : Int) * 8280277814320614054499 := rfl
  have hBridge38 : ((q11EdgeS000G025082P04AtanReduced - ((q11EdgeS000G025082P04AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS000G025082P04AtanReduced * ((q11EdgeS000G025082P04AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS000G025082P04AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS000G025082P04AtanDown_exact : rdn q11EdgeS000G025082P04AtanRatio = q11EdgeS000G025082P04AtanDown := by
  have hBridge1 : q11EdgeS000G025082P04AtanRatio = N3.frac (223970576050000000000) (8280277814320614054499) := rfl
  have hInt2 : 0 < (8280277814320614054499 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (29740336999 : Int) * 8280277814320614054499 ≤ (223970576050000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3425690151383987891499 rfl
  have hInt4 : (223970576050000000000 : Int) * 1099511627776 < ((29740336999 : Int)+1) * 8280277814320614054499 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4854587662936626162999 rfl
  have hBridge5 : (rdn q11EdgeS000G025082P04AtanRatio) = N3.frac (29740336999) 1099511627776 := root129_rdn_cert (29740336999 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS000G025082P04AtanDown = N3.frac (29740336999) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (29740336999 : Int) * 1099511627776 = (29740336999 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS000G025082P04AtanRatio) = q11EdgeS000G025082P04AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS000G025082P04AtanUp_exact : rup q11EdgeS000G025082P04AtanRatio = q11EdgeS000G025082P04AtanUp := by
  have hBridge1 : q11EdgeS000G025082P04AtanRatio = N3.frac (223970576050000000000) (8280277814320614054499) := rfl
  have hInt2 : 0 < (8280277814320614054499 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((29740337000 : Int)-1) * 8280277814320614054499 < (223970576050000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3425690151383987891498 rfl
  have hInt4 : (223970576050000000000 : Int) * 1099511627776 ≤ (29740337000 : Int) * 8280277814320614054499 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4854587662936626163000 rfl
  have hBridge5 : (rup q11EdgeS000G025082P04AtanRatio) = N3.frac (29740337000) 1099511627776 := root129_rup_cert (29740337000 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS000G025082P04AtanUp = N3.frac (3717542125) (137438953472) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (29740337000 : Int) * 137438953472 = (3717542125 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS000G025082P04AtanRatio) = q11EdgeS000G025082P04AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS000G025082P04AtanH0 : Rat := ((8945314696426165303878328713459347791127786136845507631115989627175435214513338595412287223677543981479961626283936749097653 : Rat) / (3465 * 2 ^ 400))
def q11EdgeS000G025082P04AtanH1 : Rat := ((2465982603331236168108305957159393404840609293658543784186177171457815170316217634626824835710488187 : Rat) / (3465 * 2 ^ 320))
def q11EdgeS000G025082P04AtanH2 : Rat := ((1223785503123102493359800287035392991486614006234393322877089438454372939093 : Rat) / (3465 * 2 ^ 240))
def q11EdgeS000G025082P04AtanH3 : Rat := ((144606376825595366989612195472516232683598380503135 : Rat) / (693 * 2 ^ 160))
def q11EdgeS000G025082P04AtanH4 : Rat := ((13290223626957594126833927 : Rat) / (99 * 2 ^ 80))
def q11EdgeS000G025082P04AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS000G025082P04AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS000G025082P04AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS000G025082P04AtanP1 : Rat := ((884487644814088326001 : Rat) / (1 * 2 ^ 80))
def q11EdgeS000G025082P04AtanP2 : Rat := ((782318393828772867607796665819110452652001 : Rat) / (1 * 2 ^ 160))
def q11EdgeS000G025082P04AtanP3 : Rat := ((691950953652351724713400741800279919534610760250032865092978001 : Rat) / (1 * 2 ^ 240))
def q11EdgeS000G025082P04AtanP4 : Rat := ((612022069322830965584730949831579495953738954557746672561729160397095972054009304001 : Rat) / (1 * 2 ^ 320))
def q11EdgeS000G025082P04AtanP5 : Rat := ((541325958669595458050975196613576006249195365654539114815823067598131491289559614361112575498653201630001 : Rat) / (1 * 2 ^ 400))
def q11EdgeS000G025082P04AtanP6 : Rat := ((478796122260399004638825363055769836118998020861288389648203676628313800060872634643208326345309151182384856952650638669956001 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS000G025082P04AtanH6_exact : hsum (-q11EdgeS000G025082P04AtanDown ^ 2) 6 0 = q11EdgeS000G025082P04AtanH6 := by
  have hBridge1 : q11EdgeS000G025082P04AtanDown = N3.frac (29740336999) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (29740336999 : Int) * (29740336999 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (884487644814088326001 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G025082P04AtanDown * q11EdgeS000G025082P04AtanDown) = N3.frac (884487644814088326001) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G025082P04AtanDown ^ 2) = (q11EdgeS000G025082P04AtanDown * q11EdgeS000G025082P04AtanDown) := pow_two q11EdgeS000G025082P04AtanDown
  have hBridge8 : (q11EdgeS000G025082P04AtanDown ^ 2) = N3.frac (884487644814088326001) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G025082P04AtanDown ^ 2)) = N3.frac (-884487644814088326001) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (884487644814088326001) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G025082P04AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS000G025082P04AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS000G025082P04AtanH5_exact : hsum (-q11EdgeS000G025082P04AtanDown ^ 2) 5 1 = q11EdgeS000G025082P04AtanH5 := by
  have hBridge1 : q11EdgeS000G025082P04AtanDown = N3.frac (29740336999) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (29740336999 : Int) * (29740336999 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (884487644814088326001 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G025082P04AtanDown * q11EdgeS000G025082P04AtanDown) = N3.frac (884487644814088326001) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G025082P04AtanDown ^ 2) = (q11EdgeS000G025082P04AtanDown * q11EdgeS000G025082P04AtanDown) := pow_two q11EdgeS000G025082P04AtanDown
  have hBridge8 : (q11EdgeS000G025082P04AtanDown ^ 2) = N3.frac (884487644814088326001) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G025082P04AtanDown ^ 2)) = N3.frac (-884487644814088326001) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (884487644814088326001) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G025082P04AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G025082P04AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-884487644814088326001 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS000G025082P04AtanDown ^ 2)) * q11EdgeS000G025082P04AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS000G025082P04AtanDown ^ 2)) * q11EdgeS000G025082P04AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS000G025082P04AtanDown ^ 2)) * q11EdgeS000G025082P04AtanH6)) = q11EdgeS000G025082P04AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G025082P04AtanDown ^ 2) 5 0 q11EdgeS000G025082P04AtanH6 q11EdgeS000G025082P04AtanH5 q11EdgeS000G025082P04AtanH6_exact hBridge33
private theorem root158SharedFracBridge_6eb16d11336cd6ad : q11EdgeS000G025082P04AtanH4 = N3.frac (13290223626957594126833927) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS000G025082P04AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G025082P04AtanH4_exact : hsum (-q11EdgeS000G025082P04AtanDown ^ 2) 4 2 = q11EdgeS000G025082P04AtanH4 := by
  have hBridge1 : q11EdgeS000G025082P04AtanDown = N3.frac (29740336999) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (29740336999 : Int) * (29740336999 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (884487644814088326001 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G025082P04AtanDown * q11EdgeS000G025082P04AtanDown) = N3.frac (884487644814088326001) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G025082P04AtanDown ^ 2) = (q11EdgeS000G025082P04AtanDown * q11EdgeS000G025082P04AtanDown) := pow_two q11EdgeS000G025082P04AtanDown
  have hBridge8 : (q11EdgeS000G025082P04AtanDown ^ 2) = N3.frac (884487644814088326001) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G025082P04AtanDown ^ 2)) = N3.frac (-884487644814088326001) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (884487644814088326001) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G025082P04AtanH4 = N3.frac (13290223626957594126833927) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_6eb16d11336cd6ad
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G025082P04AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-884487644814088326001 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-884487644814088326001 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS000G025082P04AtanDown ^ 2)) * q11EdgeS000G025082P04AtanH5) = N3.frac (-884487644814088326001) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-884487644814088326001 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13290223626957594126833927 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS000G025082P04AtanDown ^ 2)) * q11EdgeS000G025082P04AtanH5)) = N3.frac (13290223626957594126833927) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (13290223626957594126833927 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13290223626957594126833927 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS000G025082P04AtanDown ^ 2)) * q11EdgeS000G025082P04AtanH5)) = q11EdgeS000G025082P04AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G025082P04AtanDown ^ 2) 4 1 q11EdgeS000G025082P04AtanH5 q11EdgeS000G025082P04AtanH4 q11EdgeS000G025082P04AtanH5_exact hBridge33
private theorem root158SharedFracBridge_627e13ef42596e61 : q11EdgeS000G025082P04AtanH3 = N3.frac (144606376825595366989612195472516232683598380503135) (((693 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS000G025082P04AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G025082P04AtanH3_exact : hsum (-q11EdgeS000G025082P04AtanDown ^ 2) 3 3 = q11EdgeS000G025082P04AtanH3 := by
  have hBridge1 : q11EdgeS000G025082P04AtanDown = N3.frac (29740336999) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (29740336999 : Int) * (29740336999 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (884487644814088326001 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G025082P04AtanDown * q11EdgeS000G025082P04AtanDown) = N3.frac (884487644814088326001) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G025082P04AtanDown ^ 2) = (q11EdgeS000G025082P04AtanDown * q11EdgeS000G025082P04AtanDown) := pow_two q11EdgeS000G025082P04AtanDown
  have hBridge8 : (q11EdgeS000G025082P04AtanDown ^ 2) = N3.frac (884487644814088326001) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G025082P04AtanDown ^ 2)) = N3.frac (-884487644814088326001) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (884487644814088326001) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G025082P04AtanH3 = N3.frac (144606376825595366989612195472516232683598380503135) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_627e13ef42596e61
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G025082P04AtanH4 = N3.frac (13290223626957594126833927) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_6eb16d11336cd6ad
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-884487644814088326001 : Int) * (13290223626957594126833927 : Int) * (((99 * 2 ^ 160 : Nat) : Int) : Int) = (-11755038594860273221800423770826608905563035927 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G025082P04AtanDown ^ 2)) * q11EdgeS000G025082P04AtanH4) = N3.frac (-11755038594860273221800423770826608905563035927) (((99 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 160 : Nat) : Int) + (-11755038594860273221800423770826608905563035927 : Int) * 7) * (((693 * 2 ^ 160 : Nat) : Int) : Int) = (144606376825595366989612195472516232683598380503135 : Int) * 7 * ((99 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS000G025082P04AtanDown ^ 2)) * q11EdgeS000G025082P04AtanH4)) = N3.frac (144606376825595366989612195472516232683598380503135) (((693 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (144606376825595366989612195472516232683598380503135 : Int) * ((693 * 2 ^ 160 : Nat) : Int) = (144606376825595366989612195472516232683598380503135 : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS000G025082P04AtanDown ^ 2)) * q11EdgeS000G025082P04AtanH4)) = q11EdgeS000G025082P04AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G025082P04AtanDown ^ 2) 3 2 q11EdgeS000G025082P04AtanH4 q11EdgeS000G025082P04AtanH3 q11EdgeS000G025082P04AtanH4_exact hBridge33
private theorem root158SharedFracBridge_6c36fe5d07f5508c : q11EdgeS000G025082P04AtanH2 = N3.frac (1223785503123102493359800287035392991486614006234393322877089438454372939093) (((3465 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS000G025082P04AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G025082P04AtanH2_exact : hsum (-q11EdgeS000G025082P04AtanDown ^ 2) 2 4 = q11EdgeS000G025082P04AtanH2 := by
  have hBridge1 : q11EdgeS000G025082P04AtanDown = N3.frac (29740336999) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (29740336999 : Int) * (29740336999 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (884487644814088326001 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G025082P04AtanDown * q11EdgeS000G025082P04AtanDown) = N3.frac (884487644814088326001) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G025082P04AtanDown ^ 2) = (q11EdgeS000G025082P04AtanDown * q11EdgeS000G025082P04AtanDown) := pow_two q11EdgeS000G025082P04AtanDown
  have hBridge8 : (q11EdgeS000G025082P04AtanDown ^ 2) = N3.frac (884487644814088326001) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G025082P04AtanDown ^ 2)) = N3.frac (-884487644814088326001) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (884487644814088326001) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G025082P04AtanH2 = N3.frac (1223785503123102493359800287035392991486614006234393322877089438454372939093) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_6c36fe5d07f5508c
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G025082P04AtanH3 = N3.frac (144606376825595366989612195472516232683598380503135) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_627e13ef42596e61
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-884487644814088326001 : Int) * (144606376825595366989612195472516232683598380503135 : Int) * (((693 * 2 ^ 240 : Nat) : Int) : Int) = (-127902553663569408284976195889907996366466860082123020236731808282513135 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G025082P04AtanDown ^ 2)) * q11EdgeS000G025082P04AtanH3) = N3.frac (-127902553663569408284976195889907996366466860082123020236731808282513135) (((693 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 240 : Nat) : Int) + (-127902553663569408284976195889907996366466860082123020236731808282513135 : Int) * 5) * (((3465 * 2 ^ 240 : Nat) : Int) : Int) = (1223785503123102493359800287035392991486614006234393322877089438454372939093 : Int) * 5 * ((693 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS000G025082P04AtanDown ^ 2)) * q11EdgeS000G025082P04AtanH3)) = N3.frac (1223785503123102493359800287035392991486614006234393322877089438454372939093) (((3465 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (1223785503123102493359800287035392991486614006234393322877089438454372939093 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) = (1223785503123102493359800287035392991486614006234393322877089438454372939093 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS000G025082P04AtanDown ^ 2)) * q11EdgeS000G025082P04AtanH3)) = q11EdgeS000G025082P04AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G025082P04AtanDown ^ 2) 2 3 q11EdgeS000G025082P04AtanH3 q11EdgeS000G025082P04AtanH2 q11EdgeS000G025082P04AtanH3_exact hBridge33
private theorem root158SharedFracBridge_48bb41e1e30b60a8 : q11EdgeS000G025082P04AtanH1 = N3.frac (2465982603331236168108305957159393404840609293658543784186177171457815170316217634626824835710488187) (((3465 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS000G025082P04AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G025082P04AtanH1_exact : hsum (-q11EdgeS000G025082P04AtanDown ^ 2) 1 5 = q11EdgeS000G025082P04AtanH1 := by
  have hBridge1 : q11EdgeS000G025082P04AtanDown = N3.frac (29740336999) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (29740336999 : Int) * (29740336999 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (884487644814088326001 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G025082P04AtanDown * q11EdgeS000G025082P04AtanDown) = N3.frac (884487644814088326001) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G025082P04AtanDown ^ 2) = (q11EdgeS000G025082P04AtanDown * q11EdgeS000G025082P04AtanDown) := pow_two q11EdgeS000G025082P04AtanDown
  have hBridge8 : (q11EdgeS000G025082P04AtanDown ^ 2) = N3.frac (884487644814088326001) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G025082P04AtanDown ^ 2)) = N3.frac (-884487644814088326001) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (884487644814088326001) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G025082P04AtanH1 = N3.frac (2465982603331236168108305957159393404840609293658543784186177171457815170316217634626824835710488187) (((3465 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_48bb41e1e30b60a8
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G025082P04AtanH2 = N3.frac (1223785503123102493359800287035392991486614006234393322877089438454372939093) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_6c36fe5d07f5508c
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-884487644814088326001 : Int) * (1223785503123102493359800287035392991486614006234393322877089438454372939093 : Int) * (((3465 * 2 ^ 320 : Nat) : Int) : Int) = (-1082423157414977057944113466439287525514429663390165102655885576848612960422200649696374701257093 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G025082P04AtanDown ^ 2)) * q11EdgeS000G025082P04AtanH2) = N3.frac (-1082423157414977057944113466439287525514429663390165102655885576848612960422200649696374701257093) (((3465 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) + (-1082423157414977057944113466439287525514429663390165102655885576848612960422200649696374701257093 : Int) * 3) * (((3465 * 2 ^ 320 : Nat) : Int) : Int) = (2465982603331236168108305957159393404840609293658543784186177171457815170316217634626824835710488187 : Int) * 3 * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS000G025082P04AtanDown ^ 2)) * q11EdgeS000G025082P04AtanH2)) = N3.frac (2465982603331236168108305957159393404840609293658543784186177171457815170316217634626824835710488187) (((3465 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (2465982603331236168108305957159393404840609293658543784186177171457815170316217634626824835710488187 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) = (2465982603331236168108305957159393404840609293658543784186177171457815170316217634626824835710488187 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS000G025082P04AtanDown ^ 2)) * q11EdgeS000G025082P04AtanH2)) = q11EdgeS000G025082P04AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G025082P04AtanDown ^ 2) 1 4 q11EdgeS000G025082P04AtanH2 q11EdgeS000G025082P04AtanH1 q11EdgeS000G025082P04AtanH2_exact hBridge33
private theorem root158SharedFracBridge_585b11c16ff59c2b : q11EdgeS000G025082P04AtanH0 = N3.frac (8945314696426165303878328713459347791127786136845507631115989627175435214513338595412287223677543981479961626283936749097653) (((3465 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS000G025082P04AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G025082P04AtanH0_exact : hsum (-q11EdgeS000G025082P04AtanDown ^ 2) 0 6 = q11EdgeS000G025082P04AtanH0 := by
  have hBridge1 : q11EdgeS000G025082P04AtanDown = N3.frac (29740336999) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (29740336999 : Int) * (29740336999 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (884487644814088326001 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G025082P04AtanDown * q11EdgeS000G025082P04AtanDown) = N3.frac (884487644814088326001) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G025082P04AtanDown ^ 2) = (q11EdgeS000G025082P04AtanDown * q11EdgeS000G025082P04AtanDown) := pow_two q11EdgeS000G025082P04AtanDown
  have hBridge8 : (q11EdgeS000G025082P04AtanDown ^ 2) = N3.frac (884487644814088326001) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G025082P04AtanDown ^ 2)) = N3.frac (-884487644814088326001) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (884487644814088326001) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G025082P04AtanH0 = N3.frac (8945314696426165303878328713459347791127786136845507631115989627175435214513338595412287223677543981479961626283936749097653) (((3465 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_585b11c16ff59c2b
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G025082P04AtanH1 = N3.frac (2465982603331236168108305957159393404840609293658543784186177171457815170316217634626824835710488187) (((3465 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_48bb41e1e30b60a8
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-884487644814088326001 : Int) * (2465982603331236168108305957159393404840609293658543784186177171457815170316217634626824835710488187 : Int) * (((3465 * 2 ^ 400 : Nat) : Int) : Int) = (-2181131144972959279431217531088353424644435307751840842245043237908795775016143979433925438133604445442864601633315450187 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G025082P04AtanDown ^ 2)) * q11EdgeS000G025082P04AtanH1) = N3.frac (-2181131144972959279431217531088353424644435307751840842245043237908795775016143979433925438133604445442864601633315450187) (((3465 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) + (-2181131144972959279431217531088353424644435307751840842245043237908795775016143979433925438133604445442864601633315450187 : Int) * 1) * (((3465 * 2 ^ 400 : Nat) : Int) : Int) = (8945314696426165303878328713459347791127786136845507631115989627175435214513338595412287223677543981479961626283936749097653 : Int) * 1 * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS000G025082P04AtanDown ^ 2)) * q11EdgeS000G025082P04AtanH1)) = N3.frac (8945314696426165303878328713459347791127786136845507631115989627175435214513338595412287223677543981479961626283936749097653) (((3465 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (8945314696426165303878328713459347791127786136845507631115989627175435214513338595412287223677543981479961626283936749097653 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) = (8945314696426165303878328713459347791127786136845507631115989627175435214513338595412287223677543981479961626283936749097653 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS000G025082P04AtanDown ^ 2)) * q11EdgeS000G025082P04AtanH1)) = q11EdgeS000G025082P04AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G025082P04AtanDown ^ 2) 0 5 q11EdgeS000G025082P04AtanH1 q11EdgeS000G025082P04AtanH0 q11EdgeS000G025082P04AtanH1_exact hBridge33
theorem q11EdgeS000G025082P04AtanP0_exact : (q11EdgeS000G025082P04AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS000G025082P04AtanP0 := by
  have hBridge1 : q11EdgeS000G025082P04AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS000G025082P04AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_faaca18233dd9d1d : q11EdgeS000G025082P04AtanP1 = N3.frac (884487644814088326001) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS000G025082P04AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G025082P04AtanP1_exact : (q11EdgeS000G025082P04AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS000G025082P04AtanP1 := by
  have hBridge1 : q11EdgeS000G025082P04AtanP1 = N3.frac (884487644814088326001) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_faaca18233dd9d1d
  have hBridge2 : q11EdgeS000G025082P04AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS000G025082P04AtanDown = N3.frac (29740336999) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (29740336999 : Int) * (29740336999 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (884487644814088326001 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G025082P04AtanDown * q11EdgeS000G025082P04AtanDown) = N3.frac (884487644814088326001) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G025082P04AtanDown ^ 2) = (q11EdgeS000G025082P04AtanDown * q11EdgeS000G025082P04AtanDown) := pow_two q11EdgeS000G025082P04AtanDown
  have hBridge10 : (q11EdgeS000G025082P04AtanDown ^ 2) = N3.frac (884487644814088326001) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (884487644814088326001 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (884487644814088326001 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G025082P04AtanP0 * (q11EdgeS000G025082P04AtanDown ^ 2)) = N3.frac (884487644814088326001) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (884487644814088326001 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (884487644814088326001 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G025082P04AtanP0 * (q11EdgeS000G025082P04AtanDown ^ 2)) = q11EdgeS000G025082P04AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G025082P04AtanDown ^ 2) 0 q11EdgeS000G025082P04AtanP0 q11EdgeS000G025082P04AtanP1 q11EdgeS000G025082P04AtanP0_exact hBridge19
private theorem root158SharedFracBridge_494052317a7ebafe : q11EdgeS000G025082P04AtanP2 = N3.frac (782318393828772867607796665819110452652001) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS000G025082P04AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G025082P04AtanP2_exact : (q11EdgeS000G025082P04AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS000G025082P04AtanP2 := by
  have hBridge1 : q11EdgeS000G025082P04AtanP2 = N3.frac (782318393828772867607796665819110452652001) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_494052317a7ebafe
  have hBridge2 : q11EdgeS000G025082P04AtanP1 = N3.frac (884487644814088326001) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_faaca18233dd9d1d
  have hBridge3 : q11EdgeS000G025082P04AtanDown = N3.frac (29740336999) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (29740336999 : Int) * (29740336999 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (884487644814088326001 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G025082P04AtanDown * q11EdgeS000G025082P04AtanDown) = N3.frac (884487644814088326001) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G025082P04AtanDown ^ 2) = (q11EdgeS000G025082P04AtanDown * q11EdgeS000G025082P04AtanDown) := pow_two q11EdgeS000G025082P04AtanDown
  have hBridge10 : (q11EdgeS000G025082P04AtanDown ^ 2) = N3.frac (884487644814088326001) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (884487644814088326001 : Int) * (884487644814088326001 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (782318393828772867607796665819110452652001 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G025082P04AtanP1 * (q11EdgeS000G025082P04AtanDown ^ 2)) = N3.frac (782318393828772867607796665819110452652001) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (782318393828772867607796665819110452652001 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (782318393828772867607796665819110452652001 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G025082P04AtanP1 * (q11EdgeS000G025082P04AtanDown ^ 2)) = q11EdgeS000G025082P04AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G025082P04AtanDown ^ 2) 1 q11EdgeS000G025082P04AtanP1 q11EdgeS000G025082P04AtanP2 q11EdgeS000G025082P04AtanP1_exact hBridge19
private theorem root158SharedFracBridge_0b84c20054a429f6 : q11EdgeS000G025082P04AtanP3 = N3.frac (691950953652351724713400741800279919534610760250032865092978001) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS000G025082P04AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G025082P04AtanP3_exact : (q11EdgeS000G025082P04AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS000G025082P04AtanP3 := by
  have hBridge1 : q11EdgeS000G025082P04AtanP3 = N3.frac (691950953652351724713400741800279919534610760250032865092978001) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_0b84c20054a429f6
  have hBridge2 : q11EdgeS000G025082P04AtanP2 = N3.frac (782318393828772867607796665819110452652001) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_494052317a7ebafe
  have hBridge3 : q11EdgeS000G025082P04AtanDown = N3.frac (29740336999) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (29740336999 : Int) * (29740336999 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (884487644814088326001 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G025082P04AtanDown * q11EdgeS000G025082P04AtanDown) = N3.frac (884487644814088326001) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G025082P04AtanDown ^ 2) = (q11EdgeS000G025082P04AtanDown * q11EdgeS000G025082P04AtanDown) := pow_two q11EdgeS000G025082P04AtanDown
  have hBridge10 : (q11EdgeS000G025082P04AtanDown ^ 2) = N3.frac (884487644814088326001) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (782318393828772867607796665819110452652001 : Int) * (884487644814088326001 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (691950953652351724713400741800279919534610760250032865092978001 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G025082P04AtanP2 * (q11EdgeS000G025082P04AtanDown ^ 2)) = N3.frac (691950953652351724713400741800279919534610760250032865092978001) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (691950953652351724713400741800279919534610760250032865092978001 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (691950953652351724713400741800279919534610760250032865092978001 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G025082P04AtanP2 * (q11EdgeS000G025082P04AtanDown ^ 2)) = q11EdgeS000G025082P04AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G025082P04AtanDown ^ 2) 2 q11EdgeS000G025082P04AtanP2 q11EdgeS000G025082P04AtanP3 q11EdgeS000G025082P04AtanP2_exact hBridge19
private theorem root158SharedFracBridge_6efe8e3537ef31ea : q11EdgeS000G025082P04AtanP4 = N3.frac (612022069322830965584730949831579495953738954557746672561729160397095972054009304001) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS000G025082P04AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G025082P04AtanP4_exact : (q11EdgeS000G025082P04AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS000G025082P04AtanP4 := by
  have hBridge1 : q11EdgeS000G025082P04AtanP4 = N3.frac (612022069322830965584730949831579495953738954557746672561729160397095972054009304001) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_6efe8e3537ef31ea
  have hBridge2 : q11EdgeS000G025082P04AtanP3 = N3.frac (691950953652351724713400741800279919534610760250032865092978001) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_0b84c20054a429f6
  have hBridge3 : q11EdgeS000G025082P04AtanDown = N3.frac (29740336999) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (29740336999 : Int) * (29740336999 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (884487644814088326001 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G025082P04AtanDown * q11EdgeS000G025082P04AtanDown) = N3.frac (884487644814088326001) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G025082P04AtanDown ^ 2) = (q11EdgeS000G025082P04AtanDown * q11EdgeS000G025082P04AtanDown) := pow_two q11EdgeS000G025082P04AtanDown
  have hBridge10 : (q11EdgeS000G025082P04AtanDown ^ 2) = N3.frac (884487644814088326001) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (691950953652351724713400741800279919534610760250032865092978001 : Int) * (884487644814088326001 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (612022069322830965584730949831579495953738954557746672561729160397095972054009304001 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G025082P04AtanP3 * (q11EdgeS000G025082P04AtanDown ^ 2)) = N3.frac (612022069322830965584730949831579495953738954557746672561729160397095972054009304001) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (612022069322830965584730949831579495953738954557746672561729160397095972054009304001 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (612022069322830965584730949831579495953738954557746672561729160397095972054009304001 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G025082P04AtanP3 * (q11EdgeS000G025082P04AtanDown ^ 2)) = q11EdgeS000G025082P04AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G025082P04AtanDown ^ 2) 3 q11EdgeS000G025082P04AtanP3 q11EdgeS000G025082P04AtanP4 q11EdgeS000G025082P04AtanP3_exact hBridge19
private theorem root158SharedFracBridge_041e5d145db8c1a3 : q11EdgeS000G025082P04AtanP5 = N3.frac (541325958669595458050975196613576006249195365654539114815823067598131491289559614361112575498653201630001) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS000G025082P04AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G025082P04AtanP5_exact : (q11EdgeS000G025082P04AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS000G025082P04AtanP5 := by
  have hBridge1 : q11EdgeS000G025082P04AtanP5 = N3.frac (541325958669595458050975196613576006249195365654539114815823067598131491289559614361112575498653201630001) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_041e5d145db8c1a3
  have hBridge2 : q11EdgeS000G025082P04AtanP4 = N3.frac (612022069322830965584730949831579495953738954557746672561729160397095972054009304001) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_6efe8e3537ef31ea
  have hBridge3 : q11EdgeS000G025082P04AtanDown = N3.frac (29740336999) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (29740336999 : Int) * (29740336999 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (884487644814088326001 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G025082P04AtanDown * q11EdgeS000G025082P04AtanDown) = N3.frac (884487644814088326001) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G025082P04AtanDown ^ 2) = (q11EdgeS000G025082P04AtanDown * q11EdgeS000G025082P04AtanDown) := pow_two q11EdgeS000G025082P04AtanDown
  have hBridge10 : (q11EdgeS000G025082P04AtanDown ^ 2) = N3.frac (884487644814088326001) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (612022069322830965584730949831579495953738954557746672561729160397095972054009304001 : Int) * (884487644814088326001 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (541325958669595458050975196613576006249195365654539114815823067598131491289559614361112575498653201630001 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G025082P04AtanP4 * (q11EdgeS000G025082P04AtanDown ^ 2)) = N3.frac (541325958669595458050975196613576006249195365654539114815823067598131491289559614361112575498653201630001) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (541325958669595458050975196613576006249195365654539114815823067598131491289559614361112575498653201630001 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (541325958669595458050975196613576006249195365654539114815823067598131491289559614361112575498653201630001 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G025082P04AtanP4 * (q11EdgeS000G025082P04AtanDown ^ 2)) = q11EdgeS000G025082P04AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G025082P04AtanDown ^ 2) 4 q11EdgeS000G025082P04AtanP4 q11EdgeS000G025082P04AtanP5 q11EdgeS000G025082P04AtanP4_exact hBridge19
private theorem root158SharedFracBridge_bf693fdfb516b6b7 : q11EdgeS000G025082P04AtanP6 = N3.frac (478796122260399004638825363055769836118998020861288389648203676628313800060872634643208326345309151182384856952650638669956001) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS000G025082P04AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G025082P04AtanP6_exact : (q11EdgeS000G025082P04AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS000G025082P04AtanP6 := by
  have hBridge1 : q11EdgeS000G025082P04AtanP6 = N3.frac (478796122260399004638825363055769836118998020861288389648203676628313800060872634643208326345309151182384856952650638669956001) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_bf693fdfb516b6b7
  have hBridge2 : q11EdgeS000G025082P04AtanP5 = N3.frac (541325958669595458050975196613576006249195365654539114815823067598131491289559614361112575498653201630001) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_041e5d145db8c1a3
  have hBridge3 : q11EdgeS000G025082P04AtanDown = N3.frac (29740336999) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (29740336999 : Int) * (29740336999 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (884487644814088326001 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G025082P04AtanDown * q11EdgeS000G025082P04AtanDown) = N3.frac (884487644814088326001) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G025082P04AtanDown ^ 2) = (q11EdgeS000G025082P04AtanDown * q11EdgeS000G025082P04AtanDown) := pow_two q11EdgeS000G025082P04AtanDown
  have hBridge10 : (q11EdgeS000G025082P04AtanDown ^ 2) = N3.frac (884487644814088326001) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (541325958669595458050975196613576006249195365654539114815823067598131491289559614361112575498653201630001 : Int) * (884487644814088326001 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (478796122260399004638825363055769836118998020861288389648203676628313800060872634643208326345309151182384856952650638669956001 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G025082P04AtanP5 * (q11EdgeS000G025082P04AtanDown ^ 2)) = N3.frac (478796122260399004638825363055769836118998020861288389648203676628313800060872634643208326345309151182384856952650638669956001) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (478796122260399004638825363055769836118998020861288389648203676628313800060872634643208326345309151182384856952650638669956001 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (478796122260399004638825363055769836118998020861288389648203676628313800060872634643208326345309151182384856952650638669956001 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G025082P04AtanP5 * (q11EdgeS000G025082P04AtanDown ^ 2)) = q11EdgeS000G025082P04AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G025082P04AtanDown ^ 2) 5 q11EdgeS000G025082P04AtanP5 q11EdgeS000G025082P04AtanP6 q11EdgeS000G025082P04AtanP5_exact hBridge19
def q11EdgeS000G025082P04AtanSeries : QI := ⟨((4181041848364125016243022714498208366326416136940657472772085795123690449013583022215039607626111152983810117503865443134598186158310257870551124683245018742401 : Rat) / (45045 * 2 ^ 520)), ((4181041848504744179790686721707574410711477729080237813256306384222078404424250642947739876263433667353665816366620638146051108647559342524899178656126560043391 : Rat) / (45045 * 2 ^ 520))⟩
def q11EdgeS000G025082P04AtanShifted : QI := ⟨((4181041848364125016243022714498208366326416136940657472772085795123690449013583022215039607626111152983810117503865443134598186158310257870551124683245018742401 : Rat) / (45045 * 2 ^ 520)), ((4181041848504744179790686721707574410711477729080237813256306384222078404424250642947739876263433667353665816366620638146051108647559342524899178656126560043391 : Rat) / (45045 * 2 ^ 520))⟩
def q11EdgeS000G025082P04AtanPositive : QI := ⟨((4552527551157325670407155395462385294208925088766757972915288658628627465176382571371259232061197989032197391102001713277758674424199697002622475994231317074939678801165530557 : Rat) / (859165191650390625 * 2 ^ 520)), ((4552527551160007768115299126268942459944426585956778223887349336573493186608612598322672048116070331266608772754771626876464609012743059100935873475129213495463007444219218499 : Rat) / (859165191650390625 * 2 ^ 520))⟩
def q11EdgeS000G025082P04AtanValue : QI := ⟨((1697375738981 : Rat) / 1099511627776), ((1697375738983 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_c4362f241da34c79 : q11EdgeS000G025082P04AtanSeries.lo = N3.frac (4181041848364125016243022714498208366326416136940657472772085795123690449013583022215039607626111152983810117503865443134598186158310257870551124683245018742401) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G025082P04AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_94f6866ad0a05fc7 : q11EdgeS000G025082P04AtanSeries.hi = N3.frac (4181041848504744179790686721707574410711477729080237813256306384222078404424250642947739876263433667353665816366620638146051108647559342524899178656126560043391) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G025082P04AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G025082P04AtanSeries_exact : atser q11EdgeS000G025082P04AtanRatio = q11EdgeS000G025082P04AtanSeries := by
  refine q11Atser082_exact q11EdgeS000G025082P04AtanRatio q11EdgeS000G025082P04AtanDown q11EdgeS000G025082P04AtanUp q11EdgeS000G025082P04AtanH0 q11EdgeS000G025082P04AtanP6 q11EdgeS000G025082P04AtanSeries
    q11EdgeS000G025082P04AtanDown_exact q11EdgeS000G025082P04AtanUp_exact q11EdgeS000G025082P04AtanH0_exact q11EdgeS000G025082P04AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G025082P04AtanDown = N3.frac (29740336999) (1099511627776) := rfl
  have hBridge5 : q11EdgeS000G025082P04AtanUp = N3.frac (3717542125) (137438953472) := rfl
  have hBridge6 : q11EdgeS000G025082P04AtanH0 = N3.frac (8945314696426165303878328713459347791127786136845507631115989627175435214513338595412287223677543981479961626283936749097653) (((3465 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_585b11c16ff59c2b
  have hBridge7 : q11EdgeS000G025082P04AtanP6 = N3.frac (478796122260399004638825363055769836118998020861288389648203676628313800060872634643208326345309151182384856952650638669956001) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_bf693fdfb516b6b7
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt10 : (0 : Int) * 1099511627776 ≤ (29740336999 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 29740336999 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS000G025082P04AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt14 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt15 : (29740336999 : Int) * (8945314696426165303878328713459347791127786136845507631115989627175435214513338595412287223677543981479961626283936749097653 : Int) * (((3465 * 2 ^ 440 : Nat) : Int) : Int) = (266036673633821537058622737631179110394886621982585727748615709969585811774118545608154737377552250117858273531272374978564709379963347 : Int) * 1099511627776 * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS000G025082P04AtanDown * q11EdgeS000G025082P04AtanH0) = N3.frac (266036673633821537058622737631179110394886621982585727748615709969585811774118545608154737377552250117858273531272374978564709379963347) (((3465 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (29740336999 : Int) * (478796122260399004638825363055769836118998020861288389648203676628313800060872634643208326345309151182384856952650638669956001 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (14239558029838672030162830576787119357558003406628748941463600397916872478932658868306017752072264199002764958286238180357072606242380999 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS000G025082P04AtanDown * q11EdgeS000G025082P04AtanP6) = N3.frac (14239558029838672030162830576787119357558003406628748941463600397916872478932658868306017752072264199002764958286238180357072606242380999) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (14239558029838672030162830576787119357558003406628748941463600397916872478932658868306017752072264199002764958286238180357072606242380999 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (14239558029838672030162830576787119357558003406628748941463600397916872478932658868306017752072264199002764958286238180357072606242380999 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS000G025082P04AtanDown * q11EdgeS000G025082P04AtanP6) / (13 : Rat)) = N3.frac (14239558029838672030162830576787119357558003406628748941463600397916872478932658868306017752072264199002764958286238180357072606242380999) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt30 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : ((266036673633821537058622737631179110394886621982585727748615709969585811774118545608154737377552250117858273531272374978564709379963347 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (14239558029838672030162830576787119357558003406628748941463600397916872478932658868306017752072264199002764958286238180357072606242380999 : Int) * ((3465 * 2 ^ 440 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (4181041848364125016243022714498208366326416136940657472772085795123690449013583022215039607626111152983810117503865443134598186158310257870551124683245018742401 : Int) * ((3465 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS000G025082P04AtanDown * q11EdgeS000G025082P04AtanH0) - ((q11EdgeS000G025082P04AtanDown * q11EdgeS000G025082P04AtanP6) / (13 : Rat))) = N3.frac (4181041848364125016243022714498208366326416136940657472772085795123690449013583022215039607626111152983810117503865443134598186158310257870551124683245018742401) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt35 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt37 : ((266036673633821537058622737631179110394886621982585727748615709969585811774118545608154737377552250117858273531272374978564709379963347 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (14239558029838672030162830576787119357558003406628748941463600397916872478932658868306017752072264199002764958286238180357072606242380999 : Int) * ((3465 * 2 ^ 440 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (4181041848364125016341702851644990363495444552837792209919962758731627679177925772972603533905114478941170820525726234033687347319233888460425637844504719065471 : Int) * ((3465 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS000G025082P04AtanDown * q11EdgeS000G025082P04AtanH0) + ((q11EdgeS000G025082P04AtanDown * q11EdgeS000G025082P04AtanP6) / (13 : Rat))) = N3.frac (4181041848364125016341702851644990363495444552837792209919962758731627679177925772972603533905114478941170820525726234033687347319233888460425637844504719065471) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((3717542125 : Int) * 1099511627776 - (29740336999 : Int) * 137438953472) * (1099511627776 : Int) = (1 : Int) * 137438953472 * 1099511627776 := rfl
  have hBridge43 : (q11EdgeS000G025082P04AtanUp - q11EdgeS000G025082P04AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt47 : ((4181041848364125016341702851644990363495444552837792209919962758731627679177925772972603533905114478941170820525726234033687347319233888460425637844504719065471 : Int) * 1099511627776 + (1 : Int) * ((45045 * 2 ^ 520 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (4181041848504744179790686721707574410711477729080237813256306384222078404424250642947739876263433667353665816366620638146051108647559342524899178656126560043391 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS000G025082P04AtanDown * q11EdgeS000G025082P04AtanH0) + ((q11EdgeS000G025082P04AtanDown * q11EdgeS000G025082P04AtanP6) / (13 : Rat))) + (q11EdgeS000G025082P04AtanUp - q11EdgeS000G025082P04AtanDown)) = N3.frac (4181041848504744179790686721707574410711477729080237813256306384222078404424250642947739876263433667353665816366620638146051108647559342524899178656126560043391) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS000G025082P04AtanSeries.lo = N3.frac (4181041848364125016243022714498208366326416136940657472772085795123690449013583022215039607626111152983810117503865443134598186158310257870551124683245018742401) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_c4362f241da34c79
  have hBridge52 : q11EdgeS000G025082P04AtanSeries.hi = N3.frac (4181041848504744179790686721707574410711477729080237813256306384222078404424250642947739876263433667353665816366620638146051108647559342524899178656126560043391) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_94f6866ad0a05fc7
  have hInt53 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt54 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt55 : (4181041848364125016243022714498208366326416136940657472772085795123690449013583022215039607626111152983810117503865443134598186158310257870551124683245018742401 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (4181041848364125016243022714498208366326416136940657472772085795123690449013583022215039607626111152983810117503865443134598186158310257870551124683245018742401 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS000G025082P04AtanDown * q11EdgeS000G025082P04AtanH0) - ((q11EdgeS000G025082P04AtanDown * q11EdgeS000G025082P04AtanP6) / (13 : Rat))) = q11EdgeS000G025082P04AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt58 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt59 : (4181041848504744179790686721707574410711477729080237813256306384222078404424250642947739876263433667353665816366620638146051108647559342524899178656126560043391 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (4181041848504744179790686721707574410711477729080237813256306384222078404424250642947739876263433667353665816366620638146051108647559342524899178656126560043391 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS000G025082P04AtanDown * q11EdgeS000G025082P04AtanH0) + ((q11EdgeS000G025082P04AtanDown * q11EdgeS000G025082P04AtanP6) / (13 : Rat))) + (q11EdgeS000G025082P04AtanUp - q11EdgeS000G025082P04AtanDown)) = q11EdgeS000G025082P04AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_0089ab894fe7fac5 : q11EdgeS000G025082P04AtanShifted.lo = N3.frac (4181041848364125016243022714498208366326416136940657472772085795123690449013583022215039607626111152983810117503865443134598186158310257870551124683245018742401) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G025082P04AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_d4c9f4a827fd6ec3 : q11EdgeS000G025082P04AtanShifted.hi = N3.frac (4181041848504744179790686721707574410711477729080237813256306384222078404424250642947739876263433667353665816366620638146051108647559342524899178656126560043391) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G025082P04AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G025082P04AtanShifted_exact : atanS q11EdgeS000G025082P04AtanReduced = q11EdgeS000G025082P04AtanShifted := by
  refine q11AtanS082_exact q11EdgeS000G025082P04AtanReduced q11EdgeS000G025082P04AtanRatio q11EdgeS000G025082P04AtanIndex q11EdgeS000G025082P04AtanSeries q11EdgeS000G025082P04AtanShifted
    q11EdgeS000G025082P04AtanIndex_exact q11EdgeS000G025082P04AtanRatio_exact q11EdgeS000G025082P04AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G025082P04AtanSeries.lo = N3.frac (4181041848364125016243022714498208366326416136940657472772085795123690449013583022215039607626111152983810117503865443134598186158310257870551124683245018742401) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_c4362f241da34c79
  have hBridge5 : q11EdgeS000G025082P04AtanSeries.hi = N3.frac (4181041848504744179790686721707574410711477729080237813256306384222078404424250642947739876263433667353665816366620638146051108647559342524899178656126560043391) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_94f6866ad0a05fc7
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt8 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt9 : ((0 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) + (4181041848364125016243022714498208366326416136940657472772085795123690449013583022215039607626111152983810117503865443134598186158310257870551124683245018742401 : Int) * 1) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (4181041848364125016243022714498208366326416136940657472772085795123690449013583022215039607626111152983810117503865443134598186158310257870551124683245018742401 : Int) * 1 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS000G025082P04AtanSeries.lo) = N3.frac (4181041848364125016243022714498208366326416136940657472772085795123690449013583022215039607626111152983810117503865443134598186158310257870551124683245018742401) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt13 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt14 : ((0 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) + (4181041848504744179790686721707574410711477729080237813256306384222078404424250642947739876263433667353665816366620638146051108647559342524899178656126560043391 : Int) * 1) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (4181041848504744179790686721707574410711477729080237813256306384222078404424250642947739876263433667353665816366620638146051108647559342524899178656126560043391 : Int) * 1 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS000G025082P04AtanSeries.hi) = N3.frac (4181041848504744179790686721707574410711477729080237813256306384222078404424250642947739876263433667353665816366620638146051108647559342524899178656126560043391) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS000G025082P04AtanShifted.lo = N3.frac (4181041848364125016243022714498208366326416136940657472772085795123690449013583022215039607626111152983810117503865443134598186158310257870551124683245018742401) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_0089ab894fe7fac5
  have hBridge17 : q11EdgeS000G025082P04AtanShifted.hi = N3.frac (4181041848504744179790686721707574410711477729080237813256306384222078404424250642947739876263433667353665816366620638146051108647559342524899178656126560043391) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_d4c9f4a827fd6ec3
  have hInt18 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt19 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt20 : (4181041848364125016243022714498208366326416136940657472772085795123690449013583022215039607626111152983810117503865443134598186158310257870551124683245018742401 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (4181041848364125016243022714498208366326416136940657472772085795123690449013583022215039607626111152983810117503865443134598186158310257870551124683245018742401 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS000G025082P04AtanSeries.lo) = q11EdgeS000G025082P04AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt23 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt24 : (4181041848504744179790686721707574410711477729080237813256306384222078404424250642947739876263433667353665816366620638146051108647559342524899178656126560043391 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (4181041848504744179790686721707574410711477729080237813256306384222078404424250642947739876263433667353665816366620638146051108647559342524899178656126560043391 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS000G025082P04AtanSeries.hi) = q11EdgeS000G025082P04AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS000G025082P04AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_99e9a3a3f08a166e : q11EdgeS000G025082P04AtanPositive.lo = N3.frac (4552527551157325670407155395462385294208925088766757972915288658628627465176382571371259232061197989032197391102001713277758674424199697002622475994231317074939678801165530557) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G025082P04AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_7d640b1f085132de : q11EdgeS000G025082P04AtanPositive.hi = N3.frac (4552527551160007768115299126268942459944426585956778223887349336573493186608612598322672048116070331266608772754771626876464609012743059100935873475129213495463007444219218499) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G025082P04AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G025082P04AtanPositive_exact : atanP q11EdgeS000G025082P04AtanMagnitude = q11EdgeS000G025082P04AtanPositive := by
  refine q11AtanP082_exact q11EdgeS000G025082P04AtanMagnitude q11EdgeS000G025082P04AtanReduced q11EdgeS000G025082P04AtanShifted q11EdgeS000G025082P04AtanPositive
    q11EdgeS000G025082P04AtanReduced_exact q11EdgeS000G025082P04AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G025082P04AtanMagnitude = N3.frac (8280277814320614054499) (223970576050000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (223970576050000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 223970576049999999999 rfl
  have hInt7 : (1 : Int) * 223970576050000000000 < (8280277814320614054499 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 8056307238270614054498 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS000G025082P04AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS000G025082P04AtanShifted.lo = N3.frac (4181041848364125016243022714498208366326416136940657472772085795123690449013583022215039607626111152983810117503865443134598186158310257870551124683245018742401) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_0089ab894fe7fac5
  have hBridge24 : q11EdgeS000G025082P04AtanShifted.hi = N3.frac (4181041848504744179790686721707574410711477729080237813256306384222078404424250642947739876263433667353665816366620638146051108647559342524899178656126560043391) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_d4c9f4a827fd6ec3
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt33 : ((157079632679489661923 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) - (4181041848504744179790686721707574410711477729080237813256306384222078404424250642947739876263433667353665816366620638146051108647559342524899178656126560043391 : Int) * 100000000000000000000) * (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) = (4552527551157325670407155395462385294208925088766757972915288658628627465176382571371259232061197989032197391102001713277758674424199697002622475994231317074939678801165530557 : Int) * 100000000000000000000 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS000G025082P04AtanShifted.hi) = N3.frac (4552527551157325670407155395462385294208925088766757972915288658628627465176382571371259232061197989032197391102001713277758674424199697002622475994231317074939678801165530557) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt42 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt43 : ((314159265358979323847 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) - (4181041848364125016243022714498208366326416136940657472772085795123690449013583022215039607626111152983810117503865443134598186158310257870551124683245018742401 : Int) * 200000000000000000000) * (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) = (4552527551160007768115299126268942459944426585956778223887349336573493186608612598322672048116070331266608772754771626876464609012743059100935873475129213495463007444219218499 : Int) * 200000000000000000000 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS000G025082P04AtanShifted.lo) = N3.frac (4552527551160007768115299126268942459944426585956778223887349336573493186608612598322672048116070331266608772754771626876464609012743059100935873475129213495463007444219218499) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS000G025082P04AtanPositive.lo = N3.frac (4552527551157325670407155395462385294208925088766757972915288658628627465176382571371259232061197989032197391102001713277758674424199697002622475994231317074939678801165530557) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_99e9a3a3f08a166e
  have hBridge46 : q11EdgeS000G025082P04AtanPositive.hi = N3.frac (4552527551160007768115299126268942459944426585956778223887349336573493186608612598322672048116070331266608772754771626876464609012743059100935873475129213495463007444219218499) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_7d640b1f085132de
  have hInt47 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt48 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt49 : (4552527551157325670407155395462385294208925088766757972915288658628627465176382571371259232061197989032197391102001713277758674424199697002622475994231317074939678801165530557 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) = (4552527551157325670407155395462385294208925088766757972915288658628627465176382571371259232061197989032197391102001713277758674424199697002622475994231317074939678801165530557 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS000G025082P04AtanShifted.hi) = q11EdgeS000G025082P04AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt52 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt53 : (4552527551160007768115299126268942459944426585956778223887349336573493186608612598322672048116070331266608772754771626876464609012743059100935873475129213495463007444219218499 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) = (4552527551160007768115299126268942459944426585956778223887349336573493186608612598322672048116070331266608772754771626876464609012743059100935873475129213495463007444219218499 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS000G025082P04AtanShifted.lo) = q11EdgeS000G025082P04AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS000G025082P04AtanValue_exact : atanI q11EdgeS000G025082P04AtanArgument = q11EdgeS000G025082P04AtanValue := by
  refine q11AtanI082_exact q11EdgeS000G025082P04AtanArgument q11EdgeS000G025082P04AtanMagnitude q11EdgeS000G025082P04AtanPositive q11EdgeS000G025082P04AtanValue
    q11EdgeS000G025082P04AtanMagnitude_exact q11EdgeS000G025082P04AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G025082P04AtanArgument = N3.frac (8280277814320614054499) (223970576050000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (223970576050000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 223970576049999999999 rfl
  have hInt7 : (0 : Int) * 223970576050000000000 ≤ (8280277814320614054499 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 8280277814320614054499 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS000G025082P04AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS000G025082P04AtanPositive.lo = N3.frac (4552527551157325670407155395462385294208925088766757972915288658628627465176382571371259232061197989032197391102001713277758674424199697002622475994231317074939678801165530557) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_99e9a3a3f08a166e
  have hBridge10 : q11EdgeS000G025082P04AtanPositive.hi = N3.frac (4552527551160007768115299126268942459944426585956778223887349336573493186608612598322672048116070331266608772754771626876464609012743059100935873475129213495463007444219218499) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_7d640b1f085132de
  have hInt11 : 0 < ((859165191650390625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt12 : (1697375738981 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) ≤ (4552527551157325670407155395462385294208925088766757972915288658628627465176382571371259232061197989032197391102001713277758674424199697002622475994231317074939678801165530557 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 171441496832898464632229584430388471952886967379221844024659128745739707545682992887681420489861856442034301086229692538362954783044170200691189671839545280112748749737951232 rfl
  have hInt13 : (4552527551157325670407155395462385294208925088766757972915288658628627465176382571371259232061197989032197391102001713277758674424199697002622475994231317074939678801165530557 : Int) * 1099511627776 < ((1697375738981 : Int)+1) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 2777556101820735746062653013441595604279085851900975224820838064772067229635288313606656605686545198735199512644289175433840871639143980401052480833429293119887251250262048767 rfl
  have hBridge14 : (rdn q11EdgeS000G025082P04AtanPositive.lo) = N3.frac (1697375738981) 1099511627776 := root129_rdn_cert (1697375738981 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((859165191650390625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt16 : ((1697375738983 : Int)-1) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) < (4552527551160007768115299126268942459944426585956778223887349336573493186608612598322672048116070331266608772754771626876464609012743059100935873475129213495463007444219218499 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 171441515114656684424573658796667842805170276793507079380573688923739773376967929834098940352866003523029407467751011166851989837202628009891478550419596985878453218101428223 rfl
  have hInt17 : (4552527551160007768115299126268942459944426585956778223887349336573493186608612598322672048116070331266608772754771626876464609012743059100935873475129213495463007444219218499 : Int) * 1099511627776 ≤ (1697375738983 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 2777556083538977526270308939075316233426802542486689989464923504594067163804003376660239085823541051654204406262767856805351836584985522591852191954849241414121546781898571776 rfl
  have hBridge18 : (rup q11EdgeS000G025082P04AtanPositive.hi) = N3.frac (1697375738983) 1099511627776 := root129_rup_cert (1697375738983 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS000G025082P04AtanValue.lo = N3.frac (1697375738981) (1099511627776) := rfl
  have hBridge20 : q11EdgeS000G025082P04AtanValue.hi = N3.frac (1697375738983) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1697375738981 : Int) * 1099511627776 = (1697375738981 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS000G025082P04AtanPositive.lo) = q11EdgeS000G025082P04AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1697375738983 : Int) * 1099511627776 = (1697375738983 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS000G025082P04AtanPositive.hi) = q11EdgeS000G025082P04AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS000G025082P04 : EV := ⟨⟨((-206506584479 : Rat) / 274877906944), ((-413013168333 : Rat) / 549755813888)⟩, ⟨((1109235135937 : Rat) / 2199023255552), ((554617568723 : Rat) / 1099511627776)⟩, ⟨((1697375738981 : Rat) / 1099511627776), ((1697375738983 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS000G025082P04AtU_exact : edge q11EdgeS000G025082P04U q11EdgeS000G025082Y = q11EdgeS000G025082P04 := by
  refine q11Edge082_exact q11EdgeS000G025082P04U q11EdgeS000G025082Y q11EdgeS000G025082P04LogArgument q11EdgeS000G025082P04AtanArgument q11EdgeS000G025082P04LogValue q11EdgeS000G025082P04AtanValue q11EdgeS000G025082P04
    q11EdgeS000G025082P04LogArgument_exact q11EdgeS000G025082P04AtanArgument_exact q11EdgeS000G025082P04LogValue_exact q11EdgeS000G025082P04AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G025082P04U = N3.frac (8280277814320614054499) (5001913114507205005000) := rfl
  have hBridge5 : q11EdgeS000G025082Y = N3.frac (44794115210000000) (1000382622901441001) := rfl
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
  have hInt17 : 0 < (5001913114507205005000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5001913114507205004999 rfl
  have hInt18 : (0 : Int) * 5001913114507205005000 ≤ (8280277814320614054499 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 8280277814320614054499 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS000G025082P04U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (1000382622901441001 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1000382622901441000 rfl
  have hInt22 : (0 : Int) * 1000382622901441001 ≤ (44794115210000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 44794115210000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS000G025082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS000G025082P04LogValue.lo = N3.frac (1109235135937) (1099511627776) := rfl
  have hBridge25 : q11EdgeS000G025082P04LogValue.hi = N3.frac (554617568723) (549755813888) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (1109235135937 : Int) * (2199023255552 : Int) = (1109235135937 : Int) * 2 * 1099511627776 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G025082P04LogValue.lo) = N3.frac (1109235135937) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (554617568723 : Int) * (1099511627776 : Int) = (554617568723 : Int) * 2 * 549755813888 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G025082P04LogValue.hi) = N3.frac (554617568723) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS000G025082P04AtanValue.lo = N3.frac (1697375738981) (1099511627776) := rfl
  have hBridge37 : q11EdgeS000G025082P04AtanValue.hi = N3.frac (1697375738983) (1099511627776) := rfl
  have hInt38 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((1109235135937 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-1089788119615 : Int) * 2199023255552 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G025082P04LogValue.lo) - (1 : Rat)) = N3.frac (-1089788119615) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (5001913114507205005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (2199864652210375542051073687552000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (8280277814320614054499 : Int) * (-1089788119615 : Int) * (2199864652210375542051073687552000 : Int) = (-1804749677831652821836921268179577 : Int) * 5001913114507205005000 * 2199023255552 := rfl
  have hBridge47 : (q11EdgeS000G025082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G025082P04LogValue.lo) - (1 : Rat))) = N3.frac (-1804749677831652821836921268179577) (2199864652210375542051073687552000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (1000382622901441001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (8593221297696779461137006592 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (44794115210000000 : Int) * (1697375738981 : Int) * (8593221297696779461137006592 : Int) = (594003471926357828132890625 : Int) * 1000382622901441001 * 1099511627776 := rfl
  have hBridge52 : (q11EdgeS000G025082Y * q11EdgeS000G025082P04AtanValue.lo) = N3.frac (594003471926357828132890625) (8593221297696779461137006592) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (2199864652210375542051073687552000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (8593221297696779461137006592 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (2199864652210375542051073687552000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-1804749677831652821836921268179577 : Int) * 8593221297696779461137006592 + (594003471926357828132890625 : Int) * 2199864652210375542051073687552000) * (2199864652210375542051073687552000 : Int) = (-1652684789018505217834901268179577 : Int) * 2199864652210375542051073687552000 * 8593221297696779461137006592 := rfl
  have hBridge57 : ((q11EdgeS000G025082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G025082P04LogValue.lo) - (1 : Rat))) + (q11EdgeS000G025082Y * q11EdgeS000G025082P04AtanValue.lo)) = N3.frac (-1652684789018505217834901268179577) (2199864652210375542051073687552000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((554617568723 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-544894059053 : Int) * 1099511627776 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G025082P04LogValue.hi) - (1 : Rat)) = N3.frac (-544894059053) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (5001913114507205005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (5499661630525938855127684218880000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (8280277814320614054499 : Int) * (-544894059053 : Int) * (5499661630525938855127684218880000 : Int) = (-4511874188331662443687399866329447 : Int) * 5001913114507205005000 * 1099511627776 := rfl
  have hBridge67 : (q11EdgeS000G025082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G025082P04LogValue.hi) - (1 : Rat))) = N3.frac (-4511874188331662443687399866329447) (5499661630525938855127684218880000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (1000382622901441001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (8593221297696779461137006592 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (44794115210000000 : Int) * (1697375738983 : Int) * (8593221297696779461137006592 : Int) = (594003471927057736183046875 : Int) * 1000382622901441001 * 1099511627776 := rfl
  have hBridge72 : (q11EdgeS000G025082Y * q11EdgeS000G025082P04AtanValue.hi) = N3.frac (594003471927057736183046875) (8593221297696779461137006592) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (5499661630525938855127684218880000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (8593221297696779461137006592 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (5499661630525938855127684218880000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-4511874188331662443687399866329447 : Int) * 8593221297696779461137006592 + (594003471927057736183046875 : Int) * 5499661630525938855127684218880000) * (5499661630525938855127684218880000 : Int) = (-4131711966298345492530249866329447 : Int) * 5499661630525938855127684218880000 * 8593221297696779461137006592 := rfl
  have hBridge77 : ((q11EdgeS000G025082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G025082P04LogValue.hi) - (1 : Rat))) + (q11EdgeS000G025082Y * q11EdgeS000G025082P04AtanValue.hi)) = N3.frac (-4131711966298345492530249866329447) (5499661630525938855127684218880000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (2199864652210375542051073687552000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-826026337916 : Int) * 2199864652210375542051073687552000 ≤ (-1652684789018505217834901268179577 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1819682371540101764071135272501248 rfl
  have hInt80 : (-1652684789018505217834901268179577 : Int) * 1099511627776 < ((-826026337916 : Int)+1) * 2199864652210375542051073687552000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 380182280670273777979938415050751 rfl
  have hBridge81 : (rdn ((q11EdgeS000G025082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G025082P04LogValue.lo) - (1 : Rat))) + (q11EdgeS000G025082Y * q11EdgeS000G025082P04AtanValue.lo))) = N3.frac (-826026337916) 1099511627776 := root129_rdn_cert (-826026337916 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (5499661630525938855127684218880000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-826026336666 : Int)-1) * 5499661630525938855127684218880000 < (-4131711966298345492530249866329447 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5129827274389544408737112421040127 rfl
  have hInt84 : (-4131711966298345492530249866329447 : Int) * 1099511627776 ≤ (-826026336666 : Int) * 5499661630525938855127684218880000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 369834356136394446390571797839872 rfl
  have hBridge85 : (rup ((q11EdgeS000G025082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G025082P04LogValue.hi) - (1 : Rat))) + (q11EdgeS000G025082Y * q11EdgeS000G025082P04AtanValue.hi))) = N3.frac (-826026336666) 1099511627776 := root129_rup_cert (-826026336666 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS000G025082P04.g.lo = N3.frac (-206506584479) (274877906944) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-826026337916 : Int) * 274877906944 = (-206506584479 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS000G025082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G025082P04LogValue.lo) - (1 : Rat))) + (q11EdgeS000G025082Y * q11EdgeS000G025082P04AtanValue.lo))) = q11EdgeS000G025082P04.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS000G025082P04.g.hi = N3.frac (-413013168333) (549755813888) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-826026336666 : Int) * 549755813888 = (-413013168333 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS000G025082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G025082P04LogValue.hi) - (1 : Rat))) + (q11EdgeS000G025082Y * q11EdgeS000G025082P04AtanValue.hi))) = q11EdgeS000G025082P04.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS000G025082P04.l.lo = N3.frac (1109235135937) (2199023255552) := rfl
  have hInt97 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (1109235135937 : Int) * 2199023255552 = (1109235135937 : Int) * 2199023255552 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G025082P04LogValue.lo) = q11EdgeS000G025082P04.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS000G025082P04.l.hi = N3.frac (554617568723) (1099511627776) := rfl
  have hInt102 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (554617568723 : Int) * 1099511627776 = (554617568723 : Int) * 1099511627776 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G025082P04LogValue.hi) = q11EdgeS000G025082P04.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS000G025082P04.a.lo = N3.frac (1697375738981) (1099511627776) := rfl
  have hInt107 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (1697375738981 : Int) * 1099511627776 = (1697375738981 : Int) * 1099511627776 := rfl
  have hBridge110 : q11EdgeS000G025082P04AtanValue.lo = q11EdgeS000G025082P04.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS000G025082P04.a.hi = N3.frac (1697375738983) (1099511627776) := rfl
  have hInt112 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (1697375738983 : Int) * 1099511627776 = (1697375738983 : Int) * 1099511627776 := rfl
  have hBridge115 : q11EdgeS000G025082P04AtanValue.hi = q11EdgeS000G025082P04.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS000G025082P04_exact : edge (q11EdgeS000G025082X - pinnedEdge 4) q11EdgeS000G025082Y = q11EdgeS000G025082P04 := by
  rw [q11EdgeS000G025082P04U_exact]
  exact q11EdgeS000G025082P04AtU_exact

end Li2Lean.P0.Q11Data
end
